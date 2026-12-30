-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolver
public import ExactFluid.SlowSolver
public import ExactFluid.AdaptedSplit

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open ExactFluid.Graph ExactFluid.Manifold PositiveFlow SplitProjection
open MemoryPDE (R1 GainLarge)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q C : ℝ} {m : Maxwell} {M : Gas} {F : Flow E} {D : Split q m F}
    {r : Rates}

theorem slow_symmetry [CompleteSpace E] (U : E →ₗᵢ[ℝ] E) (c : Box)
    (hp : ∀ f, D.src (shift c f) = U (D.src f))
    (hA : ∀ x, F.A (U x) = U (F.A x)) {θ : E → ℝ} (ht : ∀ x, θ (U x) = θ x)
    {T : ℝ} {x : ℝ → Disk E r} {n : ℝ → Gas}
    (h : SlowSolver.Equation r F.A D.src θ T x n) :
    SlowSolver.Equation r F.A D.src θ T (diskAction U ∘ x) (SlowGas.shiftL c ∘ n) := by
  intro t hmem
  obtain ⟨hi,he⟩ := h t hmem
  obtain ⟨hi',he'⟩ := SplitProjection.transport
    (g:=SlowSolver.rhs F.A D.src θ (diskAction U ∘ x) (SlowGas.shiftL c ∘ n))
    U.toContinuousLinearMap hmem.1 hi (by
      intro s _
      change U (-(F.A (x s).val + θ (x s).val • (x s).val) - D.src (n s)) =
        -(F.A (U (x s).val) + θ (U (x s).val) • U (x s).val) - D.src (shift c (n s))
      rw [map_sub,map_neg,map_add,map_smul,hp,hA,ht])
  exact ⟨hi',by rw [← he',he,map_sub]; rfl⟩

def LiftCurves {M : Gas} (R : R1 q) (D : Split q m F) : Prop :=
  ∀ {r : Rates} {θ : E → ℝ}, Damping θ r.δ (r.γ+2) r.K →
  ∀ {T : ℝ} {x w : ℝ → E}, 0 ≤ T →
    Model.IntegralCurve T x (fun t => F.A (x t) + w t) →
    StronglyMeasurable ((Icc 0 T).indicator w) →
    Transport q m 0 T (fun t => D.i (x t))
      (fun t => let u := D.i (x t)
                let Q := (Model.quadratic R).lift m
                Q M u + Q u M + Model.inclusion m (D.i (w t)))

/-- Assemble both forced equations on the actual weighted gas space,
including their shift and splice laws. -/
theorem forced_system [FiniteDimensional ℝ E] [CompleteSpace E]
    (R : R1 q) (G : GainLarge q m) (hm : equilibrium q m M)
    (a : Linear) (ha : ∀ x, -a.γ * ‖x‖^2 ≤ inner ℝ (F.A x) x)
    (hp : ‖D.src‖ ≤ a.C) (hC : 0 ≤ C) (hfit : C * FastSolver.factor D ≤ a.C)
    (prop : SplitBridge.PhysicalPropagation D a.ν C)
    (meas : ∀ {s : Rates} (A : Model q m M D.i D.data s), A.Projectable D.src)
    (lift : LiftCurves (M:=M) R D)
    (U : Box → E →ₗᵢ[ℝ] E) (hi : ∀ c x, shift c (D.i x) = D.i (U c x))
    (hdata : ∀ c f, D.data (shift c f) = U c (D.data f))
    (hsrc : ∀ c f, D.src (shift c f) = U c (D.src f))
    (hA : ∀ c x, F.A (U c x) = U c (F.A x)) :
    FiniteEquations R hm D.data_i D.src F.A U a := by
  intro r h₁ h₂ _ h₄ θ d h _ hs
  let A := Model.gas (r:=r) R hm D.data_i θ (r.γ+2) d.range d.off d.on d.lip
  have hB : SlowSolver.Adapted r F.A := by unfold SlowSolver.Adapted; rw [h₂]; exact ha
  have hp' : ‖D.src‖ ≤ r.C := h₁.symm ▸ hp
  have hd (c : Box) (x : E) : θ (U c x) = θ x := by
    simp [θ,Profile.scaled]
  let I : FastSolver.Inputs (D:=D) A := {
    V := G.V + 1
    η := min G.η (1/8)
    setup := LinearSource.setup R G (lt_add_one _)
    C := C
    nonneg := hC
    fit := h₁.symm ▸ hfit
    propagation := h₄.symm ▸ prop
    bounds := h
    slow := SlowSolver.Equation r F.A D.src θ
    comparison := fun hx hy => SlowSolver.slowEstimate hB hp' d hx hy }
  have had : ∀ x, -(A.κ - 2) * ‖x‖^2 ≤ inner ℝ (F.A x) x := by
    change ∀ x, -(r.γ+2-2) * _ ≤ _
    rw [add_sub_cancel_right]
    exact hB
  let H := I.spectral (meas A) had (fun hT hx => lift (r:=r) d hT hx)
    (fun _ _ => SlowSolver.Equation.reverse_iff)
  refine ⟨⟨I.system,H,rfl,rfl,?_,I.forcedFast,?_,?_,?_⟩⟩
  · exact ⟨SlowSolver.solve hB d hs,
      fun _ ht hx => SlowSolver.Equation.restrict hx ht,
      fun _ hx he => SlowSolver.Equation.congr hx he (fun _ _ => rfl)⟩
  · exact I.autonomous (fun _ hu hx he => SlowSolver.Equation.shift hx hu he)
  · exact I.joins (fun hT _ hx hy he _ => SlowSolver.Equation.splice hx hy hT he)
  · exact I.translations U hi hdata (fun c x => hd c x.val)
      (fun c {_ _ _} _ h => slow_symmetry (D:=D) _ c (hsrc c) (hA c) (hd c) h)

end OuterCutoff

end ExactFluid
end
