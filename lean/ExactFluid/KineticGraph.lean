-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Parameters
public import ExactFluid.PositiveFlow
public import ExactFluid.MatchedMaxwell

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open ExactFluid.Graph ExactFluid.Manifold PositiveFlow
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y H : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {m : Maxwell} {q : ℝ} {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}

/-- Data for the two forced equations on a finite interval. The radius,
source gain and cutoff have already been chosen at this point. -/
structure Equations (R : MemoryPDE.R1 q) (hm : equilibrium q m M)
    (hi : ∀ x, P (i x) = x) (π : Gas →L[ℝ] E) (B₀ : E →L[ℝ] E) (A : Box → E →ₗᵢ[ℝ] E)
    (r : Rates) (θ : E → ℝ) (d : Damping θ r.δ (r.γ+2) r.K) where
  L : Dynamics r P Gas
  spectral : Model.Spectral (Model.gas R hm hi θ (r.γ+2) d.range d.off d.on d.lip) L
  projection : spectral.πs = π
  generator : spectral.B = B₀
  slow : L.FiniteSlow
  fast : L.ForcedFast
  localize : L.Autonomous
  glue : L.Joins
  translations : Translations i L A

def FiniteEquations (R : MemoryPDE.R1 q) (hm : equilibrium q m M)
    (hi : ∀ x, P (i x) = x) (π : Gas →L[ℝ] E) (B₀ : E →L[ℝ] E) (A : Box → E →ₗᵢ[ℝ] E)
    (a : Linear) : Prop :=
  ∀ r : Rates, r.C = a.C → r.γ = a.γ → r.μ = a.μ → r.ν = a.ν →
    let θ : E → ℝ := transition.scaled (r.γ+2) r.δ
    ∀ d : Damping θ r.δ (r.γ+2) r.K,
    GraphBounds r M i P ((Model.quadratic R).lift m) (Model.inclusion m) θ →
    r.Small → ‖π‖ * (r.ε * r.δ) ≤ 2 * r.δ → Nonempty (Equations R hm hi π B₀ A r θ d)

/-- One common graph for Theorem 2.1 and the moment recovery in
Proposition 2.7. The target slope is arbitrary. The constants of the
positive flow are fixed before the radius or the forcing tolerance,
and the shooting argument uses exactly the same radius as tracking. -/
theorem kinetic_graph [FiniteDimensional ℝ E]
    (R : MemoryPDE.R1 q) (gain : MemoryPDE.GainLarge q m)
    (hm : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (uniq : FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (brouwer : Positive.Brouwer E 1) (dec : SlowBound q m i)
    (π : Gas →L[ℝ] E) (B₀ : E →L[ℝ] E) (A : Box → E →ₗᵢ[ℝ] E) (a : Linear)
    (eqs : FiniteEquations R hm hi π B₀ A a)
    {C₀ τ₀ : ℝ} (hC₀ : 0 < C₀) (hτ₀ : 0 < τ₀)
    (linear : ∀ F, solution q F → dist (F 0) M < τ₀ →
      Tracking.boundedResponse m q a.ν i P F H Y C₀ (dist (F 0) M))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
    ∃ (r : Rates) (θ : E → ℝ) (d : Damping θ r.δ (r.γ+2) r.K)
      (D : Equations R hm hi π B₀ A r θ d) (h : E → Gas),
      r.δ = δ ∧ r.ν = a.ν ∧ r.γ = a.γ ∧ r.μ = a.μ ∧ r.C = a.C ∧ 0 < r.ε ∧ θ = transition.scaled (r.γ+2) r.δ ∧
      r.Small ∧ (r.factor : ℝ) ≤ η ∧
      FluidGraph q M i P δ a.ν A h ∧ LipschitzWith r.factor h ∧
      ∃ g : Disk E r → Fast P, D.L.Properties g ∧ h = extend g := by
  have hq : 6 < q := R.exponent
  have hv := dec.velocityDecay (by linarith)
  have comp := MatchedMaxwell.companion hq hm near
  obtain ⟨η₁,hη₁,ha⟩ := assemble_graph (S:=Gas) m q M hm uniq comp brouwer
    i P hi A a.ν C₀ τ₀ hC₀ hτ₀ linear
  obtain ⟨l,hl,c',_,e,he,hprep⟩ := prepare a transition hm hv P
    ((Model.quadratic R).lift m) (Model.inclusion m) π
  let B := max (a.amplitude * l) (max a.C ‖π‖)
  obtain ⟨c,hc,τ,_,hfor⟩ := Model.concrete R gain hm hi hv a.amplitude B
  obtain ⟨δ₁,h₁,htail⟩ := tail_of_velocity_decay hm P hv hc
  let K := 4*a.C*(1+a.C*(a.amplitude*l))
  have hC := a.Cpos
  have hK : 0 < K := by
    have := a.κnn
    unfold K
    positivity
  let ε := min e (min (c/a.C) (min η η₁ / K))
  have hε : 0 < ε := lt_min he (lt_min (div_pos hc hC) (div_pos (lt_min hη hη₁) hK))
  have hec : ε*a.C ≤ c := (le_div_iff₀ hC).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hef : ε*K ≤ min η η₁ := (le_div_iff₀ hK).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ₂,h₂,hp⟩ := hprep ε hε (min_le_left _ _)
  obtain ⟨δ₃,h₃,hf⟩ := hfor ε hε
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro δ hδ hd
  let r := a.rates l hε hδ
  let θ : E → ℝ := transition.scaled a.amplitude δ
  have h := hp δ hδ (hd.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have d : Damping θ r.δ (r.γ+2) r.K := h.damping
  obtain ⟨t,hsize⟩ := h.outer
  obtain ⟨D⟩ := eqs r rfl rfl rfl rfl d h.graph h.small hsize.small
  have hfac : (r.factor : ℝ) ≤ min η η₁ := by rw [Linear.factor]; exact hef
  have hkb : r.K * r.δ ≤ B := by
    change a.amplitude * l / δ * δ ≤ B
    rw [div_mul_cancel₀ _ hδ.ne']
    exact le_max_left _ _
  have hpB : ‖D.spectral.πs‖ ≤ B := by
    rw [D.projection]
    exact le_max_of_le_right (le_max_right _ _)
  have fw := hf (r:=r) (hd.trans ((min_le_right _ _).trans (min_le_right _ _))) hkb
    (le_max_of_le_right (le_max_left _ _)) θ d.range d.off d.on d.lip D.spectral hpB
  have hquad : Quadratic D.L := by
    apply quadratic (M:=M) (i:=i) (Q:=(Model.quadratic R).lift m)
      (J:=Model.inclusion m) d
    intro x z hz
    exact (D.spectral.N_eq x z hz).trans (source_add hi _ _)
  have hr : r.radius ≤ c*r.δ := by
    change a.C * ε * δ ≤ c * δ
    rw [mul_comm a.C ε]
    exact mul_le_mul_of_nonneg_right hec hδ.le
  obtain ⟨h',hg,hL,hg'⟩ := ha r D.L rfl (hfac.trans (min_le_right _ _))
    h.small h.gap D.localize D.slow D.fast D.glue fw.reduction hquad D.translations _
    hr (htail r (hd.trans (min_le_left _ _))) fw.lifespans
  exact ⟨r,θ,d,D,h',rfl,rfl,rfl,rfl,rfl,hε,rfl,h.small,hfac.trans (min_le_left _ _),hg,hL,hg'⟩

end OuterCutoff

end ExactFluid
end
