-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.GraphData
public import ExactFluid.JointSource

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SplitBridge
open SpectralSplit SplitProjection OuterCutoff
open MemoryPDE (R1 GainLarge)

variable {m : Maxwell} {M : Gas} {T : Spectrum.Flow} {q γ a b η : ℝ}
    {P : Evolution Spectrum.Space} {Q : Splitting P.S γ}
    {F : Flow (realSlow P.S γ)} {D : Split q m F}

theorem measured_coordinates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Flow E} {S : Split q m L}
    {ι : Type} [Fintype ι] {e : Module.Basis ι ℝ E} {C : ℝ}
    (rep : Representation S e C) (ch : E ≃L[ℝ] E)
    {r : Graph.Rates} (A : PositiveFlow.Model q m M (S.change ch).i (S.change ch).data r) :
    A.Projectable (S.change ch).src := by
  have hm (t : ℝ) (H : ℝ → Gas) (hj : PositiveFlow.Joint 0 t H) :
      StronglyMeasurable ((Icc 0 t).indicator (fun s => (S.change ch).src (H s))) := by
    have he : (Icc 0 t).indicator (fun s => (S.change ch).src (H s)) =
        fun s => ch ((Icc 0 t).indicator (fun v => S.src (H v)) s) := by
      funext s
      by_cases hs : s ∈ Icc 0 t
      · rw [indicator_of_mem hs,indicator_of_mem hs]; rfl
      simp [hs]
    rw [he]
    exact ch.continuous.comp_stronglyMeasurable (PositiveFlow.Model.source_meas rep _ _ hj)
  exact ⟨fun hT hk hx hu => PositiveFlow.Model.driven_meas A _ hm hT hk hx hu,
    fun hT hk hx hu => PositiveFlow.Model.noise_meas A _ hm hT hk hx hu⟩

/-- Use the projection on the original slow space and its adapted norm.
The estimate of the response to sources is obtained on the entire
positive time axis. Only then is the graph slope chosen. -/
theorem construct (R : R1 q) (G : GainLarge q m) (hm : equilibrium q m M)
    (uniq : Manifold.FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (brouwer : Positive.Brouwer (realSlow P.S γ) 1)
    (hX : P.X = kineticX) (hS : Spectrum.linearFlow m (flow P.S))
    (ht : ∀ t ≥ 0, ∀ x, P.S t x = T t x)
    (horbits : FirstShellOrbits m (flow P.S)) (hc : ShiftCommutes P.S)
    (H : RealEstimates P Q m q a b) (hL : Matches Q F)
    (J : F.Estimates q m) (ha : J.a = a)
    (hi : ∀ e, density q (D.i e) =ᵐ[volume] physical m e)
    (hj : ∀ e, up (D.j e) = e)
    (hrep : Spectrum.representsSpace m T q γ D.i)
    {C Z : ℝ} (rep : let := H.finite; Representation D (Module.finBasis ℝ _) Z)
    (hC : 0 ≤ C) (hw : PhysicalPropagation D γ C)
    (hab : a < b) {μ : ℝ} (haμ : a < μ) (hμ : μ < γ)
    (d : AdaptedCoordinates Q μ) (hη : 0 < η) :
    ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
      Nonempty (GraphData R hm T γ η δ (F.change d.change) (D.change d.change) d.T) := by
  let := H.finite
  let := FiniteDimensional.completeSpace ℝ (realSlow P.S γ)
  have had (x : realSlow P.S γ) :
      -μ * ‖x‖^2 ≤ inner ℝ ((F.change d.change).A x) x := by
    rw [hL.generator_eq H d]
    exact d.lower x
  have hq := R.exponent
  have stable := (MatchedMaxwell.companion hq hm near).stable uniq
  obtain ⟨C₀,hC₀,τ,hτ,lin⟩ := TrackingSpace.adapted_response R G hm J
    (ha.trans_lt (haμ.trans hμ)) hC hw stable d.change
  have hc' := hL.adapted_commute H hab hc d
  have hsrc := hL.adapted_src_shift H hab hc D rep d
  have hP := hL.adapted_data_shift H hab hc D rep d
  obtain ⟨δ₀,h₀,h⟩ := uniform_graph R G hm uniq near brouwer (slow_bound hX H hi d)
    ((J.pos.trans_eq ha).trans haμ) hμ had hC (change_propagation hw d.change)
    (fun A => measured_coordinates rep d.change A) (hL.lift_curves R hm hj hS d.change)
    d.T (adapted_i_shift H hab hc D hi d) hP hsrc hc' hC₀ hτ lin hη
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ hu
  obtain ⟨W⟩ := h δ hδ hu
  obtain ⟨Z,hZ⟩ := W.planar_data (hL.selection H hi d horbits)
    d.continuous_T_clm d.T_zero d.T_add hc' hsrc
  have hi' : Spectrum.representsSpace m T q γ (D.change d.change).i := by
    refine ⟨fun _ => hrep.1 _,?_⟩
    intro f hf
    obtain ⟨x,hx⟩ := hrep.2 f hf
    refine ⟨d.change x,?_⟩
    change density q (D.i (d.change.symm (d.change x))) =ᵐ[volume] f
    rwa [d.change.symm_apply_apply]
  exact ⟨⟨hi',hL.projects hj ht d.change,W,Z,hZ⟩⟩

end SplitBridge

end ExactFluid
end
