-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Fourier
public import ExactFluid.Fields

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Fluid

/-- Proposition 2.7 from the slow-mode estimates and moment conservation.
Both the choice of K and the smallness threshold precede the graph. -/
theorem determination (p : Constants) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (q γ : ℝ) (i : E →L[ℝ] Gas),
      6 < q → γ ≤ cStar * ρ → SlowEstimates p q ρ γ i →
      (∀ G, solution q G → conserves q K G) →
      (∀ x k, active q (i x) k → k ∈ K) ∧
      Function.Injective (fun x => moments q K (i x)) ∧
      ∃ (D : Fields K →L[ℝ] E) (η : ℝ), 0 < η ∧
        (∀ x, D (moments q K (i x)) = x) ∧
        ∀ (M : Gas) (h : E → Gas) (δ : ℝ),
          (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
            ‖h x - h y‖ ≤ η * ‖x - y‖) → closedLaw q (graphSet M i h δ) K D := by
  obtain ⟨cStar, hpos, hs⟩ := finite_recovery p
  refine ⟨cStar, hpos, ?_⟩
  intro ρ hρ
  obtain ⟨K, hK⟩ := hs ρ hρ
  refine ⟨K, ?_⟩
  intro E _ _ _ q γ i hq hγ he hc
  obtain ⟨⟨J,hJ⟩,⟨Φ,hΦ⟩⟩ := moment_maps q hq K
  obtain ⟨hsupp, hin⟩ := hK q γ i hγ he
  have inj := hin J hJ
  obtain ⟨D, hd, hlaw⟩ := fluid_coordinates q K i J Φ hJ hΦ inj hc
  let η := 1 / (2 * (1 + ‖D‖ * ‖J‖))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨hsupp,?_,D,η,hη,?_,?_⟩
  · intro x y hxy
    apply inj
    simpa only [ContinuousLinearMap.comp_apply, hJ] using hxy
  · intro x
    rw [← hJ]
    exact hd _
  · intro M h δ hh
    apply hlaw M h δ η hη.le hh
    unfold η
    field_simp
    linarith

/-- Large planar solutions, elapsed time coordinates. Only one partner tracks
at the prescribed rate. The reduced ODE is the one arising from conservation. -/
theorem planar_law {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q γ r : ℝ} {M : Gas} {S : Set Gas} {F : Orbit} {K : Finset Wave}
    {D : Fields K →L[ℝ] E} (hF : solution q F) (hp : planar F)
    (decay : relaxes F M) (hr : 0 < r) (track : trackingNear q γ r M S)
    (hs : translationInvariant S) (hl : closedLaw q S K D) :
    ∃ (s : ℝ≥0) (G : Orbit) (V : E → E) (C : ℝ), partner q γ S (tailOrbit F s) G ∧
      (∀ H, partner q γ S (tailOrbit F s) H → H = G) ∧ planar G ∧
      fluidODE q K D V G ∧ (∀ t, V (D (moments q K (G t))) = D (flux q K (G t))) ∧
      (∀ x ∈ (fun g => D (moments q K g)) '' S, ∀ y ∈ (fun g => D (moments q K g)) '' S,
        ‖V x - V y‖ ≤ C * ‖x-y‖) := by
  obtain ⟨s,G,hG,hu,hpG,hode⟩ := large_planar hF hp decay hr track hs
  obtain ⟨R,V,C,_,hrc,_,hV,hL,hsol⟩ := hl
  refine ⟨s,G,V,C,hG,hu,hpG,hode K D V hsol,?_,hL⟩
  intro t
  rw [hV, hrc _ (hG.2.1 _)]

end Fluid

end ExactFluid
end
