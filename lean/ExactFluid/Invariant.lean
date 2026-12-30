-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Manifold
public import ExactFluid.UniformTracking

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ExactFluid.Manifold ExactFluid.Graph

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {S H Y : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Theorem 2.1 for a specified slow/fast decomposition. The hypotheses
list the remaining kinetic inputs before either fixed point is constructed. -/
theorem invariant_manifold [FiniteDimensional ℝ E] (m : Maxwell) (q : ℝ) (M : Gas)
    (hm : equilibrium q m M) (r : Rates) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (hi : ∀ x, P (i x) = x) (A : Box → E →ₗᵢ[ℝ] E) (L : Dynamics r P S)
    (hs : r.Small) (hgap : r.μ < r.ν) (aut : L.Autonomous)
    (slow : L.FiniteSlow) (fast : L.ForcedFast) (join : L.Joins)
    (split : Splits q M hi L) (short : ShortControl q M i P r)
    (shoot : Shooting M hi L) (quadratic : Quadratic L) (sym : Translations i L A)
    (stable : Stable q M)
    (R1 : ∀ U V, solution q U → solution q V → U 0 = V 0 → U = V)
    (C τ : ℝ) (hC : 0 < C) (hτ : 0 < τ) (hsmall : C * (r.factor : ℝ) * C < 1/2)
    (stability : ∀ F, solution q F → dist (F 0) M < τ →
      ∀ t, ‖F t - M‖ ≤ C * dist (F 0) M)
    (linear : ∀ F, solution q F → dist (F 0) M < τ →
      Tracking.boundedResponse m q r.ν i P F H Y C (dist (F 0) M)) :
    ∃ h : E → Gas, FluidGraph q M i P r.δ r.ν A h ∧ LipschitzWith r.factor h ∧
      ∃ g : Disk E r → Fast P, L.Properties g ∧ h = extend g := by
  obtain ⟨g,hg,_⟩ := L.invariant_graph_of_finite hs aut slow fast
  have hz := extend_zero hg split hm
  have hpos := graph_nonnegative hg shoot
  have hl := extend_lipschitz hg.lip
  have hr := nearRadius_pos r i P
  have ht : Tracking.invariantTube q M (graphSet M i (extend g) r.δ) (nearRadius r i P / 2) := by
    intro G hG h0 hb
    apply signed_invariance hg join split G hG h0
    intro t
    rw [dist_eq_norm]
    exact (hb t).trans_lt (half_lt_self hr)
  refine ⟨extend g, ?_, hl, g, hg, rfl⟩
  refine ⟨r.δpos, r.μpos.trans hgap, hz, extend_kernel g, ⟨_,hl⟩,
    tangency hs hgap hg (zero_past split hm) quadratic hz, hpos, ⟨_,hr,?_⟩, ?_,
    global_near hg join split shoot stable, ?_, ?_, graph_translation hm hg sym⟩
  · intro m' v hv hn
    exact equilibrium_on_graph hg split hv hn
  · intro G hG h0 T hT
    exact continuation hg join split short hG h0 hT
  · refine Tracking.uniform_attraction (H := H) (Y := Y) m q r.ν M i P (extend g)
      r.δ r.factor C _ τ (r.μpos.trans hgap) (extend_kernel g) hi (by positivity) r.δpos
      hC (half_pos hr) hτ hsmall hz ?_ ht hpos stability R1 ?_ linear
    · intro x y
      simpa only [dist_eq_norm] using hl.dist_le_mul x y
    · intro G J hG hg' hJ hj'
      exact ⟨r.μ,backConstant i P,hgap,by unfold backConstant; positivity,
        backward_zero hs hg split hG.2.2 hJ.2.2 hg' hj'⟩
  · intro a x
    exact shift_extend hg sym a x

/-- Corollary 2.10 without the optional fluid cutoff, now deduced from one graph. -/
theorem FluidGraph.planar_partner {q δ γ : ℝ} {M : Gas} {i : E →L[ℝ] Gas}
    {P : Gas →L[ℝ] E} {A : Box → E →ₗᵢ[ℝ] E} {h : E → Gas}
    (H : FluidGraph q M i P δ γ A h) {F : Orbit} (hF : solution q F) (hp : planar F)
    (decay : relaxes F M) :
    ∃ s : ℝ≥0, ∃ G : Orbit, partner q γ (graphSet M i h δ) (tailOrbit F s) G ∧
      (∀ J, partner q γ (graphSet M i h δ) (tailOrbit F s) J → J = G) ∧ planar G := by
  obtain ⟨r,hr,ht⟩ := H.unique_partner
  obtain ⟨s,G,hp',hu,hplan,_⟩ := large_planar hF hp decay hr ht H.invariant
  exact ⟨s,G,hp',hu,hplan⟩

end ExactFluid
end
