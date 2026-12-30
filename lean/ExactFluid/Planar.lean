-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Kinetic

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

theorem relaxes.entry {F : Orbit} {M : Gas} (h : relaxes F M)
    {r : ℝ} (hr : 0 < r) : ∃ t : ℝ≥0, dist (F t) M < r := by
  obtain ⟨l, hl, C, hC, h⟩ := h
  let t : ℝ≥0 := ⟨(C/r)/l, by positivity⟩
  have ht : l * (t : ℝ) = C/r := by
    change l * (C/r/l) = _
    field_simp
  refine ⟨t, (h t).trans_lt ?_⟩
  rw [ht, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm r]
  exact (div_lt_iff₀ hr).mp ((lt_add_one _).trans_le (Real.add_one_le_exp _))

theorem planar.restart {F : Orbit} (h : planar F) (s : ℝ≥0) : planar (tailOrbit F s) :=
  fun a ha t => h a ha (s+t)

theorem partner.planar_of_unique {q γ : ℝ} {S : Set Gas} {F G : Orbit}
    (hp : partner q γ S F G) (hu : ∀ H, partner q γ S F H → H = G)
    (hs : translationInvariant S) (hf : planar F) : planar G := by
  intro a ha t
  have same : translate a G = G := by
    apply hu
    refine ⟨hp.1.shifted a, fun u => hs a _ (hp.2.1 u), ?_⟩
    obtain ⟨C, hC, h⟩ := hp.2.2
    refine ⟨C, hC, fun u => ?_⟩
    change _ * dist (F u) (shift a (G u)) ≤ C
    rw [← hf a ha u, shift_dist]
    exact h u
  exact congrFun same t

/-- Corollary 2.10, with the consequences of Theorems 1.5 and 2.1 named separately.
The partner starting at time s is parametrized by elapsed time t ≥ 0. -/
theorem large_planar {q γ r : ℝ} {M : Gas} {S : Set Gas} {F : Orbit}
    (hF : solution q F) (hplanar : planar F)
    (relaxation : relaxes F M) (hr : 0 < r)
    (tracking : trackingNear q γ r M S) (invariance : translationInvariant S) :
    ∃ s : ℝ≥0, ∃ G : Orbit, partner q γ S (tailOrbit F s) G ∧
      (∀ H, partner q γ S (tailOrbit F s) H → H = G) ∧ planar G ∧
      (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (K : Finset Wave) (D : Fields K →L[ℝ] E) (V : E → E),
        (∀ H : Orbit, solution q H → onGraph S H → fluidODE q K D V H) →
          fluidODE q K D V G) := by
  obtain ⟨s, hentry⟩ := relaxation.entry hr
  have hnear : dist (tailOrbit F s 0) M < r := by simpa [tailOrbit] using hentry
  obtain ⟨G, hp, hu⟩ := tracking _ (hF.restart s) hnear
  refine ⟨s, G, hp, hu, hp.planar_of_unique hu invariance (hplanar.restart s), ?_⟩
  intro E _ _ K D V hlaw
  exact hlaw G hp.1 hp.2.1

end ExactFluid
end
