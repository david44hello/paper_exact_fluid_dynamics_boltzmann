-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ShadowBall
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {H X Y E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed point for the shadowing correction. S solves the source equation with
decay at infinity and zero initial fast data, T gives the initial fast data term. -/
theorem solve (S : Y →L[ℝ] H) (T : X →L[ℝ] H)
    (P : H →L[ℝ] E) (h : E → X) (Γ : H → Y) (a : E) (b : X)
    (L δ R : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (_hL : 0 ≤ L)
    (hh : ∀ x y, ‖h x - h y‖ ≤ δ * ‖x - y‖)
    (hΓ : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖Γ x - Γ y‖ ≤ L * ‖x-y‖)
    (hz : Γ 0 = 0) (hinit : ‖T (h a - b)‖ ≤ R/2)
    (hsmall : ‖S‖ * L + ‖T‖ * δ * ‖P‖ ≤ 1/2) :
    ∃! x : H, ‖x‖ ≤ R ∧ x = S (Γ x) + T (h (a + P x) - b) := by
  let F : H → H := fun x => S (Γ x) + T (h (a + P x) - b)
  have hF (x y : H) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖F x - F y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    have hS : ‖S (Γ x - Γ y)‖ ≤ ‖S‖ * (L * ‖x - y‖) :=
      (S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hΓ x y hx hy) (norm_nonneg _))
    have hP : a + P x - (a + P y) = P (x - y) := by
      rw [map_sub]
      abel
    have hh' : ‖h (a + P x) - h (a + P y)‖ ≤
        δ * (‖P‖ * ‖x - y‖) := by
      refine (hh _ _).trans (mul_le_mul_of_nonneg_left ?_ hδ)
      rw [hP]
      exact P.le_opNorm _
    have hT : ‖T (h (a + P x) - h (a + P y))‖ ≤
        ‖T‖ * (δ * (‖P‖ * ‖x - y‖)) :=
      (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hh' (norm_nonneg _))
    have heq : F x - F y =
        S (Γ x - Γ y) + T (h (a + P x) - h (a + P y)) := by
      simp only [F, map_sub]
      abel
    rw [heq]
    calc
      ‖S (Γ x - Γ y) + T (h (a + P x) - h (a + P y))‖
          ≤ ‖S (Γ x - Γ y)‖ + ‖T (h (a + P x) - h (a + P y))‖ :=
            norm_add_le _ _
      _ ≤ ‖S‖ * (L * ‖x - y‖) + ‖T‖ * (δ * (‖P‖ * ‖x - y‖)) :=
            add_le_add hS hT
      _ = (‖S‖ * L + ‖T‖ * δ * ‖P‖) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hF0 : ‖F 0‖ ≤ R / 2 := by
    simpa only [F, hz, map_zero, add_zero, zero_add] using hinit
  have hmap (x : H) (hx : ‖x‖ ≤ R) : ‖F x‖ ≤ R := by
    have hdiff := hF x 0 hx (by simpa using hR)
    rw [sub_zero] at hdiff
    have hadd : ‖F x‖ ≤ ‖F x - F 0‖ + ‖F 0‖ := by
      simpa only [sub_add_cancel] using norm_add_le (F x - F 0) (F 0)
    linarith only [hadd, hdiff, hF0, hx]
  let B : Set H := Metric.closedBall (0 : H) R
  have hmem (x : H) : x ∈ B ↔ ‖x‖ ≤ R := by
    simp only [B, Metric.mem_closedBall, dist_zero_right]
  have hclosed : IsClosed B := by
    have heq : B = {x : H | ‖x‖ ≤ R} := Set.ext hmem
    rw [heq]
    exact isClosed_le continuous_norm continuous_const
  let : CompleteSpace ↥B := hclosed.completeSpace_coe
  let x₀ : ↥B := ⟨0, (hmem 0).mpr (by simpa using hR)⟩
  let G : ↥B → ↥B := fun x =>
    ⟨F x.val, (hmem _).mpr (hmap x.val ((hmem _).mp x.property))⟩
  let k : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hk : k < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  have hG : ContractingWith k G := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ (1 / 2 : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact hF x.val y.val ((hmem _).mp x.property) ((hmem _).mp y.property)
  obtain ⟨u, hu, _⟩ := hG.exists_fixedPoint x₀ (edist_ne_top _ _)
  have huF : F u.val = u.val := by
    exact congrArg Subtype.val (show G u = u from hu)
  have huR : ‖u.val‖ ≤ R := (hmem _).mp u.property
  refine ⟨u.val, ⟨huR, huF.symm⟩, ?_⟩
  rintro y ⟨hy, hyF⟩
  change y = F y at hyF
  have hd := hF y u.val hy huR
  rw [← hyF, huF] at hd
  have hzero : ‖y - u.val‖ = 0 := by
    linarith only [hd, norm_nonneg (y - u.val)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end ExactFluid.ShadowBall
end
