-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.MomentWeights
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
theorem integrable_cubic (q : ℝ) (hq : 6 < q) :
    Integrable (fun v : V => (1 + ‖v‖^3) / (Real.sqrt (1+‖v‖^2))^q) := by
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V]
  have hr : (Module.finrank ℝ V : ℝ) < q - 3 := by
    rw [hdim]
    norm_num
    linarith
  have hpow (v : V) :
      (Real.sqrt (1 + ‖v‖ ^ 2)) ^ (-(q - 3)) =
        (1 + ‖v‖ ^ 2) ^ (-(q - 3) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (-(q - 3)) = -(q - 3) / 2 by ring]
  have hi : Integrable
      (fun v : V => (Real.sqrt (1 + ‖v‖ ^ 2)) ^ (-(q - 3))) volume := by
    simp_rw [hpow]
    exact integrable_rpow_neg_one_add_norm_sq
      (E := V) (μ := volume) (r := q - 3) hr
  refine (hi.const_mul (2 : ℝ)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with v
    let s := Real.sqrt (1 + ‖v‖ ^ 2)
    have hs : 0 < s := by
      dsimp [s]
      positivity
    have h1 : 1 ≤ s := by
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 from
          le_add_of_nonneg_right (sq_nonneg _))
    have hv : ‖v‖ ≤ s := by
      simpa only [Real.sqrt_sq (norm_nonneg v)] using
        Real.sqrt_le_sqrt (show ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 from
          le_add_of_nonneg_left zero_le_one)
    have hc : 1 + ‖v‖ ^ 3 ≤ 2 * s ^ 3 := by
      rw [two_mul]
      exact add_le_add (one_le_pow₀ h1)
        (pow_le_pow_left₀ (norm_nonneg v) hv 3)
    have h3 : s ^ (3 : ℝ) = s ^ (3 : ℕ) := by
      simp
    change ‖(1 + ‖v‖ ^ 3) / s ^ q‖ ≤ 2 * s ^ (-(q - 3))
    rw [Real.norm_of_nonneg (by positivity), neg_sub, Real.rpow_sub hs,
      h3, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (by positivity)

end ExactFluid.MomentWeights
end
