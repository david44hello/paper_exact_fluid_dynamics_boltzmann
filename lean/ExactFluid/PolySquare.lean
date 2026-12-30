-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PolySquare
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)

open MeasureTheory.Measure in
private theorem integrable_weight_sq :
    Integrable (fun v : V => (1 / (1 + ‖v‖ ^ 2)) ^ 2) volume := by
  have hd : (Module.finrank ℝ V : ℝ) < 4 := by
    norm_num [V]
  have hi : Integrable (fun v : V => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume := by
    apply integrable_rpow_neg_one_add_norm_sq
    exact hd
  have heq : (fun v : V => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) =
      (fun v : V => (1 / (1 + ‖v‖ ^ 2)) ^ 2) := by
    funext v
    rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (show 0 ≤ 1 + ‖v‖ ^ 2 by positivity),
      Real.rpow_natCast, one_div, inv_pow]
  rw [heq] at hi
  exact hi

theorem square (u : V → ℂ) (hu : AEStronglyMeasurable u volume) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ᵐ v, ‖u v‖ ≤ A * (1 / (1 + ‖v‖^2))) : MemLp u 2 := by
  apply (memLp_two_iff_integrable_sq_norm hu).2
  refine (integrable_weight_sq.const_mul (A ^ 2)).mono' ?_ ?_
  · simp only [sq]
    exact hu.norm.mul hu.norm
  · filter_upwards [h] with v hv
    change ‖‖u v‖ ^ 2‖ ≤ A ^ 2 * (1 / (1 + ‖v‖ ^ 2)) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (show 0 ≤ A * (1 / (1 + ‖v‖ ^ 2)) by positivity)]
    exact hv

end ExactFluid.PolySquare
end
