-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.HolderScale
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-- Cancellation of the radial factor in Hölder's inequality with p = 5/3. -/
theorem scale (A B R k : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) (hk : 0 < k) :
    (A / R) ^ (2 / 5 : ℝ) * (B / k * R ^ (2 / 3 : ℝ)) ^ (3 / 5 : ℝ) =
      A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ) / k ^ (3 / 5 : ℝ) := by
  have hne : R ^ (2 / 5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  rw [Real.div_rpow hA hR.le,
    Real.mul_rpow (div_nonneg hB hk.le) (Real.rpow_nonneg hR.le _),
    Real.div_rpow hB hk.le,
    ← Real.rpow_mul hR.le,
    show (2 / 3 : ℝ) * (3 / 5) = 2 / 5 by norm_num]
  rw [← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hne, mul_div_assoc]

theorem holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ) (hf : MemLp f (ENNReal.ofReal (5/2)) μ)
    (hg : MemLp g (ENNReal.ofReal (5/3)) μ)
    (A B R k : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 < R) (hk : 0 < k)
    (hi : (∫ w, ‖f w‖ ^ (5/2 : ℝ) ∂μ) ≤ A / R)
    (hj : (∫ w, ‖g w‖ ^ (5/3 : ℝ) ∂μ) ≤ B / k * R ^ (2/3 : ℝ)) :
    (∫ w, ‖f w‖ * ‖g w‖ ∂μ) ≤
      A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ) / k ^ (3 / 5 : ℝ) := by
  have hpq : Real.HolderConjugate (5 / 2) (5 / 3) := by
    constructor <;> norm_num
  have hfi : 0 ≤ ∫ w, ‖f w‖ ^ (5 / 2 : ℝ) ∂μ :=
    integral_nonneg fun w => Real.rpow_nonneg (norm_nonneg (f w)) _
  have hgi : 0 ≤ ∫ w, ‖g w‖ ^ (5 / 3 : ℝ) ∂μ :=
    integral_nonneg fun w => Real.rpow_nonneg (norm_nonneg (g w)) _
  calc
    (∫ w, ‖f w‖ * ‖g w‖ ∂μ) ≤
        (∫ w, ‖f w‖ ^ (5 / 2 : ℝ) ∂μ) ^ (2 / 5 : ℝ) *
        (∫ w, ‖g w‖ ^ (5 / 3 : ℝ) ∂μ) ^ (3 / 5 : ℝ) := by
      have h := integral_mul_norm_le_Lp_mul_Lq
        (μ := μ) (f := f) (g := g) hpq hf hg
      simpa only [one_div,
        show (5 / 2 : ℝ)⁻¹ = 2 / 5 by norm_num,
        show (5 / 3 : ℝ)⁻¹ = 3 / 5 by norm_num] using h
    _ ≤ (A / R) ^ (2 / 5 : ℝ) *
        (B / k * R ^ (2 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
      exact mul_le_mul
        (Real.rpow_le_rpow hfi hi (by norm_num))
        (Real.rpow_le_rpow hgi hj (by norm_num))
        (Real.rpow_nonneg hgi _)
        (Real.rpow_nonneg (div_nonneg hA hR.le) _)
    _ = A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ) / k ^ (3 / 5 : ℝ) :=
      scale A B R k hA hB hR hk

end ExactFluid.HolderScale
end
