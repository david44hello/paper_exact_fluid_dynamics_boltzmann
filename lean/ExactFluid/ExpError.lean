-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ExpError
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem exp_error (a b D : ℝ) (ha : |a| ≤ D) (hb : |b| ≤ D) :
    |Real.exp a - Real.exp b - (a - b)| ≤ D * Real.exp D * |a-b| := by
  have ht (x y : ℝ) :
      Real.exp x - Real.exp y ≤ (x - y) * Real.exp x := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y - x))
      (Real.exp_pos x).le
    rw [← Real.exp_add, sub_add_cancel] at h
    linarith only [h]
  have hD : 0 ≤ D := (abs_nonneg a).trans ha
  have he (x : ℝ) (hx : |x| ≤ D) :
      |Real.exp x - 1| ≤ D * Real.exp D := by
    have hx' := abs_le.mp hx
    apply abs_le.mpr
    constructor
    · have h1 : 1 ≤ Real.exp D := by
        linarith only [Real.add_one_le_exp D, hD]
      have hd := mul_le_mul_of_nonneg_left h1 hD
      linarith only [Real.add_one_le_exp x, hx'.1, hd]
    · have h := ht x 0
      rw [Real.exp_zero, sub_zero] at h
      exact h.trans (mul_le_mul hx'.2 (Real.exp_le_exp.mpr hx'.2)
        (Real.exp_pos x).le hD)
  have hu (x y : ℝ) (hx : |x| ≤ D) :
      Real.exp x - Real.exp y - (x - y) ≤ D * Real.exp D * |x - y| := by
    calc
      _ ≤ (Real.exp x - 1) * (x - y) := by
        linarith only [ht x y]
      _ ≤ |(Real.exp x - 1) * (x - y)| := le_abs_self _
      _ = |Real.exp x - 1| * |x - y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (he x hx) (abs_nonneg _)
  refine abs_le.mpr ⟨?_, hu a b ha⟩
  have h := hu b a hb
  rw [abs_sub_comm b a] at h
  linarith only [h]

end ExactFluid.ExpError
end
