-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.KernelBound
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-- Pointwise domination of the two terms in the conjugated Grad kernel. -/
theorem major (A B s z r t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hst : s ≤ r + t) (hz : |z| ≤ (r+t)/2) :
    |B * (1/s * Real.exp (-(s^2)/8 - z^2/2)) -
     A * (s * Real.exp (-(r^2+t^2)/4))| ≤
      (B + 16*A) / s * Real.exp (-(s^2+z^2)/20) := by
  have hrt : (r+t)^2 ≤ 2 * (r^2+t^2) := by
    linarith only [sq_nonneg (r-t)]
  have hs2 : s^2 ≤ 2 * (r^2+t^2) := by
    have h := mul_le_mul hst hst hs.le (add_nonneg hr ht)
    linarith only [h, hrt]
  have hz2 : z^2 ≤ (r^2+t^2)/2 := by
    have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at h
    linarith only [h, hrt]
  have hsum : 2 * (s^2+z^2) ≤ 5 * (r^2+t^2) := by
    linarith only [hs2, hz2]
  have hgain : Real.exp (-(s^2)/8 - z^2/2) ≤
      Real.exp (-(s^2+z^2)/20) := by
    apply Real.exp_le_exp.mpr
    linarith only [sq_nonneg s, sq_nonneg z]
  have hpoly : s^2 ≤ 16 * Real.exp ((r^2+t^2)/8) := by
    linarith only [hs2, Real.add_one_le_exp ((r^2+t^2)/8)]
  have hloss : s^2 * Real.exp (-(r^2+t^2)/4) ≤
      16 * Real.exp (-(s^2+z^2)/20) := by
    calc
      _ ≤ 16 * Real.exp ((r^2+t^2)/8) * Real.exp (-(r^2+t^2)/4) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 16 * Real.exp ((r^2+t^2)/8 + (-(r^2+t^2)/4)) := by
        rw [Real.exp_add, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 16)
        apply Real.exp_le_exp.mpr
        linarith only [hsum]
  have hposB : 0 ≤ B * (1/s * Real.exp (-(s^2)/8 - z^2/2)) := by
    positivity
  have hposA : 0 ≤ A * (s * Real.exp (-(r^2+t^2)/4)) := by
    positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hposB, abs_of_nonneg hposA]
  calc
    _ = (B * Real.exp (-(s^2)/8 - z^2/2) +
        A * (s^2 * Real.exp (-(r^2+t^2)/4))) / s := by
      field_simp
    _ ≤ (B * Real.exp (-(s^2+z^2)/20) +
        A * (16 * Real.exp (-(s^2+z^2)/20))) / s := by
      exact div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hgain hB)
          (mul_le_mul_of_nonneg_left hloss hA)) hs.le
    _ = _ := by ring

end ExactFluid.KernelBound
end
