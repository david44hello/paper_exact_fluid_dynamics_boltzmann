-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.SplitKernel
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem split_kernel (c s z d A : ℝ) (_hc : 0 < c) (hs : 0 < s) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (K : ℂ) (h : ‖K‖ ≤ A / s * Real.exp (-(s^2+z^2)/20))
    (hc' : c ≤ 1/40) :
    ‖K‖ / d ≤ A * (‖1/s * Real.exp (-c*(s^2+z^2))‖ *
                      ‖Real.exp (-c*(s^2+z^2)) / d‖) := by
  have h₁ : 0 ≤ 1/s * Real.exp (-c*(s^2+z^2)) := by positivity
  have h₂ : 0 ≤ Real.exp (-c*(s^2+z^2)) / d := by positivity
  have he : -(s^2+z^2)/20 ≤ -c*(s^2+z^2) + -c*(s^2+z^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hc'
      (show 0 ≤ s^2 + z^2 by positivity)]
  rw [Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
  calc
    ‖K‖ / d ≤ (A / s * Real.exp (-(s^2+z^2)/20)) / d :=
      div_le_div_of_nonneg_right h hd
    _ ≤ (A / s * Real.exp (-c*(s^2+z^2) + -c*(s^2+z^2))) / d :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
          (div_nonneg hA hs.le)) hd
    _ = _ := by
      rw [Real.exp_add]
      simp only [div_eq_mul_inv]
      ring

theorem powered (c s z d : ℝ) (hd : 0 ≤ d) :
    ‖Real.exp (-c*(s^2+z^2)) / d‖ ^ (5/3 : ℝ) =
     Real.exp (-(c*(5/3))*(s^2+z^2)) / (d^2)^(5/6:ℝ) := by
  have hpos : 0 ≤ Real.exp (-c*(s^2+z^2)) / d := by positivity
  have hpow : (d^2)^(5/6 : ℝ) = d^(5/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
    congr 1
    norm_num
  rw [Real.norm_of_nonneg hpos, Real.div_rpow (Real.exp_pos _).le hd,
    ← Real.exp_mul, hpow]
  rw [show -c*(s^2+z^2)*(5/3 : ℝ) = -(c*(5/3))*(s^2+z^2) by ring]

end ExactFluid.SplitKernel
end
