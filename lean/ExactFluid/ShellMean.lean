-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ShellMean
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

private lemma sq_three_halves (a : ℝ) :
    (a^2) ^ ((3:ℝ)/2) = |a|^3 := by
  rw [show (3:ℝ)/2 = ((1:ℝ)/2) * ((3:ℕ) : ℝ) by norm_num,
      Real.rpow_mul (sq_nonneg a), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

private lemma shell_deriv (r t x : ℝ) :
    HasDerivAt (fun y : ℝ => (r^2+t^2-2*r*t*y) ^ ((3:ℝ)/2))
      (-3*r*t * Real.sqrt (r^2+t^2-2*r*t*x)) x := by
  have hlin : HasDerivAt (fun y : ℝ => r^2+t^2-2*r*t*y) (-(2*r*t)) x := by
    have h := (hasDerivAt_const x (r^2+t^2)).sub
      ((hasDerivAt_id' x).const_mul (2*r*t))
    simp only [mul_one, zero_sub] at h
    exact h
  have hp := hlin.rpow_const (Or.inr (show (1:ℝ) ≤ 3/2 by norm_num))
  convert hp using 1
  rw [Real.sqrt_eq_rpow, show (3:ℝ)/2 - 1 = 1/2 by norm_num]
  ring

theorem spherical_distance (r t : ℝ) (hr : 0 ≤ r) (ht : 0 < t) :
    (∫ x in (-1:ℝ)..1, Real.sqrt (r^2+t^2-2*r*t*x)) =
      2 * (if r ≤ t then t + r^2 / (3*t) else r + t^2 / (3*r)) := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    norm_num [ht.le, Real.sqrt_sq ht.le, abs_of_pos ht,
      intervalIntegral.integral_const, smul_eq_mul]
  have hi :
      (-3*r*t) * (∫ x in (-1:ℝ)..1, Real.sqrt (r^2+t^2-2*r*t*x)) =
        (r^2+t^2-2*r*t*1) ^ ((3:ℝ)/2) -
        (r^2+t^2-2*r*t*(-1)) ^ ((3:ℝ)/2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (r^2+t^2-2*r*t*y) ^ ((3:ℝ)/2))
      (fun x _ => shell_deriv r t x) ?_
    apply Continuous.intervalIntegrable
    fun_prop
  rw [show r^2+t^2-2*r*t*1 = (r-t)^2 by ring,
      show r^2+t^2-2*r*t*(-1) = (r+t)^2 by ring,
      sq_three_halves, sq_three_halves, abs_of_pos (add_pos hr ht)] at hi
  apply mul_left_cancel₀ (show (-3:ℝ)*r*t ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') ht.ne')
  rw [hi]
  by_cases h : r ≤ t
  · rw [ite_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    field_simp [ht.ne']
    ring
  · rw [ite_eq_right h, abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]
    field_simp [hr.ne']
    ring

end ExactFluid.ShellMean
end
