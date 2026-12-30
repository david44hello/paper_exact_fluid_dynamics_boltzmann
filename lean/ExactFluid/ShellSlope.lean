-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ShellSlope
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-- Derivative of the mean distance from r e₁ to the sphere of radius t. -/
def shell (r t : ℝ) := if r ≤ t then t + r^2 / (3*t) else r + t^2 / (3*r)
def slope (r t : ℝ) := if r ≤ t then 2*r / (3*t) else 1 - t^2 / (3*r^2)

theorem shell_deriv {r t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => shell x t) (slope r t) r := by
  have hleft (x : ℝ) :
      HasDerivAt (fun y : ℝ => t + y^2 / (3*t)) (2*x / (3*t)) x := by
    have hsq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simp only [pow_two]
      rw [show 2*x = 1*x + x*1 by ring]
      exact (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    exact (hsq.div_const (3*t)).const_add t
  have hright (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => y + t^2 / (3*y)) (1 - t^2 / (3*x^2)) x := by
    have hden : HasDerivAt (fun y : ℝ => 3*y) 3 x := by
      simpa using (hasDerivAt_id' x).const_mul (3 : ℝ)
    have hnum : HasDerivAt (fun _ : ℝ => t^2) 0 x :=
      hasDerivAt_const x (t^2)
    have heq : 1 + (0 * (3*x) - t^2 * 3) / (3*x)^2 =
        1 - t^2 / (3*x^2) := by
      field_simp; ring
    rw [← heq]
    exact (hasDerivAt_id' x).add
      (hnum.div hden (show 3*x ≠ 0 by positivity))
  rcases lt_trichotomy r t with h | h | h
  · rw [slope, ite_eq_left h.le]
    apply (hleft r).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    simp only [shell, ite_eq_left (le_of_lt (show x < t from hx))]
  · subst r
    rw [slope, ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun x => shell x t)
        (2*t / (3*t)) (Iic t) t := by
      refine (hleft t).hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        simp only [shell, ite_eq_left (show x ≤ t from hx)]
      · simp [shell]
    have hr : HasDerivWithinAt (fun x => shell x t)
        (2*t / (3*t)) (Ioi t) t := by
      have heq : 2*t / (3*t) = 1 - t^2 / (3*t^2) := by
        field_simp; ring
      rw [heq]
      refine (hright t ht).hasDerivWithinAt.congr ?_ ?_
      · intro x hx
        simp only [shell, ite_eq_right (not_le.mpr (show t < x from hx))]
      · simp [shell]
    have hu : Iic t ∪ Ioi t = Set.univ := by
      ext x
      simp only [mem_union, mem_Iic, mem_Ioi, mem_univ, iff_true]
      exact le_or_gt x t
    have hd := hl.union hr
    rw [hu] at hd
    exact hasDerivWithinAt_univ.mp hd
  · rw [slope, ite_eq_right (not_le.mpr h)]
    apply (hright r (ht.trans h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    simp only [shell, ite_eq_right (not_le.mpr (show t < x from hx))]

theorem slope_bounds {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (2 / (3 * (1 + t))) * (r / Real.sqrt (1 + r^2)) ≤ slope r t ∧
    slope r t ≤ (1 + 1/t) * (r / Real.sqrt (1 + r^2)) := by
  set s := Real.sqrt (1 + r^2) with hsdef
  have hs : 0 < s := by
    rw [hsdef]
    positivity
  have hsq : s^2 = 1 + r^2 := by
    rw [hsdef]
    exact Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ s := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hs.le).mp
    linarith only [hsq, sq_nonneg r]
  have hrs : r ≤ s := by
    apply (sq_le_sq₀ hr hs.le).mp
    linarith only [hsq]
  have hsu : s ≤ 1 + r := by
    apply (sq_le_sq₀ hs.le (show 0 ≤ 1 + r by positivity)).mp
    linarith only [hsq, hr]
  have hu : 1 + 1/t = (t+1)/t := by
    rw [add_div, div_self ht.ne']
  simp only [hu, div_mul_div_comm]
  by_cases h : r ≤ t
  · rw [slope, ite_eq_left h]
    constructor
    · have hts : t ≤ (1+t)*s := by
        linarith only [mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 1+t by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hts hr]
    · have hst : 2*s ≤ 3*(t+1) := by
        linarith only [hsu, h, ht]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hst (mul_nonneg hr ht.le)]
  · have htr : t < r := lt_of_not_ge h
    have hrpos : 0 < r := ht.trans htr
    rw [slope, ite_eq_right h]
    have hfrac : t^2 / (3*r^2) ≤ 1/3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [(sq_le_sq₀ ht.le hr).mpr htr.le]
    constructor
    · calc
        _ ≤ (2 : ℝ) / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hrs, mul_nonneg ht.le hs.le]
        _ ≤ _ := by linarith only [hfrac]
    · calc
        1 - t^2 / (3*r^2) ≤ (1 : ℝ) := sub_le_self _ (by positivity)
        _ ≤ (t+1)*r / (t*s) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [mul_le_mul_of_nonneg_left hsu ht.le, htr]

end ExactFluid.ShellSlope
end
