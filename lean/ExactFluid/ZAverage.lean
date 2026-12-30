-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ZAverage
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

private lemma affine_integral_le (g : ℝ → ℝ) (hg : Integrable g)
    (hg0 : ∀ x, 0 ≤ g x) (r t : ℝ) (hr : 0 < r) :
    (∫ x in (-1 : ℝ)..1, g (r * x + t)) ≤ (∫ x : ℝ, g x) / r := by
  have hscale :
      (∫ x in (-1 : ℝ)..1, g (r * x + t)) =
        r⁻¹ • (∫ x in r * (-1)..r * 1, g (x + t)) := by
    apply intervalIntegral.integral_comp_mul_left (f := fun y : ℝ => g (y + t))
    exact hr.ne'
  have hshift :
      (∫ x in r * (-1)..r * 1, g (x + t)) =
        (∫ x in r * (-1) + t..r * 1 + t, g x) := by
    apply intervalIntegral.integral_comp_add_right (f := g)
  have hab : r * (-1) + t ≤ r * 1 + t := by linarith
  rw [hscale, hshift, smul_eq_mul, mul_comm (r⁻¹), ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hr.le
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hg (ae_of_all _ hg0)

theorem average (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 ≤ r → ∀ s : ℝ,
      (∫ x in (-1 : ℝ)..1, Real.exp (-c * (r*x+s/2)^2)) ≤
        C / Real.sqrt (1 + r^2) := by
  let g : ℝ → ℝ := fun x => Real.exp (-c * x ^ 2)
  have hg : Integrable g := integrable_exp_neg_mul_sq hc
  have hg0 : ∀ x, 0 ≤ g x := fun x => (Real.exp_pos _).le
  let I : ℝ := ∫ x : ℝ, g x
  have hI : 0 ≤ I := integral_nonneg hg0
  refine ⟨2 * (2 + I), by positivity, ?_⟩
  intro r hr s
  have hs : 0 < Real.sqrt (1 + r ^ 2) := by positivity
  rcases le_total (1 : ℝ) r with h | h
  · have hr' : 0 < r := lt_of_lt_of_le zero_lt_one h
    have hbound : Real.sqrt (1 + r ^ 2) ≤ 2 * r := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (r - 1)]
    calc
      _ ≤ I / r := affine_integral_le g hg hg0 r (s / 2) hr'
      _ ≤ 2 * (2 + I) / Real.sqrt (1 + r ^ 2) := by
        rw [div_le_div_iff₀ hr' hs]
        calc
          I * Real.sqrt (1 + r ^ 2) ≤ I * (2 * r) :=
            mul_le_mul_of_nonneg_left hbound hI
          _ ≤ 2 * (2 + I) * r := by nlinarith
  · have hbound : Real.sqrt (1 + r ^ 2) ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) hr]
    calc
      _ ≤ (∫ _x in (-1 : ℝ)..1, (1 : ℝ)) := by
        apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        · apply Continuous.intervalIntegrable
          fun_prop
        · apply Continuous.intervalIntegrable
          exact continuous_const
        · intro x _
          exact Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
      _ = 2 := by norm_num [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ 2 * (2 + I) / Real.sqrt (1 + r ^ 2) := by
        rw [le_div_iff₀ hs]
        linarith

end ExactFluid.ZAverage
end
