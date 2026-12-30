-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.VidavWeight
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem polynomial_absorb (b : ℝ) (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ u ≥ (0:ℝ), (1+u)^(3/2:ℝ) ≤ C * Real.exp (b*u) := by
  refine ⟨(1 + 2 / b)^2, by positivity, ?_⟩
  intro u hu
  have hx : 0 ≤ b * u / 2 := by positivity
  have he := Real.add_one_le_exp (b * u / 2)
  have h₁ : 1 ≤ Real.exp (b * u / 2) := by
    linarith only [hx, he]
  have h₂ : b * u / 2 ≤ Real.exp (b * u / 2) := by
    linarith only [he]
  have hlin : 1 + u ≤ (1 + 2 / b) * Real.exp (b * u / 2) := by
    rw [add_mul, one_mul]
    refine add_le_add h₁ ?_
    calc
      u = (2 / b) * (b * u / 2) := by field_simp
      _ ≤ (2 / b) * Real.exp (b * u / 2) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
  calc
    (1 + u) ^ (3 / 2 : ℝ) ≤ (1 + u) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = (1 + u) ^ (2 : ℕ) := Real.rpow_natCast _ _
    _ ≤ ((1 + 2 / b) * Real.exp (b * u / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlin 2
    _ = (1 + 2 / b) ^ 2 * Real.exp (b * u) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
        show b * u / 2 + b * u / 2 = b * u by ring]

theorem vidav (ν l d : ℝ) (_hl : 0 < l) (hd : 0 ≤ d) (h : l + d < ν) :
    ∃ C > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t s r : ℝ, 0 ≤ r → r ≤ s → s ≤ t →
      Real.exp (-ν*(t-r)) * (1+s-r)^(3/2:ℝ) * Real.exp (d*(s-r)) * Real.exp (-l*r)
      ≤ C * Real.exp (-l*t) * Real.exp (-b*(t-s)) * Real.exp (-b*(s-r)) := by
  let b : ℝ := (ν - l - d) / 2
  have hb : 0 < b := by
    dsimp [b]
    linarith
  obtain ⟨C, hC, hpoly⟩ := polynomial_absorb b hb
  refine ⟨C, hC, b, hb, ?_⟩
  intro t s r _hr hrs hst
  have hp : (1 + s - r) ^ (3 / 2 : ℝ) ≤ C * Real.exp (b * (s - r)) := by
    rw [show 1 + s - r = 1 + (s - r) by ring]
    exact hpoly (s - r) (sub_nonneg.mpr hrs)
  have hgap : 0 ≤ ν - l - b := by
    dsimp [b]
    linarith
  have hprod := mul_nonneg hgap (sub_nonneg.mpr hst)
  have hexp :
      -ν * (t - r) + b * (s - r) + d * (s - r) + -l * r ≤
        -l * t + -b * (t - s) + -b * (s - r) := by
    dsimp [b] at hprod ⊢
    linarith only [hprod]
  calc
    _ ≤ Real.exp (-ν * (t - r)) * (C * Real.exp (b * (s - r))) *
          Real.exp (d * (s - r)) * Real.exp (-l * r) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
          (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = C * Real.exp (-ν * (t - r) + b * (s - r) + d * (s - r) + -l * r) := by
      simp only [Real.exp_add]
      ring
    _ ≤ C * Real.exp (-l * t + -b * (t - s) + -b * (s - r)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC.le
    _ = C * Real.exp (-l * t) * Real.exp (-b * (t - s)) *
          Real.exp (-b * (s - r)) := by
      simp only [Real.exp_add]
      ring

end ExactFluid.VidavWeight
end
