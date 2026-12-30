-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.GraphRate
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-- The smaller of the two backwards bounds gives little-o tangency.
Here F is bounded by every common upper bound on the weighted quadratic envelope. -/
theorem tangent (F : ℝ → ℝ) (a b δ : ℝ) (ha : 0 < a) (hab : a < b) (hd : 0 < δ)
    (h : ∀ x > 0, ∀ B : ℝ, (∀ t ≥ 0, Real.exp (-b*t) *
        (min (x * Real.exp (a*t)) δ)^2 ≤ B) → |F x| ≤ B) :
    Tendsto (fun x => F x / x) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let T : ℝ := Real.log (ε / 4 / δ) / (a - b)
  have harg : 0 < ε / 4 / δ := by positivity
  have hC : 0 < Real.exp (a * T) ^ 2 := by positivity
  have hsmall : Iio (ε / 2 / Real.exp (a * T) ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, hsmall] with x hx hx'
  change 0 < x at hx
  change x < ε / 2 / Real.exp (a * T) ^ 2 at hx'
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx]
  apply (div_lt_iff₀ hx).mpr
  refine lt_of_le_of_lt (h x hx (ε / 2 * x) ?_)
    (mul_lt_mul_of_pos_right (half_lt_self hε) hx)
  intro t ht
  let m : ℝ := min (x * Real.exp (a * t)) δ
  have hm : 0 ≤ m :=
    le_min (mul_nonneg hx.le (Real.exp_pos _).le) hd.le
  have hm₁ : m ≤ x * Real.exp (a * t) := min_le_left _ _
  have hm₂ : m ≤ δ := min_le_right _ _
  change Real.exp (-b * t) * m ^ 2 ≤ ε / 2 * x
  rcases le_total t T with htT | hTt
  · have hbound : m ≤ x * Real.exp (a * T) :=
      hm₁.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT ha.le)) hx.le)
    have hdecay : Real.exp (-b * t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ha.trans hab).le) ht)
    calc
      Real.exp (-b * t) * m ^ 2 ≤ 1 * m ^ 2 :=
        mul_le_mul_of_nonneg_right hdecay (sq_nonneg m)
      _ = m ^ 2 := one_mul _
      _ ≤ (x * Real.exp (a * T)) ^ 2 :=
        pow_le_pow_left₀ hm hbound 2
      _ = (x * Real.exp (a * T) ^ 2) * x := by ring
      _ ≤ ε / 2 * x :=
        mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp hx').le hx.le
  · have htail : Real.exp (-b * t + a * t) * δ < ε / 2 := by
      calc
        Real.exp (-b * t + a * t) * δ ≤
            Real.exp (Real.log (ε / 4 / δ)) * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hd.le
          apply Real.exp_le_exp.mpr
          calc
            -b * t + a * t = t * (a - b) := by ring
            _ ≤ T * (a - b) :=
              mul_le_mul_of_nonpos_right hTt (sub_nonpos.mpr hab.le)
            _ = Real.log (ε / 4 / δ) :=
              div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne)
        _ = ε / 4 := by
          rw [Real.exp_log harg, div_mul_cancel₀ _ hd.ne']
        _ < ε / 2 := by linarith
    calc
      Real.exp (-b * t) * m ^ 2 ≤
          Real.exp (-b * t) * ((x * Real.exp (a * t)) * δ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hm₁ hm₂ hm (mul_nonneg hx.le (Real.exp_pos _).le))
          (Real.exp_pos _).le
      _ = (Real.exp (-b * t + a * t) * δ) * x := by
        rw [Real.exp_add]
        ring
      _ ≤ ε / 2 * x :=
        mul_le_mul_of_nonneg_right htail.le hx.le

end ExactFluid.GraphRate
end
