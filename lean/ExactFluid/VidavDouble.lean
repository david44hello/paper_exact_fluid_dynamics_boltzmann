-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.VidavDouble
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

private theorem exp_integral_le (s b : ℝ) (hb : 0 < b) :
    (∫ r in (0:ℝ)..s, Real.exp (-b * (s - r))) ≤ 1 / b := by
  let F : ℝ → ℝ := fun r => Real.exp (-b * (s - r)) / b
  have hd : ∀ x : ℝ, HasDerivAt F (Real.exp (-b * (s - x))) x := by
    intro x
    dsimp only [F]
    have hd₁ : HasDerivAt (fun r : ℝ => -b * (s - r)) (-b * (0 - 1)) x :=
      ((hasDerivAt_const x s).sub (hasDerivAt_id' x)).const_mul (-b)
    convert hd₁.exp.div_const b using 1; field_simp; ring
  have hc : Continuous (fun r : ℝ => Real.exp (-b * (s - r))) := by
    fun_prop
  calc
    (∫ r in (0:ℝ)..s, Real.exp (-b * (s - r))) = F s - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x) (hc.intervalIntegrable 0 s)
    _ ≤ 1 / b := by
      simp only [F, sub_self, mul_zero, Real.exp_zero]
      exact sub_le_self _ (div_nonneg (Real.exp_pos _).le hb.le)

private theorem single (s b C : ℝ) (hs : 0 ≤ s) (hb : 0 < b) (hc : 0 ≤ C)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 s)
    (h : ∀ r ∈ Icc 0 s, g r ≤ C * Real.exp (-b * (s - r))) :
    (∫ r in (0:ℝ)..s, g r) ≤ C / b := by
  have hcont : Continuous (fun r : ℝ => C * Real.exp (-b * (s - r))) := by
    fun_prop
  calc
    (∫ r in (0:ℝ)..s, g r) ≤
        ∫ r in (0:ℝ)..s, C * Real.exp (-b * (s - r)) :=
      intervalIntegral.integral_mono_on hs hg (hcont.intervalIntegrable 0 s) h
    _ = C * (∫ r in (0:ℝ)..s, Real.exp (-b * (s - r))) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ C * (1 / b) :=
      mul_le_mul_of_nonneg_left (exp_integral_le s b hb) hc
    _ = C / b := by ring

theorem double (t b A : ℝ) (ht : 0 ≤ t) (hb : 0 < b) (ha : 0 ≤ A) (f : ℝ → ℝ → ℝ)
    (h : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 s,
      f s r ≤ A * Real.exp (-b*(t-s)) * Real.exp (-b*(s-r)))
    (hi : ∀ s ∈ Icc 0 t, IntervalIntegrable (f s) volume 0 s)
    (hii : IntervalIntegrable (fun s => ∫ r in (0:ℝ)..s, f s r) volume 0 t) :
    (∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, f s r) ≤ A / b^2 := by
  calc
    (∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, f s r) ≤ (A / b) / b := by
      apply single t b (A / b) ht hb (div_nonneg ha hb.le) _ hii
      intro s hs
      calc
        (∫ r in (0:ℝ)..s, f s r) ≤ A * Real.exp (-b * (t - s)) / b :=
          single s b (A * Real.exp (-b * (t - s))) hs.1 hb
            (mul_nonneg ha (Real.exp_pos _).le) (f s) (hi s hs) (h s hs)
        _ = A / b * Real.exp (-b * (t - s)) := by ring
    _ = A / b^2 := by
      simp only [div_eq_mul_inv]
      ring

end ExactFluid.VidavDouble
end
