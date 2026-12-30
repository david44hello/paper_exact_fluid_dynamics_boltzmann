-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.FastSource
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem fast_source (a b : ℝ) (hgap : a < b) (C D B t : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (W : ℝ → ℝ) (hw : ∀ s ∈ Icc 0 t, W s ≤ C * Real.exp (a*(t-s))*B)
    (hint : IntervalIntegrable (fun s => Real.exp (-b*(t-s))*W s) volume 0 t) :
    D * W t + D * (∫ s in (0 : ℝ)..t, Real.exp (-b*(t-s))*W s) ≤
      D*C*(1 + 1/(b-a))*B := by
  have hba : 0 < b - a := sub_pos.mpr hgap
  have hne : b - a ≠ 0 := ne_of_gt hba
  have hWt : W t ≤ C * B := by
    simpa using hw t ⟨ht, le_rfl⟩
  have hint' : IntervalIntegrable
      (fun s : ℝ => C * Real.exp (-(b-a)*(t-s)) * B) volume 0 t := by
    have hc : Continuous
        (fun s : ℝ => C * Real.exp (-(b-a)*(t-s)) * B) := by
      fun_prop
    exact hc.intervalIntegrable 0 t
  have hderiv (s : ℝ) :
      HasDerivAt
        (fun x : ℝ => C * (1/(b-a)) * Real.exp (-(b-a)*(t-x)) * B)
        (C * Real.exp (-(b-a)*(t-s)) * B) s := by
    have he := (((hasDerivAt_id' s).const_sub t).const_mul (-(b-a))).exp
    have hd := (he.const_mul (C * (1/(b-a)))).mul_const B
    convert hd using 1; field_simp [hne]
  have hI : (∫ s in (0 : ℝ)..t, Real.exp (-b*(t-s))*W s) ≤
      C * (1/(b-a)) * B := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, C * Real.exp (-(b-a)*(t-s)) * B := by
        apply intervalIntegral.integral_mono_on ht hint hint'
        intro s hs
        calc
          _ ≤ Real.exp (-b*(t-s)) * (C * Real.exp (a*(t-s))*B) :=
            mul_le_mul_of_nonneg_left (hw s hs) (Real.exp_pos _).le
          _ = C * Real.exp (-(b-a)*(t-s)) * B := by
            rw [show -(b-a)*(t-s) = -b*(t-s) + a*(t-s) by ring,
              Real.exp_add]
            ring
      _ = C * (1/(b-a)) * Real.exp (-(b-a)*(t-t)) * B -
          C * (1/(b-a)) * Real.exp (-(b-a)*(t-0)) * B := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hderiv s) hint'
      _ ≤ C * (1/(b-a)) * B := by
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact sub_le_self _ (by positivity)
  calc
    _ ≤ D * (C * B) + D * (C * (1/(b-a)) * B) :=
      add_le_add (mul_le_mul_of_nonneg_left hWt hD)
        (mul_le_mul_of_nonneg_left hI hD)
    _ = D*C*(1 + 1/(b-a))*B := by ring

end ExactFluid.FastSource
end
