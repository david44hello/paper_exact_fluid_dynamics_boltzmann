-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ShadowUnique
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {X : Type*} [MetricSpace X]
theorem uniqueness (f g h : ℝ≥0 → X) (b a C : ℝ) (hgap : a < b) (hC : 0 ≤ C)
    (hback : ∀ t : ℝ≥0, dist (g 0) (h 0) ≤ C * Real.exp (a * t) * dist (g t) (h t))
    (hfg : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ≥0, Real.exp (b*t) * dist (f t) (g t) ≤ A)
    (hfh : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ≥0, Real.exp (b*t) * dist (f t) (h t) ≤ A) :
    g 0 = h 0 := by
  obtain ⟨A, hA, hfgA⟩ := hfg
  obtain ⟨B, hB, hfhB⟩ := hfh
  by_contra hne
  let d : ℝ := dist (g 0) (h 0)
  have hd : 0 < d := dist_pos.mpr hne
  have hba : 0 < b - a := sub_pos.mpr hgap
  let t : ℝ≥0 :=
    ⟨C * (A + B) / d / (b - a),
      div_nonneg (div_nonneg (mul_nonneg hC (add_nonneg hA hB)) hd.le) hba.le⟩
  have ht : (b - a) * (t : ℝ) = C * (A + B) / d := by
    change (b - a) * (C * (A + B) / d / (b - a)) = C * (A + B) / d
    rw [mul_comm, div_mul_cancel₀ _ hba.ne']
  have htri : Real.exp (b * (t : ℝ)) * dist (g t) (h t) ≤ A + B := by
    calc
      _ ≤ Real.exp (b * (t : ℝ)) * (dist (g t) (f t) + dist (f t) (h t)) :=
        mul_le_mul_of_nonneg_left (dist_triangle (g t) (f t) (h t))
          (Real.exp_pos _).le
      _ ≤ A + B := by
        rw [mul_add, dist_comm (g t) (f t)]
        exact add_le_add (hfgA t) (hfhB t)
  have hbound : Real.exp ((b - a) * (t : ℝ)) * d ≤ C * (A + B) := by
    calc
      _ ≤ Real.exp ((b - a) * (t : ℝ)) *
          (C * Real.exp (a * (t : ℝ)) * dist (g t) (h t)) :=
        mul_le_mul_of_nonneg_left (hback t) (Real.exp_pos _).le
      _ = C * ((Real.exp ((b - a) * (t : ℝ)) * Real.exp (a * (t : ℝ))) *
          dist (g t) (h t)) := by ring
      _ = C * (Real.exp (b * (t : ℝ)) * dist (g t) (h t)) := by
        rw [← Real.exp_add,
          show (b - a) * (t : ℝ) + a * (t : ℝ) = b * (t : ℝ) by ring]
      _ ≤ C * (A + B) := mul_le_mul_of_nonneg_left htri hC
  apply (not_lt_of_ge hbound)
  apply (div_lt_iff₀ hd).mp
  rw [ht]
  linarith only [Real.add_one_le_exp (C * (A + B) / d)]

end ExactFluid.ShadowUnique
end
