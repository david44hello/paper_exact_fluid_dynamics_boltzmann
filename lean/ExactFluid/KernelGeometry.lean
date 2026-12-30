-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.KernelGeometry
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem geometry (v w : V) (h : v ≠ w) :
    0 < sep v w ∧ sep v w ≤ ‖v‖+‖w‖ ∧ |axial v w| ≤ (‖v‖+‖w‖)/2 ∧
      |‖w‖^2-‖v‖^2| ≤ sep v w ^ 2 + axial v w ^ 2 ∧
      Real.sqrt (1+‖w‖^2) ≤ Real.sqrt (1+‖v‖^2) + sep v w := by
  have hs : 0 < sep v w := by
    unfold sep
    exact norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hden : 0 < 2 * sep v w := by positivity
  have hdiff : |‖w‖ - ‖v‖| ≤ sep v w := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le v w
  have hsum : 0 ≤ ‖w‖ + ‖v‖ := by positivity
  have hnum : |‖w‖ ^ 2 - ‖v‖ ^ 2| ≤ (‖w‖ + ‖v‖) * sep v w := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg hsum]
    linarith only [mul_le_mul_of_nonneg_left hdiff hsum]
  refine ⟨hs, norm_sub_le v w, ?_, ?_, ?_⟩
  · unfold axial
    rw [abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).mpr
    linarith only [hnum]
  · have heq : axial v w * (2 * sep v w) = ‖w‖ ^ 2 - ‖v‖ ^ 2 := by
      unfold axial
      exact div_mul_cancel₀ _ hden.ne'
    apply abs_le.mpr
    constructor
    · linarith only [heq, sq_nonneg (sep v w + axial v w)]
    · linarith only [heq, sq_nonneg (sep v w - axial v w)]
  · have hw : ‖w‖ ≤ ‖v‖ + sep v w := by
      linarith only [hdiff, le_abs_self (‖w‖ - ‖v‖)]
    have hw2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
    have hv0 : 0 ≤ 1 + ‖v‖ ^ 2 := by positivity
    have hv2 := Real.sq_sqrt hv0
    have hv : ‖v‖ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := by
      calc
        ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    calc
      Real.sqrt (1 + ‖w‖ ^ 2) ≤
          Real.sqrt ((Real.sqrt (1 + ‖v‖ ^ 2) + sep v w) ^ 2) := by
        apply Real.sqrt_le_sqrt
        linarith only [hw2, hv2, mul_le_mul_of_nonneg_right hv hs.le]
      _ = Real.sqrt (1 + ‖v‖ ^ 2) + sep v w := Real.sqrt_sq (by positivity)

end ExactFluid.KernelGeometry
end
