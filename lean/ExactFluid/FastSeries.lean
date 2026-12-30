-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.FastSeries
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
theorem sum_tail (η B : ℝ) (hη : 0 < η) (hsmall : η < 1/4) (_hB : 0 ≤ B)
    (W : ℕ → E) (h0 : ‖W 0‖ ≤ B / (1-η))
    (hstep : ∀ j, ‖W (j+1)‖ ≤ (1-2*η)/(1-η) * ‖W j‖) :
    Summable W ∧ ‖∑' j, W j‖ ≤ B / η := by
  let r : ℝ := (1 - 2 * η) / (1 - η)
  have hden : 0 < 1 - η := by linarith
  have hr0 : 0 ≤ r := by
    exact div_nonneg (by linarith) hden.le
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_iff₀ hden).2
    linarith
  have hbound : ∀ j : ℕ, ‖W j‖ ≤ r ^ j * (B / (1 - η)) := by
    intro j
    induction j with
    | zero =>
      simpa only [pow_zero, one_mul] using h0
    | succ j ih =>
      calc
        ‖W (j + 1)‖ ≤ r * ‖W j‖ := hstep j
        _ ≤ r * (r ^ j * (B / (1 - η))) :=
          mul_le_mul_of_nonneg_left ih hr0
        _ = r ^ (j + 1) * (B / (1 - η)) := by
          rw [pow_succ]
          ring
  have hgeom : HasSum (fun j : ℕ => r ^ j) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hmajor : HasSum (fun j : ℕ => r ^ j * (B / (1 - η)))
      ((1 - r)⁻¹ * (B / (1 - η))) :=
    hgeom.mul_right (B / (1 - η))
  have hs : Summable (fun j : ℕ => ‖W j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg (W j)) hbound hmajor.summable
  refine ⟨hs.of_norm, ?_⟩
  have hdiff : 1 - r = η / (1 - η) := by
    dsimp [r]
    field_simp; ring
  calc
    ‖∑' j, W j‖ ≤ ∑' j, ‖W j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, r ^ j * (B / (1 - η)) :=
      hs.tsum_le_tsum hbound hmajor.summable
    _ = (1 - r)⁻¹ * (B / (1 - η)) := hmajor.tsum_eq
    _ = B / η := by
      rw [hdiff, inv_div]
      field_simp

end ExactFluid.FastSeries
end
