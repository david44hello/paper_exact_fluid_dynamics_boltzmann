-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.L2Rows
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem row_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K : α → α → ℂ) (u : α → ℂ) (A : ℝ)
    (hk : ∀ v, MemLp (K v) 2 μ)
    (hK2 : ∀ v, (∫ w, ‖K v w‖ ^ 2 ∂μ) ≤ A)
    (hu : MemLp u 2 μ) :
    ∃ B : ℝ, ∀ v, ‖∫ w, K v w * u w ∂μ‖ ≤ B := by
  have hs : ∀ f : α → ℂ, MemLp f 2 μ →
      Integrable (fun w => ‖f w‖ ^ 2) μ := by
    intro f hf
    apply MemLp.integrable_norm_pow <;> norm_num
    exact hf
  have hu2 := hs u hu
  refine ⟨A + (∫ w, ‖u w‖ ^ 2 ∂μ), ?_⟩
  intro v
  have hKv := hs (K v) (hk v)
  calc
    ‖∫ w, K v w * u w ∂μ‖
        ≤ ∫ w, ‖K v w‖ ^ 2 + ‖u w‖ ^ 2 ∂μ := by
          refine norm_integral_le_of_norm_le (hKv.add hu2) ?_
          filter_upwards with w
          change ‖K v w * u w‖ ≤ ‖K v w‖ ^ 2 + ‖u w‖ ^ 2
          rw [norm_mul]
          nlinarith [sq_nonneg (‖K v w‖ - ‖u w‖),
            mul_nonneg (norm_nonneg (K v w)) (norm_nonneg (u w))]
    _ = (∫ w, ‖K v w‖ ^ 2 ∂μ) + (∫ w, ‖u w‖ ^ 2 ∂μ) := by
          rw [integral_add hKv hu2]
    _ ≤ A + (∫ w, ‖u w‖ ^ 2 ∂μ) :=
          add_le_add_left (hK2 v) _

end ExactFluid.L2Rows
end
