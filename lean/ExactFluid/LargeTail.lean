-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.LargeTail
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem bound (η C N y : ℝ) (hη : 0 < η) (hs : η < 1/4) (z : ℂ)
    (hN : 0 < N) (hz : ‖z‖ ≤ η*N) (hC : C ≤ (1-η)*N) :
    let d := ‖z + (N : ℂ) + ↑y * Complex.I‖
    0 < d ∧ C ≤ d ∧ (1-2*η)*N ≤ (1-2*η)/(1-η) * d := by
  intro d
  have hzre : -‖z‖ ≤ z.re := by
    have h := Complex.re_le_norm (-z)
    rw [Complex.neg_re, norm_neg] at h
    linarith
  have hre : z.re + N ≤ d := by
    simpa [d, Complex.add_re, Complex.mul_re] using
      (Complex.re_le_norm (z + (N : ℂ) + ↑y * Complex.I))
  have hlower : (1 - η) * N ≤ d := by
    rw [sub_mul, one_mul]
    linarith only [hzre, hz, hre]
  have hden : 0 < 1 - η := by linarith
  have hnum : 0 < 1 - 2 * η := by linarith
  refine ⟨lt_of_lt_of_le (mul_pos hden hN) hlower, hC.trans hlower, ?_⟩
  calc
    (1 - 2 * η) * N =
        (1 - 2 * η) / (1 - η) * ((1 - η) * N) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
    _ ≤ (1 - 2 * η) / (1 - η) * d :=
      mul_le_mul_of_nonneg_left hlower (div_pos hnum hden).le

end ExactFluid.LargeTail
end
