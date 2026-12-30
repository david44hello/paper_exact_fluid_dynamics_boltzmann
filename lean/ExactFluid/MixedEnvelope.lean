-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.MixedEnvelope
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem bootstrap {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (D u : α → ℂ) (K : α → α → ℂ) (G P : α → ℝ) (tail : Set α)
    (A B θ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ θ) (ht' : θ < 1)
    (g : ∀ v, 0 ≤ G v) (p : ∀ v, 0 ≤ P v)
    (h0 : ∀ᵐ v ∂μ, ‖u v‖ ≤ B * P v)
    (hcore : ∀ᵐ v ∂μ, v ∉ tail → ‖u v‖ ≤ A * G v)
    (hD : ∀ᵐ v ∂μ, v ∈ tail → 0 < ‖D v‖)
    (hK : ∀ᵐ v ∂μ, v ∈ tail →
      Integrable (fun w => ‖K v w‖ * G w) μ ∧
      Integrable (fun w => ‖K v w‖ * P w) μ ∧
      (∫ w, ‖K v w‖ * G w ∂μ) ≤ ‖D v‖ * G v ∧
      (∫ w, ‖K v w‖ * P w ∂μ) ≤ θ * ‖D v‖ * P v)
    (heq : ∀ᵐ v ∂μ, D v * u v = ∫ w, K v w * u w ∂μ) :
    ∀ᵐ v ∂μ, ‖u v‖ ≤ A * G v := by
  have hiter : ∀ n : ℕ, ∀ᵐ v ∂μ,
      ‖u v‖ ≤ A * G v + θ ^ n * B * P v := by
    intro n
    induction n with
    | zero =>
      filter_upwards [h0] with v hv
      rw [pow_zero, one_mul]
      exact hv.trans (le_add_of_nonneg_left (mul_nonneg hA (g v)))
    | succ n ih =>
      filter_upwards [hcore, hD, hK, heq] with v hc hd hk hv
      by_cases hvt : v ∈ tail
      · obtain ⟨hG, hP, hGle, hPle⟩ := hk hvt
        have hcoef : 0 ≤ θ ^ n * B := mul_nonneg (pow_nonneg ht n) hB
        have hiG : Integrable (fun w => A * (‖K v w‖ * G w)) μ :=
          hG.const_mul A
        have hiP : Integrable (fun w => θ ^ n * B * (‖K v w‖ * P w)) μ :=
          hP.const_mul (θ ^ n * B)
        refine le_of_mul_le_mul_left ?_ (hd hvt)
        calc
          ‖D v‖ * ‖u v‖ = ‖∫ w, K v w * u w ∂μ‖ := by
            rw [← norm_mul, hv]
          _ ≤ ∫ w, (A * (‖K v w‖ * G w) +
                θ ^ n * B * (‖K v w‖ * P w)) ∂μ := by
            refine norm_integral_le_of_norm_le (hiG.add hiP) ?_
            filter_upwards [ih] with w hw
            calc
              ‖K v w * u w‖ = ‖K v w‖ * ‖u w‖ := norm_mul _ _
              _ ≤ ‖K v w‖ * (A * G w + θ ^ n * B * P w) :=
                mul_le_mul_of_nonneg_left hw (norm_nonneg _)
              _ = A * (‖K v w‖ * G w) +
                  θ ^ n * B * (‖K v w‖ * P w) := by ring
          _ = A * (∫ w, ‖K v w‖ * G w ∂μ) +
                θ ^ n * B * (∫ w, ‖K v w‖ * P w ∂μ) := by
            rw [integral_add hiG hiP, integral_const_mul, integral_const_mul]
          _ ≤ A * (‖D v‖ * G v) +
                θ ^ n * B * (θ * ‖D v‖ * P v) :=
            add_le_add (mul_le_mul_of_nonneg_left hGle hA)
              (mul_le_mul_of_nonneg_left hPle hcoef)
          _ = ‖D v‖ * (A * G v + θ ^ (n + 1) * B * P v) := by
            rw [pow_succ]
            ring
      · exact (hc hvt).trans (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (pow_nonneg ht (n + 1)) hB) (p v)))
  filter_upwards [ae_all_iff.mpr hiter] with v hv
  have hz : Tendsto (fun n : ℕ => θ ^ n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  have hconst : Tendsto (fun _ : ℕ => A * G v) atTop (𝓝 (A * G v)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun n : ℕ => A * G v + θ ^ n * B * P v)
      atTop (𝓝 (A * G v)) := by
    simpa only [zero_mul, add_zero] using
      hconst.add ((hz.mul_const B).mul_const (P v))
  exact ge_of_tendsto hlim (Eventually.of_forall hv)

end ExactFluid.MixedEnvelope
end
