-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Exclusion
public import ExactFluid.KernelGeometry
public import ExactFluid.SplitKernel
public import ExactFluid.KernelBound
public import ExactFluid.RadialFreq
public import ExactFluid.GaussianLayer
public import ExactFluid.Layer

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency
open KernelGeometry

def angularFactor (c : ℝ) (v w : Velocity) : ℝ :=
  1 / sep v w * Real.exp (-c * (sep v w ^ 2 + axial v w ^ 2))

def layerFactor (c : ℝ) (D : Velocity → ℂ) (v w : Velocity) : ℝ :=
  Real.exp (-c * (sep v w ^ 2 + axial v w ^ 2)) / ‖D w‖

theorem measurable_kernel (A B : ℝ) (v : Velocity) : Measurable (gradKernel A B v) := by
  unfold gradKernel axial sep
  fun_prop

theorem kernel_bound {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (v w : Velocity) (hn : v ≠ w) :
    ‖gradKernel A B v w‖ ≤ (B + 16*A) / sep v w *
      Real.exp (-(sep v w ^ 2 + axial v w ^ 2)/20) := by
  obtain ⟨hs, ht, hz, -⟩ := geometry v w hn
  unfold gradKernel
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact KernelBound.major _ _ _ _ _ _ hA hB hs (norm_nonneg v) (norm_nonneg w) ht hz

theorem factorize {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (D : Velocity → ℂ) (v : Velocity) :
    ∀ᵐ w, ‖gradKernel A B v w‖ / ‖D w‖ ≤ (B + 16*A) *
      (‖angularFactor (1/40) v w‖ * ‖layerFactor (1/40) D v w‖) := by
  filter_upwards [volume.ae_ne v] with w hw
  exact SplitKernel.split_kernel _ _ _ _ _ (by norm_num : (0:ℝ)<1/40)
    (geometry v w hw.symm).1 (norm_nonneg _) (by positivity) _
    (kernel_bound hA hB v w hw.symm) le_rfl

theorem l2_of_angular {A B P : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (v : Velocity) (h : momentBound 2 (angularFactor (1/20) v) (P / bracket v)) :
    MemLp (gradKernel A B v) 2 ∧
    (∫ w, ‖gradKernel A B v w‖ ^ 2) ≤ (B + 16*A)^2 * P := by
  let f := angularFactor (1/20) v
  have hf : Integrable (fun w => ‖f w‖ ^ 2) := by
    simpa [f] using h.2.1
  have hbound : (∫ w, ‖f w‖ ^ 2) ≤ P / bracket v := by simpa [f] using h.2.2
  have hd : ∀ᵐ w, ‖gradKernel A B v w‖ ^ 2 ≤ (B+16*A)^2 * ‖f w‖ ^ 2 := by
    filter_upwards [volume.ae_ne v] with w hw
    have hval : ‖gradKernel A B v w‖ ≤ (B + 16*A) * ‖f w‖ := by
      apply (kernel_bound hA hB v w hw.symm).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (f w)) (by positivity : 0 ≤ B + 16*A))
      unfold f angularFactor
      rw [show -(sep v w ^ 2 + axial v w ^ 2) / 20 =
        -(1/20:ℝ) * (sep v w ^ 2 + axial v w ^ 2) by ring]
      exact le_of_eq (by ring)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hval _
  have hi : Integrable (fun w => ‖gradKernel A B v w‖ ^ 2) := by
    apply (hf.const_mul _).mono' (((measurable_kernel A B v).norm.pow_const 2).aestronglyMeasurable)
    filter_upwards [hd] with w hw
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hw
  refine ⟨(memLp_two_iff_integrable_sq_norm (measurable_kernel A B v).aestronglyMeasurable).mpr hi, ?_⟩
  refine (integral_mono_ae hi (hf.const_mul _) hd).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact hbound.trans (div_le_self hP (by unfold bracket; exact Real.one_le_sqrt.mpr (by nlinarith)))

/-- Radial two-sided derivative comparison, in the unit normalization. -/
structure Frequency (ν ν' : ℝ → ℝ) (lo hi : ℝ) : Prop where
  pos : 0 < lo
  pos' : 0 < hi
  deriv : ∀ r ≥ 0, HasDerivAt ν (ν' r) r
  low : ∀ r ≥ 0, lo * (r / Real.sqrt (1+r^2)) ≤ ν' r
  high : ∀ r ≥ 0, ν' r ≤ hi * (r / Real.sqrt (1+r^2))

theorem Frequency.measurable {ν ν' : ℝ → ℝ} {lo hi : ℝ} (h : Frequency ν ν' lo hi) :
    Measurable (fun w : Velocity => ν ‖w‖) := by
  apply Continuous.measurable
  rw [continuous_iff_continuousAt]
  intro w
  exact (h.deriv _ (norm_nonneg w)).continuousAt.comp continuousAt_id.norm

theorem Frequency.width {ν ν' : ℝ → ℝ} {lo hi : ℝ} (h : Frequency ν ν' lo hi)
    (v w : Velocity) (hne : v ≠ w) :
    bracket v * |ν ‖w‖ - ν ‖v‖| ≤ hi * (sep v w ^ 2 + axial v w ^ 2) := by
  have h0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ν' r := le_trans
    (mul_nonneg h.pos.le (div_nonneg hr (Real.sqrt_nonneg _))) (h.low _ hr)
  exact (RadialFreq.frequency ν ν' hi h.pos' h.deriv
    (fun r hr => ⟨h0 r hr, h.high r hr⟩) _ _ (norm_nonneg v) (norm_nonneg w)).trans
    (mul_le_mul_of_nonneg_left (geometry v w hne).2.2.2.1 h.pos'.le)

end HighFrequency

end ExactFluid
end
