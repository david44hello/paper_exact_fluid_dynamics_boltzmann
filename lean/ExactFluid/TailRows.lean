-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.TailLift
public import ExactFluid.MemoryPDE

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency
open KernelGeometry ExactFluid.Frequency

/-- The positive sum of the gain and loss kernels in (kform). -/
def plusKernel (A B : ℝ) (v w : Velocity) : ℝ :=
  B * (1/sep v w * Real.exp (-(sep v w ^ 2)/8 - axial v w ^ 2/2)) +
  A * (sep v w * Real.exp (-(‖v‖^2+‖w‖^2)/4))

theorem abs_kernel {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (v w : Velocity) :
    ‖gradKernel A B v w‖ ≤ plusKernel A B v w := by
  unfold gradKernel plusKernel
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hs : 0 ≤ sep v w := norm_nonneg _
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (by positivity : 0 ≤ B * _),abs_of_nonneg (by positivity : 0 ≤ A * _)])

/-- Grad's gain and loss formulas added on nonnegative data, before any
choice of weight, truncation radius or spectral parameter. -/
def positiveGrad (A B : ℝ) : Prop :=
  ∀ q > (6:ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) → MemoryPDE.Weighted q 1 f →
    ∀ᵐ v : Velocity,
      Integrable (fun w => plusKernel A B v w * (f w / Real.sqrt (M w))) ∧
      (∫ w, plusKernel A B v w * (f w / Real.sqrt (M w))) =
        (2 * gain M f v + M v * collisionRate f v) / Real.sqrt (M v)

theorem construct_rows {A B q : ℝ} (hA : 0 < A) (hB : 0 < B) (hq : 6 < q)
    (ga : positiveGrad A B) (gr : gradRows (gradKernel A B))
    (gainLarge : MemoryPDE.GainLarge q unitMaxwell) :
    Nonempty (TailRows (gradKernel A B) q) := by
  obtain ⟨C,hC⟩ := gr
  have hp := gainLarge.pos
  have hs := gainLarge.le_half
  refine ⟨⟨gainLarge.η / 4, by positivity, by linarith, gainLarge.V + 1, C, ?_, ?_⟩⟩
  · let f := fun w => 1 / (bracket w)^q
    have hf (w) : 0 < f w := by have := bracket_pos w; unfold f; positivity
    have hw : MemoryPDE.Weighted q 1 f := by
      refine ⟨by unfold f bracket; fun_prop,ae_of_all _ fun w => ?_⟩
      rw [abs_of_pos (hf w)]
      unfold f MemoryPDE.poly
      rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (bracket_pos w) q).ne']
    have hest := gainLarge.high zero_le_one hw (fun w => (hf w).le)
    rw [← M_eq] at hest
    have hrow := ga q hq f (fun w => (hf w).le) hw
    have hweight : (fun w => f w / Real.sqrt (M w)) = polynomialWeight q := by
      funext w; unfold f polynomialWeight; simp only [div_eq_mul_inv,mul_inv]; ring
    have hrow' : ∀ᵐ v : Velocity,
        Integrable (fun w => plusKernel A B v w * polynomialWeight q w) ∧
        (∫ w, plusKernel A B v w * polynomialWeight q w) =
          (2 * gain M f v + M v * collisionRate f v) / Real.sqrt (M v) := by
      simpa only [← hweight] using hrow
    filter_upwards [hest,hrow'] with v h h'
    intro hv
    have hlarge := h (by linarith)
    have hd (w : Velocity) : ‖gradKernel A B v w‖ * polynomialWeight q w ≤
        plusKernel A B v w * polynomialWeight q w :=
      mul_le_mul_of_nonneg_right (abs_kernel hA hB v w) (polynomialWeight_pos q w).le
    have hi : Integrable (fun w => ‖gradKernel A B v w‖ * polynomialWeight q w) := by
      have hm : Measurable (polynomialWeight q) := by unfold polynomialWeight bracket M gaussian; fun_prop
      apply h'.1.mono' (((measurable_kernel A B v).norm.mul hm).aestronglyMeasurable)
      filter_upwards with w
      simp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (polynomialWeight_pos q w).le)]
      exact hd w
    refine ⟨hi,(integral_mono hi h'.1 hd).trans ?_⟩
    rw [h'.2,polynomialWeight,← UnitGas.rate,M_eq]
    rw [M_eq] at hlarge
    unfold MemoryPDE.poly MemoryPDE.nu at hlarge
    have hν : 0 ≤ collisionRate unitMaxwell.value v :=
      integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (unitMaxwell.value_pos w).le)
    have hwv := Real.rpow_pos_of_pos (bracket_pos v) q
    have hmv := Real.sqrt_pos.mpr (unitMaxwell.value_pos v)
    field_simp
    nlinarith [mul_nonneg hp.le hν]
  · filter_upwards [hC] with v hv
    have eq (w : Velocity) : ‖gradKernel A B v w‖ * gaussianWeight w =
        gaussianWeight v * (bracket v^2 / bracket w^2 * ‖gradKernel A B v w‖) := by
      unfold gaussianWeight bracket
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      have hv' : 0 < 1 + ‖v‖^2 := by positivity
      have hw' : 0 < 1 + ‖w‖^2 := by positivity
      field_simp
    simp_rw [eq]
    refine ⟨hv.1.const_mul _,?_⟩
    rw [integral_const_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left hv.2 (gaussianWeight_pos _).le

end HighFrequency

end ExactFluid
end
