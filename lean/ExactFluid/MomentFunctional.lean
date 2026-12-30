-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.MomentFunctional
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem functional {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ)
    (hf : Integrable f μ) :
    ∃ L : Lp ℝ ∞ μ →L[ℝ] ℂ, ∀ g : Lp ℝ ∞ μ,
      L g = ∫ x, f x * (g x : ℂ) ∂μ := by
  have hbound (g : Lp ℝ ∞ μ) : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖g‖ := by
    have he : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by
      rw [eLpNorm_exponent_top]
      · unfold eLpNormEssSup
        apply ae_le_essSup
        exact ⟨⊤, Eventually.of_forall fun _ => le_top⟩
      · exact Lp.aestronglyMeasurable g
    have hfin : eLpNorm g ∞ μ ≠ ∞ := by
      exact Lp.eLpNorm_ne_top g
    filter_upwards [he] with x hx
    rw [Lp.norm_def]
    simpa using ENNReal.toReal_mono hfin hx
  have hmajor (g : Lp ℝ ∞ μ) :
      ∀ᵐ x ∂μ, ‖f x * (g x : ℂ)‖ ≤ ‖f x‖ * ‖g‖ := by
    filter_upwards [hbound g] with x hx
    simpa [norm_mul] using
      mul_le_mul_of_nonneg_left hx (norm_nonneg (f x))
  have hint (g : Lp ℝ ∞ μ) :
      Integrable (fun x => f x * (g x : ℂ)) μ := by
    have hg : AEStronglyMeasurable (fun x => (g x : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)
    exact (hf.norm.mul_const ‖g‖).mono'
      (hf.aestronglyMeasurable.mul hg) (hmajor g)
  let L : Lp ℝ ∞ μ →ₗ[ℝ] ℂ :=
    { toFun := fun g => ∫ x, f x * (g x : ℂ) ∂μ
      map_add' := by
        intro g h
        change (∫ x, f x * ((g + h) x : ℂ) ∂μ) =
          (∫ x, f x * (g x : ℂ) ∂μ) + (∫ x, f x * (h x : ℂ) ∂μ)
        rw [← integral_add (hint g) (hint h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with x hx
        simp only [hx, Pi.add_apply, Complex.ofReal_add, mul_add]
      map_smul' := by
        intro c g
        change (∫ x, f x * ((c • g) x : ℂ) ∂μ) =
          c • (∫ x, f x * (g x : ℂ) ∂μ)
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.real_smul]
        ring }
  have hL : ∀ g : Lp ℝ ∞ μ, ‖L g‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖g‖ := by
    intro g
    change ‖∫ x, f x * (g x : ℂ) ∂μ‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖g‖
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hf.norm.mul_const ‖g‖) (hmajor g)
  exact ⟨L.mkContinuous (∫ x, ‖f x‖ ∂μ) hL, fun g => rfl⟩

end ExactFluid.MomentFunctional
end
