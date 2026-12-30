-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PrimitiveFourier
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev R5 := Fin 5 → ℝ
abbrev C5 := Fin 5 → ℂ

def coeff {X : Type*} [MeasurableSpace X] (μ : Measure X) (χ : X → ℂ)
    (f : X → R5) : C5 :=
  fun j => ∫ x, χ x * ↑(f x j) ∂μ

private lemma integrable_coeff_integrand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {χ : X → ℂ} {f : X → R5}
    (hχ : Measurable χ) (hχ' : ∀ x, ‖χ x‖ = 1)
    (hf : Integrable f μ) (i : Fin 5) :
    Integrable (fun x => χ x * ↑(f x i)) μ := by
  have hi : Integrable (fun x => f x i) μ :=
    (ContinuousLinearMap.proj i : R5 →L[ℝ] ℝ).integrable_comp hf
  refine hi.norm.mono' ?_ ?_
  · exact hχ.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hi.aestronglyMeasurable)
  · filter_upwards with x
    simp [hχ']

private lemma coeff_re {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {χ : X → ℂ} {f : X → R5}
    (hχ : Measurable χ) (hχ' : ∀ x, ‖χ x‖ = 1)
    (hf : Integrable f μ) (i : Fin 5) :
    (coeff μ χ f i).re = ∫ x, (χ x).re * f x i ∂μ := by
  have hi := integrable_coeff_integrand hχ hχ' hf i
  calc
    (coeff μ χ f i).re = ∫ x, (χ x * ↑(f x i)).re ∂μ :=
      (integral_re hi).symm
    _ = ∫ x, (χ x).re * f x i ∂μ := by
      simp [Complex.mul_re]

private lemma coeff_im {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {χ : X → ℂ} {f : X → R5}
    (hχ : Measurable χ) (hχ' : ∀ x, ‖χ x‖ = 1)
    (hf : Integrable f μ) (i : Fin 5) :
    (coeff μ χ f i).im = ∫ x, (χ x).im * f x i ∂μ := by
  have hi := integrable_coeff_integrand hχ hχ' hf i
  calc
    (coeff μ χ f i).im = ∫ x, (χ x * ↑(f x i)).im ∂μ :=
      (integral_im hi).symm
    _ = ∫ x, (χ x).im * f x i ∂μ := by
      simp [Complex.mul_im]

private lemma weighted_integral_linear {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → R5} (hf : Integrable f μ)
    (g : X → ℝ) (hg : Measurable g) (hg' : ∀ x, ‖g x‖ ≤ 1)
    (L : R5 →L[ℝ] R5) (j : Fin 5) :
    (∫ x, g x * L (f x) j ∂μ) =
      L (fun i => ∫ x, g x * f x i ∂μ) j := by
  have hgf : Integrable (fun x => g x • f x) μ := by
    refine hf.norm.mono' ?_ ?_
    · exact hg.aestronglyMeasurable.smul hf.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg' x)
  have hvec : (∫ x, g x • f x ∂μ) =
      (fun i => ∫ x, g x * f x i ∂μ) := by
    funext i
    change (∫ x, g x • f x ∂μ) i = ∫ x, (g x • f x) i ∂μ
    exact ((ContinuousLinearMap.proj i : R5 →L[ℝ] ℝ).integral_comp_comm hgf).symm
  calc
    (∫ x, g x * L (f x) j ∂μ) =
        ∫ x, L (g x • f x) j ∂μ := by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    _ = L (∫ x, g x • f x ∂μ) j :=
      ((ContinuousLinearMap.proj j : R5 →L[ℝ] ℝ).comp L).integral_comp_comm hgf
    _ = L (fun i => ∫ x, g x * f x i ∂μ) j := by
      rw [hvec]

theorem coeff_linear {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (χ : X → ℂ) (f : X → R5) (hχ : Measurable χ) (hχ' : ∀ x, ‖χ x‖ = 1)
    (hf : Integrable f μ) (L : R5 →L[ℝ] R5) :
    coeff μ χ (fun x => L (f x)) =
      fun j => ↑(L (fun i => (coeff μ χ f i).re) j) +
                ↑(L (fun i => (coeff μ χ f i).im) j) * Complex.I := by
  have hLf : Integrable (fun x => L (f x)) μ := L.integrable_comp hf
  have hre : ∀ x, ‖(χ x).re‖ ≤ 1 := by
    intro x
    simpa only [Real.norm_eq_abs, hχ' x] using Complex.abs_re_le_norm (χ x)
  have him : ∀ x, ‖(χ x).im‖ ≤ 1 := by
    intro x
    simpa only [Real.norm_eq_abs, hχ' x] using Complex.abs_im_le_norm (χ x)
  funext j
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    simp only [coeff_re hχ hχ' hLf, coeff_re hχ hχ' hf]
    exact weighted_integral_linear hf (fun x => (χ x).re)
      (Complex.continuous_re.measurable.comp hχ) hre L j
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add]
    simp only [coeff_im hχ hχ' hLf, coeff_im hχ hχ' hf]
    exact weighted_integral_linear hf (fun x => (χ x).im)
      (Complex.continuous_im.measurable.comp hχ) him L j

end ExactFluid.PrimitiveFourier
end
