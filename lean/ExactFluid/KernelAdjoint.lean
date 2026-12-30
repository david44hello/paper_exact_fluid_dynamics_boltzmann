-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.KernelAdjoint
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure V)

private lemma measurable_representative (f : H) :
    ∃ F : V → ℂ, Measurable F ∧ (∀ᵐ v : V, f v = F v) ∧
      Integrable (fun v => ‖F v‖ ^ 2) := by
  have hf := Lp.memLp f
  have hm := hf.aestronglyMeasurable
  refine ⟨hm.mk f, hm.stronglyMeasurable_mk.measurable, hm.ae_eq_mk, ?_⟩
  have hi : Integrable (fun v : V => ‖f v‖ ^ 2) := by
    simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hi.congr ?_
  filter_upwards [hm.ae_eq_mk] with v hv
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hv

private lemma row_integrable (k : V → V → ℂ)
    (hk : Measurable (Function.uncurry k))
    (C : ℝ) (hr : ∀ v, Integrable (fun w => ‖k v w‖) ∧ (∫ w, ‖k v w‖) ≤ C)
    (G : V → ℂ) (hG : Measurable G)
    (hG2 : Integrable (fun v => ‖G v‖ ^ 2)) :
    Integrable (fun p : V × V => ‖k p.1 p.2‖ * ‖G p.1‖ ^ 2)
      ((volume : Measure V).prod volume) := by
  have hm : Measurable (fun p : V × V => ‖k p.1 p.2‖ * ‖G p.1‖ ^ 2) := by
    have h : Measurable (fun p : V × V => ‖G p.1‖) :=
      (hG.comp measurable_fst).norm
    simp only [pow_two]
    exact hk.norm.mul (h.mul h)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact ae_of_all _ fun v => (hr v).1.mul_const (‖G v‖ ^ 2)
  · refine (hG2.const_mul C).mono' ?_ ?_
    · exact hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun v => ?_
      simp only [norm_mul, norm_norm, norm_pow, integral_mul_const]
      rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg (k v w))]
      exact mul_le_mul_of_nonneg_right (hr v).2 (sq_nonneg _)

private lemma product_integrable (k : V → V → ℂ)
    (hk : Measurable (Function.uncurry k)) (hs : ∀ v w, star (k v w) = k w v)
    (C : ℝ) (hr : ∀ v, Integrable (fun w => ‖k v w‖) ∧ (∫ w, ‖k v w‖) ≤ C)
    (F G : V → ℂ) (hF : Measurable F) (hG : Measurable G)
    (hF2 : Integrable (fun w => ‖F w‖ ^ 2))
    (hG2 : Integrable (fun v => ‖G v‖ ^ 2)) :
    Integrable (fun p : V × V => k p.2 p.1 * G p.1 * star (F p.2))
      ((volume : Measure V).prod volume) := by
  have hrow := row_integrable k hk C hr G hG hG2
  have hcol : Integrable (fun p : V × V => ‖k p.2 p.1‖ * ‖F p.2‖ ^ 2)
      ((volume : Measure V).prod volume) := by
    have h := row_integrable k hk C hr F hF hF2
    exact h.swap
  refine ((hrow.add hcol).const_mul ((1 : ℝ) / 2)).mono' ?_ ?_
  · have hks : Measurable (fun p : V × V => k p.2 p.1) :=
      hk.comp measurable_swap
    have hFs : Measurable (fun p : V × V => star (F p.2)) :=
      continuous_star.measurable.comp (hF.comp measurable_snd)
    exact ((hks.mul (hG.comp measurable_fst)).mul hFs).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    change ‖k p.2 p.1 * G p.1 * star (F p.2)‖ ≤
      (1 : ℝ) / 2 * (‖k p.1 p.2‖ * ‖G p.1‖ ^ 2 +
        ‖k p.2 p.1‖ * ‖F p.2‖ ^ 2)
    have he : ‖k p.1 p.2‖ = ‖k p.2 p.1‖ := by
      rw [← hs p.2 p.1, norm_star]
    rw [norm_mul, norm_mul, norm_star, he]
    nlinarith only [mul_nonneg (norm_nonneg (k p.2 p.1))
      (sq_nonneg (‖G p.1‖ - ‖F p.2‖))]

private lemma complex_inner_eq (x y : ℂ) :
    inner ℂ x y = y * star x := by
  rfl

private lemma integral_complex_star (u : V → ℂ) :
    (∫ w, star (u w)) = star (∫ w, u w) := by
  change (∫ w, (starRingEnd ℂ) (u w)) = (starRingEnd ℂ) (∫ w, u w)
  exact integral_conj (f := u)

theorem symmetric (k : V → V → ℂ)
    (hk : Measurable (Function.uncurry k)) (hs : ∀ v w, star (k v w) = k w v)
    (C : ℝ) (hr : ∀ v, Integrable (fun w => ‖k v w‖) ∧ (∫ w, ‖k v w‖) ≤ C)
    (K : H →L[ℂ] H) (hK : ∀ f : H, ∀ᵐ v : V, K f v = ∫ w, k v w * f w) :
    ∀ f g : H, inner ℂ (K f) g = inner ℂ f (K g) := by
  intro f g
  obtain ⟨F, hF, hfF, hF2⟩ := measurable_representative f
  obtain ⟨G, hG, hgG, hG2⟩ := measurable_representative g
  have hrep : ∀ (u : H) (U : V → ℂ), (∀ᵐ v : V, u v = U v) →
      ∀ᵐ v : V, K u v = ∫ w, k v w * U w := by
    intro u U hu
    filter_upwards [hK u] with v hv
    rw [hv]
    apply integral_congr_ae
    filter_upwards [hu] with w hw
    rw [hw]
  have hint := product_integrable k hk hs C hr F G hF hG hF2 hG2
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ v : V, ∫ w : V, k w v * G v * star (F w) := by
      apply integral_congr_ae
      filter_upwards [hrep f F hfF, hgG] with v hv hgv
      rw [complex_inner_eq, hv, hgv, ← integral_complex_star, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change G v * star (k v w * F w) = k w v * G v * star (F w)
      rw [star_mul, hs v w]
      ring
    _ = ∫ w : V, ∫ v : V, k w v * G v * star (F w) := by
      exact integral_integral_swap
        (f := fun v w : V => k w v * G v * star (F w)) hint
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hrep g G hgG, hfF] with w hw hfw
      rw [complex_inner_eq, hw, hfw, integral_mul_const]

end ExactFluid.KernelAdjoint
end
