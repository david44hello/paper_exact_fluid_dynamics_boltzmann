-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FieldRecovery
public import ExactFluid.PrimitiveFourier

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Primitive

def mixed (L : Vector →L[ℝ] Vector) (p : Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  ↑(L (fun i => (p i).re) j) + ↑(L (fun i => (p i).im) j) * Complex.I

theorem mixed_sub (L : Vector →L[ℝ] Vector) (p q : Fin 5 → ℂ) :
    mixed L p - mixed L q = mixed L (p-q) := by
  funext j
  have hr : (fun i => ((p-q) i).re) = (fun i => (p i).re) - (fun i => (q i).re) := rfl
  have hi : (fun i => ((p-q) i).im) = (fun i => (p i).im) - (fun i => (q i).im) := rfl
  simp only [Pi.sub_apply, mixed, Complex.sub_re, Complex.sub_im]
  rw [show (fun i => (p i).re - (q i).re) = _ from hr,
    show (fun i => (p i).im - (q i).im) = _ from hi,map_sub,map_sub]
  simp only [Pi.sub_apply,Complex.ofReal_sub]
  ring

theorem mixed_bound (L : Vector →L[ℝ] Vector) (p : Fin 5 → ℂ) :
    ‖mixed L p‖ ≤ 2 * ‖L‖ * ‖p‖ := by
  have hr : ‖fun i => (p i).re‖ ≤ ‖p‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm p i)
  have hi : ‖fun i => (p i).im‖ ≤ ‖p‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm p i)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,two_mul,add_mul]
  exact add_le_add
    ((norm_le_pi_norm _ j).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg L))))
    ((norm_le_pi_norm _ j).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg L))))

theorem transform (K : Finset Wave) {p : Box → Vector} (hp : Integrable p)
    (L : Vector →L[ℝ] Vector) :
    observations K (L ∘ p) = fun k => mixed L (observations K p k) := by
  funext k
  exact PrimitiveFourier.coeff_linear volume (character k.val) p
    (Fluid.char_measurable _) (Fluid.char_norm _) hp L

theorem observation_bound (K : Finset Wave) {p q : Box → Vector} (hp : Integrable p)
    (hq : Integrable q) (L : Vector →L[ℝ] Vector) :
    ‖observations K (L ∘ p) - observations K (L ∘ q)‖ ≤
      2 * ‖L‖ * ‖observations K p - observations K q‖ := by
  rw [transform K hp,transform K hq]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  rw [Pi.sub_apply,mixed_sub]
  exact (mixed_bound L _).trans (mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (observations K p - observations K q) k) (by positivity))

theorem integrable_near {q : ℝ} {M : Gas} {a : Vector}
    (hq : 6 < q) (ha : ∀ᵐ x, localFields q M x = a) (f : Vector → Vector)
    (hm : Measurable f) (hc : ContinuousAt f a) :
    ∃ s > (0:ℝ), ∀ g : Gas, ‖g-M‖ < s → Integrable (f ∘ localFields q g) := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have hC := constant_pos q
  refine ⟨δ / constant q,by positivity,?_⟩
  intro g hg
  apply (integrable_const (1+‖f a‖)).mono' (hm.comp (fields_meas q g)).aestronglyMeasurable
  filter_upwards [ha,fields_lipschitz hq g M] with x hx hb
  have hn : dist (localFields q g x) a < δ := by
    rw [← hx,dist_eq_norm]
    exact hb.trans_lt ((lt_div_iff₀' hC).mp hg)
  have h₁ := h hn
  rw [dist_eq_norm] at h₁
  exact (norm_le_norm_sub_add _ (f a)).trans (add_le_add_left h₁.le _)

/-- A smooth reparametrization of the five fields retains recovery after
shrinking the neighborhood. The inverse derivative acts on the same modes. -/
theorem uniform_change_fields {q : ℝ} {M : Gas} {a : Vector} {C : ℝ}
    (hq : 6 < q) (ha : ∀ᵐ x, localFields q M x = a) (K : Finset Wave)
    (hC : 0 < C)
    (f : Vector → Vector) (hm : Measurable f) (hc : ContinuousAt f a)
    (L : Vector →L[ℝ] Vector)
    (hd : HasStrictFDerivAt (fun x => L (f x)) (ContinuousLinearMap.id ℝ Vector) a) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ S : Set Gas,
      (∀ g ∈ S, ∀ h ∈ S, ‖g-h‖ ≤ C * ‖moments q K g - moments q K h‖) →
      ∀ g ∈ S, ∀ h ∈ S, ‖g-M‖ < r → ‖h-M‖ < r →
        ‖g-h‖ ≤ B * ‖observations K (f ∘ localFields q g) - observations K (f ∘ localFields q h)‖ := by
  obtain ⟨s,hs,hi⟩ := integrable_near hq ha f hm hc
  obtain ⟨t,ht,happrox⟩ := obs_approx hq K ha _ hd (L.continuous.measurable.comp hm)
    (1/(2*C)) (by positivity)
  refine ⟨min s t,lt_min hs ht,1 + 4*C*‖L‖,by positivity,?_⟩
  intro S recovers g hg h hh h₁ h₂
  obtain ⟨hgs,hgt⟩ := lt_min_iff.mp h₁
  obtain ⟨hhs,hht⟩ := lt_min_iff.mp h₂
  let J := fun g => observations K (f ∘ localFields q g)
  let U := fun g => observations K (L ∘ (f ∘ localFields q g))
  let d := moments q K g - moments q K h
  have he : ‖U g - U h - d‖ ≤ (1/(2*C)) * ‖g-h‖ := happrox g h hgt hht
  have hb : ‖U g - U h‖ ≤ 2 * ‖L‖ * ‖J g - J h‖ := observation_bound K (hi g hgs) (hi h hhs) L
  have ht' : ‖d‖ ≤ (1/(2*C))*‖g-h‖ + 2*‖L‖*‖J g-J h‖ := by
    rw [← norm_sub_rev] at he
    exact (norm_le_norm_sub_add d (U g - U h)).trans (add_le_add he hb)
  have h₃ := (recovers g hg h hh).trans (mul_le_mul_of_nonneg_left ht' hC.le)
  rw [mul_add,← mul_assoc,show C*(1/(2*C)) = 1/2 by field_simp] at h₃
  change ‖g-h‖ ≤ _ * ‖J g-J h‖
  linarith [norm_nonneg (J g-J h)]

theorem change_fields {q : ℝ} {M : Gas} {a : Vector} {S : Set Gas} {C : ℝ}
    (hq : 6 < q) (ha : ∀ᵐ x, localFields q M x = a) (K : Finset Wave)
    (hC : 0 < C) (recovers : ∀ g ∈ S, ∀ h ∈ S, ‖g-h‖ ≤ C * ‖moments q K g - moments q K h‖)
    (f : Vector → Vector) (hm : Measurable f) (hc : ContinuousAt f a)
    (L : Vector →L[ℝ] Vector)
    (hd : HasStrictFDerivAt (fun x => L (f x)) (ContinuousLinearMap.id ℝ Vector) a) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ),
      ∀ g ∈ S, ∀ h ∈ S, ‖g-M‖ < r → ‖h-M‖ < r →
        ‖g-h‖ ≤ B * ‖observations K (f ∘ localFields q g) - observations K (f ∘ localFields q h)‖ := by
  obtain ⟨r,hr,B,hB,h⟩ := uniform_change_fields hq ha K hC f hm hc L hd
  exact ⟨r,hr,B,hB,h S recovers⟩

end Primitive

end ExactFluid
end
