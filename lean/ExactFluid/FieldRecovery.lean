-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LocalMoments
public import ExactFluid.ModeEnergy
public import ExactFluid.PrimitiveBall

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Primitive

variable {q : ℝ} {M : Gas} {m : Maxwell}

def observations (K : Finset Wave) (p : Box → Vector) : Fields K :=
  fun k j => ∫ x : Box, character k.val x * ↑(p x j)

theorem normalizedVolume : IsProbabilityMeasure (volume : Measure Box) := by
  rw [ModeEnergy.volume_eq_haar]
  unfold ModeEnergy.haar
  infer_instance

theorem obs_eq (hq : 6 < q) (K : Finset Wave) (g : Gas) :
    observations K (localFields q g) = moments q K g := by
  funext k j
  exact (integrated hq g k.val j).symm

theorem coeff_integrable (k : Wave) {f : Box → Vector} (hf : Integrable f) (j : Fin 5) :
    Integrable (fun x : Box => character k x * ↑(f x j)) := by
  have hm : Measurable (character k) := Fluid.char_measurable _
  have hfm := hf.aestronglyMeasurable
  apply hf.norm.mono' _
  · filter_upwards with x
    rw [norm_mul,Fluid.char_norm,one_mul,Complex.norm_real]
    exact norm_le_pi_norm _ j
  · exact hm.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_apply j).comp_aestronglyMeasurable hfm))

theorem obs_sub (K : Finset Wave) {f g : Box → Vector} (hf : Integrable f) (hg : Integrable g) :
    observations K (f-g) = observations K f - observations K g := by
  funext k j
  simp only [observations,Pi.sub_apply,Complex.ofReal_sub,mul_sub]
  exact integral_sub (coeff_integrable k.val hf j) (coeff_integrable k.val hg j)

theorem obs_bound (K : Finset Wave) {p : Box → Vector} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ᵐ x, ‖p x‖ ≤ b) : ‖observations K p‖ ≤ b := by
  let : IsProbabilityMeasure (volume : Measure Box) := normalizedVolume
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro k
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro j
  apply le_trans _ (show (∫ _x : Box, b) ≤ b by simp)
  apply norm_integral_le_of_norm_le (integrable_const b)
  filter_upwards [hp] with x hx
  rw [norm_mul, Fluid.char_norm, one_mul, Complex.norm_real]
  exact (norm_le_pi_norm _ _).trans hx

theorem obs_approx {a : Vector} (hq : 6 < q) (K : Finset Wave)
    (ha : ∀ᵐ x, localFields q M x = a)
    (f : Vector → Vector) (hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ Vector) a)
    (hm : Measurable f) (ε : ℝ) (he : 0 < ε) :
    ∃ r > (0:ℝ), ∀ g h : Gas, ‖g-M‖ < r → ‖h-M‖ < r →
      ‖(observations K (f ∘ localFields q g) - observations K (f ∘ localFields q h)) -
        (moments q K g - moments q K h)‖ ≤ ε * ‖g-h‖ := by
  have hc := constant_pos q
  let L := ε / constant q
  obtain ⟨s,hs,hrem⟩ := PrimitiveBall.remainder f a hf L (by unfold L; positivity)
  let r := s / constant q
  have near (g : Gas) (hg : ‖g-M‖ < r) : ∀ᵐ x, ‖localFields q g x - a‖ < s := by
    filter_upwards [ha, fields_lipschitz hq g M] with x hx hb
    rw [← hx]
    exact hb.trans_lt ((lt_div_iff₀' hc).mp hg)
  have integr (g : Gas) : Integrable (localFields q g) := by
    apply (integrable_const (constant q * ‖g‖)).mono' (fields_meas _ _).aestronglyMeasurable
    exact fields_bound hq g
  have integr' (g : Gas) (hg : ‖g-M‖ < r) : Integrable (f ∘ localFields q g) := by
    apply (integrable_const (L*s + s + ‖f a‖)).mono'
      (hm.comp (fields_meas q g)).aestronglyMeasurable
    filter_upwards [near g hg] with x hx
    have h := hrem _ a hx (by simpa using hs)
    have h₁ := norm_le_norm_sub_add (f (localFields q g x) - f a) (localFields q g x - a)
    have h₂ := norm_le_norm_sub_add (f (localFields q g x)) (f a)
    have h₃ := mul_le_mul_of_nonneg_left hx.le (by unfold L; positivity : 0 ≤ L)
    simp only [Function.comp_apply]
    linarith
  refine ⟨r,by unfold r; positivity,?_⟩
  intro g h hg hh
  rw [← obs_eq hq,← obs_eq hq,← obs_sub K (integr g) (integr h),
      ← obs_sub K (integr' g hg) (integr' h hh),
      ← obs_sub K ((integr' g hg).sub (integr' h hh)) ((integr g).sub (integr h))]
  apply obs_bound K (by positivity)
  filter_upwards [near g hg,near h hh,fields_lipschitz hq g h] with x hx hy hb
  refine (hrem _ _ hx hy).trans ?_
  refine (mul_le_mul_of_nonneg_left hb (by unfold L; positivity : 0 ≤ L)).trans_eq ?_
  rw [← mul_assoc,show L * constant q = ε from div_mul_cancel₀ _ hc.ne']

end Primitive

end ExactFluid
end
