-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

namespace ExactFluid.Cylinder

/-!
Split off w 0, integrate the transverse angle, then replace the transverse
radius by the full radius. The resulting formula `lintegral_cylinder` holds
even for infinite mass. In `radial_pushforward_le`, finiteness follows from
the derivative bound and integrability of the two-variable function.
-/

open MeasureTheory Real Set
open scoped ENNReal

noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Separate the axial coordinate and the two transverse Cartesian coordinates. -/
theorem volume_preserving_split :
    MeasurePreserving (fun w : V => (w 0, w 1, w 2)) volume
      (volume.prod (volume.prod volume)) := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 3)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  exact h₃.comp (h₂.comp h₁)

private theorem norm_split (w : V) :
    ‖w‖ = √((w 0) ^ 2 + ((w 1) ^ 2 + (w 2) ^ 2)) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]

/-- Integrate the angular variable in the transverse plane. -/
theorem lintegral_transverse {g : ℝ → ℝ≥0∞} (hg : Measurable g) (t : ℝ) :
    (∫⁻ p : ℝ × ℝ, g (√(t ^ 2 + (p.1 ^ 2 + p.2 ^ 2)))) =
      ENNReal.ofReal (2 * π) * ∫⁻ ρ : ℝ in Ioi 0, ENNReal.ofReal ρ * g (√(t ^ 2 + ρ ^ 2)) := by
  have hsq (ρ θ : ℝ) : (ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 = ρ ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, hsq, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp_rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- Cylindrical coordinates before replacing the transverse radius ρ by the full radius. -/
theorem lintegral_cylinder_transverse {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w : V, F (‖w‖, w 0)) =
      ENNReal.ofReal (2 * π) * ∫⁻ t : ℝ, ∫⁻ ρ : ℝ in Ioi 0,
        ENNReal.ofReal ρ * F (√(t ^ 2 + ρ ^ 2), t) := by
  let H := fun z : ℝ × ℝ × ℝ => F (√(z.1 ^ 2 + (z.2.1 ^ 2 + z.2.2 ^ 2)), z.1)
  have hH : Measurable H := hF.comp (by fun_prop :
    Measurable (fun z : ℝ × ℝ × ℝ => (√(z.1 ^ 2 + (z.2.1 ^ 2 + z.2.2 ^ 2)), z.1)))
  simp_rw [norm_split]
  change (∫⁻ w : V, H (w 0, w 1, w 2)) = _
  rw [volume_preserving_split.lintegral_comp hH, lintegral_prod H hH.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun t => ?_)
  exact lintegral_transverse (g := fun r => F (r, t))
    (hF.comp (measurable_id.prodMk measurable_const)) t

private theorem image_radius (t : ℝ) :
    (fun ρ : ℝ => √(t ^ 2 + ρ ^ 2)) '' Ioi 0 = Ioi |t| := by
  ext r
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have h : 0 < ρ := hρ
    rw [mem_Ioi, Real.lt_sqrt (abs_nonneg _), sq_abs]
    exact lt_add_of_pos_right _ (sq_pos_of_pos h)
  · intro hr
    have hr' : 0 < r := (abs_nonneg t).trans_lt hr
    have h : t ^ 2 < r ^ 2 := by
      rw [← sq_abs t]
      exact pow_lt_pow_left₀ hr (abs_nonneg _) (by decide)
    refine ⟨√(r ^ 2 - t ^ 2), Real.sqrt_pos.2 (sub_pos.2 h), ?_⟩
    dsimp only
    rw [Real.sq_sqrt (sub_nonneg.mpr h.le), show t ^ 2 + (r ^ 2 - t ^ 2) = r ^ 2 by ring,
      Real.sqrt_sq hr'.le]

/-- At fixed axial coordinate t, change the transverse radius to the full radius.
Both Jacobian weights are included, and neither endpoint is needed. -/
theorem lintegral_radius (g : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ ρ : ℝ in Ioi 0, ENNReal.ofReal ρ * g (√(t ^ 2 + ρ ^ 2))) =
      ∫⁻ r in Ioi |t|, ENNReal.ofReal r * g r := by
  let R := fun ρ : ℝ => √(t ^ 2 + ρ ^ 2)
  have hder : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt R (ρ / R ρ) ρ := by
    intro ρ hρ
    have h : 0 < ρ := hρ
    have hh := ((hasDerivAt_pow 2 ρ).const_add (t ^ 2)).sqrt (by positivity)
    norm_num at hh
    convert hh using 1
    unfold R
    ring
  have hm : StrictMonoOn R (Ioi 0) := by
    intro x hx y _ hxy
    exact Real.sqrt_lt_sqrt (by positivity : 0 ≤ t ^ 2 + x ^ 2)
      (add_lt_add_right (pow_lt_pow_left₀ hxy (le_of_lt hx) (by decide)) _)
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (f := R) (f' := fun ρ => ρ / R ρ)
    measurableSet_Ioi (fun ρ hρ => (hder ρ hρ).hasDerivWithinAt) hm.injOn
    (fun r => ENNReal.ofReal r * g r)
  have him : R '' Ioi 0 = Ioi |t| := image_radius t
  rw [him] at hj
  rw [hj]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
  have h : 0 < ρ := hρ
  have hp : 0 < R ρ := by unfold R; positivity
  rw [abs_of_pos (div_pos h hp), ← mul_assoc, ← ENNReal.ofReal_mul (div_pos h hp).le,
    div_mul_cancel₀ _ hp.ne']

/-- Classical cylindrical formula, with the full radius r and first coordinate t. -/
theorem lintegral_cylinder {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w : V, F (‖w‖, w 0)) =
      ENNReal.ofReal (2 * π) * ∫⁻ t : ℝ, ∫⁻ r in Ioi |t|, ENNReal.ofReal r * F (r, t) := by
  rw [lintegral_cylinder_transverse hF]
  exact congrArg (ENNReal.ofReal (2 * π) * ·)
    (lintegral_congr fun t => lintegral_radius (fun r => F (r, t)) t)

section Pushforward

variable {ν ν' : ℝ → ℝ} {a : ℝ}

/-- Only positive radii need a strictly positive derivative. -/
theorem strictMonoOn_radius (ha : 0 < a)
    (hν : ∀ r, 0 ≤ r → HasDerivAt ν (ν' r) r)
    (hlower : ∀ r, 0 ≤ r → a * (r / √(1 + r ^ 2)) ≤ ν' r) :
    StrictMonoOn ν (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · exact fun r hr => (hν r (le_of_lt hr)).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : 0 < r := interior_subset hr
    rw [(hν r hr'.le).deriv]
    exact lt_of_lt_of_le (by positivity) (hlower r hr'.le)

/-- The lower derivative bound absorbs the radial Jacobian. We only enlarge
the image to the whole line, so no surjectivity of ν is needed. -/
theorem lintegral_radius_le (ha : 0 < a)
    (hν : ∀ r, 0 ≤ r → HasDerivAt ν (ν' r) r)
    (hlower : ∀ r, 0 ≤ r → a * (r / √(1 + r ^ 2)) ≤ ν' r)
    (g : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ r in Ioi |t|, ENNReal.ofReal r *
      (ENNReal.ofReal ((√(1 + r ^ 2))⁻¹) * g (ν r))) ≤
        ENNReal.ofReal a⁻¹ * ∫⁻ y, g y := by
  have hj := lintegral_image_eq_lintegral_abs_deriv_mul (f := ν) (f' := ν')
    measurableSet_Ioi (fun r hr => (hν r (le_of_lt hr)).hasDerivWithinAt)
    (strictMonoOn_radius ha hν hlower).injOn g
  calc
    _ ≤ ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal r *
        (ENNReal.ofReal ((√(1 + r ^ 2))⁻¹) * g (ν r)) :=
      lintegral_mono_set (Ioi_subset_Ioi (abs_nonneg t))
    _ ≤ ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal a⁻¹ *
        (ENNReal.ofReal |ν' r| * g (ν r)) := by
      refine setLIntegral_mono' measurableSet_Ioi (fun r hr => ?_)
      have hr' : 0 ≤ r := le_of_lt hr
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr',
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, le_inv_mul_iff₀ ha]
      exact (hlower r hr').trans (le_abs_self _)
    _ = ENNReal.ofReal a⁻¹ * ∫⁻ y in ν '' Ioi 0, g y := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hj]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- The radial pushforward for nonnegative measurable integrands, including
infinite values. The derivative is only used on nonnegative arguments. -/
theorem lintegral_radial_pushforward_le {f : ℝ × ℝ → ℝ≥0∞} (ha : 0 < a)
    (hν : ∀ r, 0 ≤ r → HasDerivAt ν (ν' r) r)
    (hlower : ∀ r, 0 ≤ r → a * (r / √(1 + r ^ 2)) ≤ ν' r)
    (hf : Measurable f) :
    (∫⁻ w : V, ENNReal.ofReal ((√(1 + ‖w‖ ^ 2))⁻¹) * f (ν ‖w‖, w 0)) ≤
      ENNReal.ofReal (2 * π / a) * ∫⁻ z, f z := by
  have hc : ContinuousOn ν (Ici 0) :=
    fun r hr => (hν r hr).continuousAt.continuousWithinAt
  have habs : Continuous (fun r : ℝ => ν |r|) :=
    hc.comp_continuous continuous_abs (fun r => abs_nonneg r)
  -- A measurable extension is needed only to invoke the cylindrical identity.
  let F := fun z : ℝ × ℝ =>
    ENNReal.ofReal ((√(1 + z.1 ^ 2))⁻¹) * f (ν |z.1|, z.2)
  have hF : Measurable F := by
    refine Measurable.mul (by fun_prop) ?_
    exact hf.comp ((habs.measurable.comp measurable_fst).prodMk measurable_snd)
  have hcyl := lintegral_cylinder hF
  simp only [F, abs_of_nonneg (norm_nonneg _)] at hcyl
  rw [hcyl]
  calc
    _ ≤ ENNReal.ofReal (2 * π) * ∫⁻ t : ℝ, ENNReal.ofReal a⁻¹ * ∫⁻ y : ℝ, f (y, t) := by
      apply mul_le_mul_right
      refine lintegral_mono (fun t => ?_)
      refine le_trans (le_of_eq ?_) (lintegral_radius_le ha hν hlower (fun y => f (y, t)) t)
      refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [abs_of_pos ((abs_nonneg t).trans_lt hr)]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, div_eq_mul_inv,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π),
        Measure.volume_eq_prod, lintegral_prod_symm f hf.aemeasurable]

/-- The radial pushforward estimate for I₂, with the first coordinate as the axis
and the factor 2π from integration over the transverse angle. -/
theorem radial_pushforward_le {f : ℝ × ℝ → ℝ} (ha : 0 < a)
    (hν : ∀ r, 0 ≤ r → HasDerivAt ν (ν' r) r)
    (hlower : ∀ r, 0 ≤ r → a * (r / √(1 + r ^ 2)) ≤ ν' r)
    (hfm : Measurable f) (hfn : ∀ z, 0 ≤ f z) (hfi : Integrable f) :
    Integrable (fun w : V => f (ν ‖w‖, w 0) / √(1 + ‖w‖ ^ 2)) ∧
      (∫ w : V, f (ν ‖w‖, w 0) / √(1 + ‖w‖ ^ 2)) ≤ 2 * π / a * ∫ z, f z := by
  let g := fun w : V => f (ν ‖w‖, w 0) / √(1 + ‖w‖ ^ 2)
  have hc : ContinuousOn ν (Ici 0) :=
    fun r hr => (hν r hr).continuousAt.continuousWithinAt
  have hw : Continuous (fun w : V => ν ‖w‖) :=
    hc.comp_continuous continuous_norm (fun w => norm_nonneg w)
  have hgm : Measurable g := by
    have h0 : Measurable (fun w : V => w 0) := by fun_prop
    exact (hfm.comp (hw.measurable.prodMk h0)).div (by fun_prop)
  have hgn : 0 ≤ᵐ[volume] g :=
    ae_of_all _ (fun w => div_nonneg (hfn _) (Real.sqrt_nonneg _))
  have hB : (∫⁻ w : V, ENNReal.ofReal (g w)) ≤
      ENNReal.ofReal (2 * π / a * ∫ z, f z) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π / a),
      ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hfn)]
    refine le_trans (le_of_eq ?_)
      (lintegral_radial_pushforward_le ha hν hlower hfm.ennreal_ofReal)
    refine lintegral_congr fun w => ?_
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  have hgi : Integrable g :=
    ⟨hgm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hgn).2 (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hgi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hfn))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hgi hgn]
  exact hB

end Pushforward

end

end ExactFluid.Cylinder
