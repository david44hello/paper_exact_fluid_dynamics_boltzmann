-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import ExactFluid.Basic
public import ExactFluid.KernelGeometry
public import ExactFluid.ZAverage
public import ExactFluid.PolarRadial

@[expose] public section

noncomputable section
namespace ExactFluid.Angular

open MeasureTheory Set Filter Topology KernelGeometry
open scoped RealInnerProductSpace ENNReal

/-! # The geometric integral in Theorem 4.1

We derive the axial spherical integration formula from planar polar coordinates.
Nonnegative integrals allow the coordinate changes before integrability is known.
-/

private theorem volume_preserving_coordinates :
    MeasurePreserving (fun y : Velocity => (y 0, y 1, y 2)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have k := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)
  exact k.comp h

private theorem split_axis (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : Velocity, F (‖y‖, y 0)) =
      ∫⁻ x : ℝ, ∫⁻ q : ℝ × ℝ, F (Real.sqrt (x^2 + (q.1^2 + q.2^2)), x) := by
  let G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun q =>
    F (Real.sqrt (q.1^2 + (q.2.1^2 + q.2.2^2)), q.1)
  have hG : Measurable G := hF.comp (by fun_prop :
    Measurable (fun q : ℝ × ℝ × ℝ => (Real.sqrt (q.1^2 + (q.2.1^2 + q.2.2^2)), q.1)))
  calc
    _ = ∫⁻ y : Velocity, G (y 0, y 1, y 2) := by
      apply lintegral_congr
      intro y
      have hy : ‖y‖ ^ 2 = (y 0)^2 + ((y 1)^2 + (y 2)^2) := by
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      simp only [G, ← hy, Real.sqrt_sq (norm_nonneg y)]
    _ = ∫⁻ q, G q := volume_preserving_coordinates.lintegral_comp hG
    _ = _ := by rw [Measure.volume_eq_prod, lintegral_prod _ hG.aemeasurable]

/-- Planar radial integration with the angular variable integrated out. -/
private theorem planar (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ q : ℝ × ℝ, g (q.1^2 + q.2^2)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (r^2) := by
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have heq (q : ℝ × ℝ) :
      (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
    rw [polarCoord_symm_apply]
    simp only [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [heq, smul_eq_mul]
  have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.1 * g (q.1^2)) := by fun_prop
  rw [lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]

/-- For fixed axial coordinate x, change transverse radius r to total radius s.
The product r dr becomes s ds on the open interval s > |x|. -/
private theorem change_radius (x : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g (Real.sqrt (x^2 + r^2))) =
      ∫⁻ s in Ioi |x|, ENNReal.ofReal s * g s := by
  let R (s : ℝ) := Real.sqrt (s^2 - x^2)
  have hs2 {s : ℝ} (hs : |x| < s) : 0 < s^2 - x^2 := by
    apply sub_pos.mpr
    simpa only [sq_abs] using pow_lt_pow_left₀ hs (abs_nonneg x) (by decide : 2 ≠ 0)
  have hR {s : ℝ} (hs : |x| < s) : 0 < R s := Real.sqrt_pos.mpr (hs2 hs)
  have himg : R '' Ioi |x| = Ioi 0 := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact hR hs
    · intro r hr
      have hr0 : 0 < r := hr
      refine ⟨Real.sqrt (x^2 + r^2), ?_, ?_⟩
      · exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith [sq_pos_of_pos hr0])
      · simp only [R, Real.sq_sqrt (by positivity : 0 ≤ x^2 + r^2), add_sub_cancel_left,
          Real.sqrt_sq hr0.le]
  have hmono : MonotoneOn R (Ioi |x|) := by
    intro a ha b _ hab
    exact Real.sqrt_le_sqrt (sub_le_sub
      (pow_le_pow_left₀ ((abs_nonneg x).trans (show |x| < a from ha).le) hab 2) le_rfl)
  have hder (s : ℝ) (hs : s ∈ Ioi |x|) :
      HasDerivWithinAt R (s / R s) (Ioi |x|) s := by
    have hd := (((hasDerivAt_id' s).pow 2).sub_const (x^2)).sqrt (hs2 hs).ne'
    have h : HasDerivAt R (s / R s) s := by
      convert hd using 1
      simp [R]
      ring
    exact h.hasDerivWithinAt
  calc
    _ = ∫⁻ r in R '' Ioi |x|, ENNReal.ofReal r * g (Real.sqrt (x^2 + r^2)) := by rw [himg]
    _ = _ := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hder hmono]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := (abs_nonneg x).trans_lt hs
      have he : x^2 + R s ^ 2 = s^2 := by
        rw [show R s ^ 2 = _ from Real.sq_sqrt (hs2 hs).le]
        ring
      rw [he, Real.sqrt_sq hs0.le, ← mul_assoc, ← ENNReal.ofReal_mul
        (div_nonneg hs0.le (hR hs).le), div_mul_cancel₀ _ (hR hs).ne']

/-- Reorder the meridional region |x| < s using Tonelli. -/
private theorem swap_region (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x : ℝ, ∫⁻ s in Ioi |x|, G (s, x)) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioo (-s) s, G (s, x) := by
  let H := {q : ℝ × ℝ | |q.1| < q.2}.indicator (fun q => G (q.2, q.1))
  have hH : Measurable H :=
    (hG.comp measurable_swap).indicator (measurableSet_lt measurable_fst.abs measurable_snd)
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ s in Ioi (0 : ℝ), H (x, s) := by
      refine lintegral_congr fun x => ?_
      have hi : Ioi |x| ∩ Ioi 0 = Ioi |x| :=
        inter_eq_left.mpr (Ioi_subset_Ioi (abs_nonneg x))
      have he : (fun s : ℝ => H (x, s)) = (Ioi |x|).indicator (fun s => G (s, x)) := by
        funext s
        simp only [H, indicator, mem_ofPred_eq, mem_Ioi]
      rw [he, setLIntegral_indicator measurableSet_Ioi, hi]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x : ℝ, H (x, s) :=
      lintegral_lintegral_swap (f := fun x s => H (x, s)) hH.aemeasurable
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      simp only [H, indicator, mem_ofPred_eq, mem_Ioo, abs_lt]

private theorem scale_angle (s : ℝ) (hs : 0 < s) (g : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioo (-s) s, g x) =
      ENNReal.ofReal s * ∫⁻ u in Ioo (-1 : ℝ) 1, g (s * u) := by
  have him : (fun u => s * u) '' Ioo (-1 : ℝ) 1 = Ioo (-s) s := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa only [mem_Ioo, mul_neg, mul_one] using
        And.intro (mul_lt_mul_of_pos_left hu.1 hs) (mul_lt_mul_of_pos_left hu.2 hs)
    · intro hx
      refine ⟨x / s, ⟨(lt_div_iff₀ hs).mpr ?_, (div_lt_iff₀ hs).mpr ?_⟩,
        mul_div_cancel₀ x hs.ne'⟩
      · simpa only [neg_one_mul] using hx.1
      · simpa only [one_mul] using hx.2
  have hd (u : ℝ) (_ : u ∈ Ioo (-1 : ℝ) 1) :
      HasDerivWithinAt (fun x => s * x) s (Ioo (-1 : ℝ) 1) u :=
    (hasDerivAt_const_mul s).hasDerivWithinAt
  have hm : MonotoneOn (fun x => s * x) (Ioo (-1 : ℝ) 1) :=
    fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hs.le
  rw [← him, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hd hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem first_axis (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : Velocity, F (‖y‖, y 0)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s^2) * ∫⁻ u in Ioo (-1 : ℝ) 1, F (s, s * u) := by
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal q.1 * F q
  have hG : Measurable G := by unfold G; fun_prop
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ q : ℝ × ℝ, F (Real.sqrt (x^2 + (q.1^2 + q.2^2)), x) :=
      split_axis F hF
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ x : ℝ, ∫⁻ s in Ioi |x|, G (s, x) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      have hm : Measurable (fun r : ℝ => F (Real.sqrt (x^2 + r), x)) := by fun_prop
      rw [planar _ hm, change_radius x (fun s => F (s, x))]
    _ = _ := by
      rw [swap_region G hG]
      apply congrArg (ENNReal.ofReal (2 * Real.pi) * ·)
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      change (∫⁻ x in Ioo (-s) s, ENNReal.ofReal s * F (s, x)) = _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        scale_angle s hs (fun x => F (s, x)), ← mul_assoc,
        ← ENNReal.ofReal_mul (le_of_lt hs), sq]

open Submodule in
/-- In three dimensions the polar cosine has constant density on (-1, 1).
This holds for every nonnegative measurable integrand, including infinite integrals. -/
theorem lintegral_axis (v : Velocity) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : Velocity, F (‖y‖, ⟪v, y⟫ / ‖y‖)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s^2) * ∫⁻ u in Ioo (-1 : ℝ) 1, F (s, ‖v‖ * u) := by
  let a : Velocity := EuclideanSpace.single 0 ‖v‖
  have ha : ‖a‖ = ‖v‖ := by simp [a, EuclideanSpace.single]
  let U : Velocity ≃ₗᵢ[ℝ] Velocity := (ℝ ∙ (a - v))ᗮ.reflection
  have hua : U a = v := reflection_sub ha
  have hinner (y : Velocity) : ⟪v, U y⟫ = ‖v‖ * y 0 := by
    calc
      _ = ⟪U a, U y⟫ := by rw [hua]
      _ = ⟪a, y⟫ := U.inner_map_map a y
      _ = _ := by simp [a, EuclideanSpace.inner_single_left]
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => F (q.1, ‖v‖ * q.2 / q.1)
  have hG : Measurable G := by unfold G; fun_prop
  have hm : Measurable (fun y : Velocity => F (‖y‖, ⟪v, y⟫ / ‖y‖)) := by fun_prop
  calc
    _ = ∫⁻ y : Velocity, F (‖U y‖, ⟪v, U y⟫ / ‖U y‖) :=
      (U.measurePreserving.lintegral_comp hm).symm
    _ = ∫⁻ y : Velocity, G (‖y‖, y 0) := by
      simp only [G, hinner, U.norm_map]
    _ = _ := by
      rw [first_axis G hG]
      apply congrArg (ENNReal.ofReal (2 * Real.pi) * ·)
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      apply congrArg (ENNReal.ofReal (s^2) * ·)
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      have hs0 : 0 < s := hs
      have h : ‖v‖ * (s * u) / s = ‖v‖ * u := by field_simp
      simp only [G, h]

private theorem axial_translate (v y : Velocity) :
    sep v (v + y) = ‖y‖ ∧ axial v (v + y) = ⟪v, y⟫ / ‖y‖ + ‖y‖ / 2 := by
  have hsep : sep v (v + y) = ‖y‖ := by simp [sep]
  refine ⟨hsep, ?_⟩
  rw [axial, hsep, norm_add_sq_real]
  by_cases hy : ‖y‖ = 0
  · simp [hy]
  · field_simp
    ring

/-- Polar coordinates centered at v, with the second coordinate in the kernel's
normalization. Neither the inverse distance nor any decay is built into this formula. -/
theorem lintegral_sep_axial (v : Velocity) (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w : Velocity, F (sep v w, axial v w)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (s^2) * ∫⁻ u in Ioo (-1 : ℝ) 1, F (s, ‖v‖ * u + s/2) := by
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => F (q.1, q.2 + q.1 / 2)
  have hG : Measurable G := by unfold G; fun_prop
  rw [← lintegral_add_left_eq_self (fun w => F (sep v w, axial v w)) v]
  calc
    _ = ∫⁻ y : Velocity, G (‖y‖, ⟪v, y⟫ / ‖y‖) := by
      refine lintegral_congr fun y => ?_
      simp only [G, (axial_translate v y).1, (axial_translate v y).2]
    _ = _ := lintegral_axis v G hG

/-- A real-valued version for nonnegative integrands. Integrability on velocity
space follows from the angular and radial integrability on the right. -/
theorem integral_sep_axial (v : Velocity) (F : ℝ × ℝ → ℝ)
    (hF : Measurable F) (h0 : ∀ q, 0 ≤ F q)
    (hangle : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun u => F (s, ‖v‖ * u + s/2)) (Ioo (-1 : ℝ) 1))
    (hrad : IntegrableOn (fun s : ℝ => s^2 *
      ∫ u in Ioo (-1 : ℝ) 1, F (s, ‖v‖ * u + s/2)) (Ioi 0)) :
    Integrable (fun w : Velocity => F (sep v w, axial v w)) ∧
      (∫ w : Velocity, F (sep v w, axial v w)) =
        2 * Real.pi * ∫ s in Ioi (0 : ℝ), s^2 *
          ∫ u in Ioo (-1 : ℝ) 1, F (s, ‖v‖ * u + s/2) := by
  let K (w : Velocity) := F (sep v w, axial v w)
  let J (s : ℝ) := s^2 * ∫ u in Ioo (-1 : ℝ) 1, F (s, ‖v‖ * u + s/2)
  have hK : Measurable K := by unfold K axial sep; fun_prop
  have hK0 : 0 ≤ᵐ[volume] K := ae_of_all _ (fun _ => h0 _)
  have hJ0 (s : ℝ) : 0 ≤ J s :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => h0 _)
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have heq : (∫⁻ w, ENNReal.ofReal (K w)) =
      ENNReal.ofReal (2 * Real.pi * ∫ s in Ioi (0 : ℝ), J s) := by
    calc
      _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (s^2) * ∫⁻ u in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (F (s, ‖v‖ * u + s/2)) :=
        lintegral_sep_axial v (fun q => ENNReal.ofReal (F q)) (hF.ennreal_ofReal)
      _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (J s) := by
        apply congrArg (ENNReal.ofReal (2 * Real.pi) * ·)
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have ha := ofReal_integral_eq_lintegral_ofReal (hangle s hs)
          (ae_of_all _ fun _ => h0 _)
        simp only [J, ENNReal.ofReal_mul (sq_nonneg s), ha]
      _ = _ := by
        rw [ENNReal.ofReal_mul hπ, ofReal_integral_eq_lintegral_ofReal
          (show Integrable J (volume.restrict (Ioi 0)) from hrad) (ae_of_all _ hJ0)]
  have hfin : Integrable K := by
    refine ⟨hK.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hK0).mpr ?_⟩
    rw [heq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  change (∫ w, K w) = 2 * Real.pi * ∫ s in Ioi (0 : ℝ), J s
  rw [integral_eq_lintegral_of_nonneg_ae hK0 hK.aestronglyMeasurable, heq,
    ENNReal.toReal_ofReal (mul_nonneg hπ (integral_nonneg hJ0))]

/-- The powered profile, defined on the whole coordinate plane for measurability. -/
private def profile (c p : ℝ) (q : ℝ × ℝ) : ℝ :=
  ‖1 / q.1 * Real.exp (-c * (q.1^2 + q.2^2))‖ ^ p

private theorem profile_eq (c p : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    profile c p (s, z) =
      (1/s * Real.exp (-c*s^2))^p * Real.exp (-(c*p)*z^2) := by
  change ‖1 / s * Real.exp (-c * (s^2 + z^2))‖ ^ p = _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_add, Real.exp_add, ← mul_assoc,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    show -c * z^2 * p = -(c*p) * z^2 by ring]

private def angle (b r s : ℝ) : ℝ :=
  ∫ u in Ioo (-1 : ℝ) 1, Real.exp (-b * (r * u + s/2)^2)

private theorem measurable_angle (b r : ℝ) : Measurable (angle b r) := by
  have hm : Measurable (fun q : ℝ × ℝ => Real.exp (-b * (r * q.2 + q.1/2)^2)) := by
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo (-1 : ℝ) 1))).measurable

private theorem angle_bound (b : ℝ) (hb : 0 < b) :
    ∃ B > (0 : ℝ), ∀ r : ℝ, 0 ≤ r → ∀ s : ℝ,
      0 ≤ angle b r s ∧ angle b r s ≤ B / Real.sqrt (1 + r^2) := by
  obtain ⟨B, hB, h⟩ := ZAverage.average b hb
  refine ⟨B, hB, fun r hr s => ⟨integral_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩⟩
  have hs := h r hr s
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at hs
  exact hs

private theorem integrate_profile (c p : ℝ) (v : Velocity)
    (hr : IntegrableOn (fun s : ℝ =>
      s^2 * (1/s * Real.exp (-c*s^2))^p * angle (c*p) ‖v‖ s) (Ioi 0)) :
    Integrable (fun w => profile c p (sep v w, axial v w)) ∧
      (∫ w, profile c p (sep v w, axial v w)) =
        2 * Real.pi * ∫ s in Ioi (0 : ℝ),
          s^2 * (1/s * Real.exp (-c*s^2))^p * angle (c*p) ‖v‖ s := by
  have hF : Measurable (profile c p) := by unfold profile; fun_prop
  have h0 (q : ℝ × ℝ) : 0 ≤ profile c p q := Real.rpow_nonneg (norm_nonneg _) _
  have ha (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun u => profile c p (s, ‖v‖ * u + s/2)) (Ioo (-1 : ℝ) 1) := by
    simp_rw [profile_eq c p hs]
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    apply Continuous.intervalIntegrable
    fun_prop
  have he : EqOn (fun s : ℝ => s^2 *
      ∫ u in Ioo (-1 : ℝ) 1, profile c p (s, ‖v‖ * u + s/2))
      (fun s : ℝ => s^2 * (1/s * Real.exp (-c*s^2))^p * angle (c*p) ‖v‖ s) (Ioi 0) := by
    intro s hs
    simp only [profile_eq c p hs, integral_const_mul, angle, mul_assoc]
  obtain ⟨hi, heq⟩ := integral_sep_axial v (profile c p) hF h0 ha
    (hr.congr_fun he.symm measurableSet_Ioi)
  exact ⟨hi, heq.trans (congrArg (2 * Real.pi * ·) (setIntegral_congr_fun measurableSet_Ioi he))⟩

/-- The geometric integral I₁ in Theorem 4.1, with any real exponent in (0, 3).
The constant is uniform over the center v. -/
theorem I₁ (c p : ℝ) (hc : 0 < c) (hp : 0 < p) (hp3 : p < 3) :
    ∃ A > (0 : ℝ), ∀ v : Velocity,
      let f := fun w : Velocity =>
        1 / sep v w * Real.exp (-c * (sep v w ^ 2 + axial v w ^ 2))
      Integrable (fun w => ‖f w‖ ^ p) ∧ (∫ w, ‖f w‖ ^ p) ≤ A / bracket v := by
  obtain ⟨B, hB, hb⟩ := angle_bound (c*p) (mul_pos hc hp)
  obtain ⟨C, hC, hrad⟩ := PolarRadial.radial c p hc hp3 hp
  refine ⟨2 * Real.pi * (C * B), by positivity, fun v => ?_⟩
  obtain ⟨hi, hle⟩ := hrad ‖v‖ B (norm_nonneg v) hB (angle (c*p) ‖v‖)
    (measurable_angle _ _) (fun s _ => hb ‖v‖ (norm_nonneg v) s)
  obtain ⟨hfin, heq⟩ := integrate_profile c p v hi
  refine ⟨hfin, ?_⟩
  change (∫ w, profile c p (sep v w, axial v w)) ≤ 2 * Real.pi * (C * B) / bracket v
  rw [heq, bracket, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end ExactFluid.Angular
end
