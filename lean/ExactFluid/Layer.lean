-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

namespace ExactFluid.Layer

/-!
The singular exponents come from p = 5/3. Both `integral_sigma_five_thirds` and
`integral_layer_le` return integrability as the first conjunct. For the layer,
reflection gives the exact optimal constant without choosing a cutoff radius.
The last two theorems include the affine substitutions in the coordinates (ν, w₁).
-/

open MeasureTheory Real

noncomputable section

/-- The mass of the normalized transverse profile. -/
def sigmaConst (p : ℝ) : ℝ := ∫ t : ℝ, (1 + t ^ 2) ^ (-p / 2)

theorem integrable_sigmaProfile {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-p / 2)) := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := p)
      (by simpa using hp))

theorem sigmaConst_pos {p : ℝ} (hp : 1 < p) : 0 < sigmaConst p := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) _ (integrable_sigmaProfile hp)
  · intro t
    exact Real.rpow_nonneg (by positivity) _
  · simp
  · apply Continuous.rpow_const (by fun_prop)
    intro t
    left
    positivity

private theorem sigma_rescale {Y : ℝ} (hY : Y ≠ 0) (p : ℝ) :
    (fun σ : ℝ => (Y ^ 2 + σ ^ 2) ^ (-p / 2)) =
      fun σ : ℝ => |Y| ^ (-p) * (1 + (σ / |Y|) ^ 2) ^ (-p / 2) := by
  funext σ
  have heq : Y ^ 2 + σ ^ 2 = |Y| ^ 2 * (1 + (σ / |Y|) ^ 2) := by
    rw [div_pow, sq_abs]
    field_simp
  rw [heq, Real.mul_rpow (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast_mul (abs_nonneg Y)]
  push_cast
  rw [show 2 * (-p / 2) = -p by ring]

/-- Convergence of the inner integral away from the single exceptional slice. -/
theorem integrable_sigma {p Y : ℝ} (hp : 1 < p) (hY : Y ≠ 0) :
    Integrable (fun σ : ℝ => (Y ^ 2 + σ ^ 2) ^ (-p / 2)) := by
  rw [sigma_rescale hY]
  exact ((integrable_sigmaProfile hp).comp_div (abs_ne_zero.mpr hY)).const_mul _

/-- Dilation by the absolute value of the radial coordinate gives the exact power. -/
theorem integral_sigma {p Y : ℝ} (hp : 1 < p) (hY : Y ≠ 0) :
    Integrable (fun σ : ℝ => (Y ^ 2 + σ ^ 2) ^ (-p / 2)) ∧
      (∫ σ : ℝ, (Y ^ 2 + σ ^ 2) ^ (-p / 2)) = sigmaConst p * |Y| ^ (1 - p) := by
  refine ⟨integrable_sigma hp hY, ?_⟩
  rw [sigma_rescale hY, integral_const_mul,
    Measure.integral_comp_div (fun t : ℝ => (1 + t ^ 2) ^ (-p / 2)) |Y|,
    abs_abs, smul_eq_mul, sub_eq_add_neg, Real.rpow_add (abs_pos.mpr hY), Real.rpow_one]
  unfold sigmaConst
  ring

/-- The exact centered mass, obtained from the Euler integral on the positive half-line. -/
theorem integral_centered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ, exp (-b * |x|) * |x| ^ (a - 1)) = 2 * Gamma a * b ^ (-a) := by
  calc
    _ = ∫ x : ℝ, |x| ^ (a - 1) * exp (-(b * |x|)) := by
      simp_rw [neg_mul, mul_comm (exp _)]
    _ = 2 * ((1 / b) ^ a * Gamma a) := by
      rw [integral_comp_abs (f := fun t : ℝ => t ^ (a - 1) * exp (-(b * t))),
        Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb]
    _ = _ := by rw [one_div, Real.rpow_neg_eq_inv_rpow]; ring

theorem integrable_centered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ => exp (-b * |x|) * |x| ^ (a - 1)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_centered ha hb]
  positivity

/-- Pairing opposite points about the midpoint orders the two decreasing factors together. -/
private theorem pair_le {a b x y : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) :
    exp (-b * y) * x ^ (a - 1) + exp (-b * x) * y ^ (a - 1) ≤
      exp (-b * x) * x ^ (a - 1) + exp (-b * y) * y ^ (a - 1) := by
  have h : 0 ≤ (exp (-b * x) - exp (-b * y)) * (x ^ (a - 1) - y ^ (a - 1)) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hb.le))))
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx hxy (sub_nonpos.mpr ha)))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hyx (neg_nonpos.mpr hb.le))))
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hy hyx (sub_nonpos.mpr ha)))
  linarith only [h]

/-- Integrating a paired inequality over the line. The majorant also proves convergence. -/
private theorem integral_le_of_reflection {f g : ℝ → ℝ} (v : ℝ)
    (hf : AEStronglyMeasurable f volume) (hn : ∀ x, 0 ≤ f x) (hg : Integrable g)
    (h : ∀ᵐ x ∂volume, f x + f (v - x) ≤ g x + g (v - x)) :
    Integrable f ∧ (∫ x, f x) ≤ ∫ x, g x := by
  have hgg := hg.add (hg.comp_sub_left v)
  have hfi : Integrable f := by
    refine hgg.mono' hf ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact (le_add_of_nonneg_right (hn (v - x))).trans hx
  refine ⟨hfi, ?_⟩
  have hh := integral_mono_ae (hfi.add (hfi.comp_sub_left v)) hgg h
  rw [integral_add' hfi (hfi.comp_sub_left v), integral_add' hg (hg.comp_sub_left v),
    integral_sub_left_eq_self f volume v, integral_sub_left_eq_self g volume v] at hh
  linarith only [hh]

/-- For a decreasing, locally integrable power the maximal mass is attained at zero.
Reflection exchanges the two radii. We exclude their zeros when comparing negative powers. -/
theorem integral_shifted_le {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (v : ℝ) :
    Integrable (fun x : ℝ => exp (-b * |x - v|) * |x| ^ (a - 1)) ∧
      (∫ x : ℝ, exp (-b * |x - v|) * |x| ^ (a - 1)) ≤ 2 * Gamma a * b ^ (-a) := by
  rw [← integral_centered ha hb]
  refine integral_le_of_reflection v (by fun_prop) (fun x => by positivity)
    (integrable_centered ha hb) ?_
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne v] with x hx hxv
  rw [sub_right_comm v x v, sub_self, zero_sub, abs_neg, abs_sub_comm x v]
  exact pair_le ha' hb (abs_pos.mpr hx) (abs_pos.mpr (sub_ne_zero.mpr hxv.symm))

/-- The explicit coefficient of the uniform layer bound, independent of R and Yv. -/
def layerConst (c : ℝ) : ℝ := 2 * Gamma (1 / 3) * c ^ (-1 / 3 : ℝ)

theorem layerConst_pos {c : ℝ} (hc : 0 < c) : 0 < layerConst c := by
  unfold layerConst
  positivity

/-- The transverse integral at the exponent of Theorem 4.1. -/
theorem integral_sigma_five_thirds {Y : ℝ} (hY : Y ≠ 0) :
    Integrable (fun σ : ℝ => (Y ^ 2 + σ ^ 2) ^ (-5 / 6 : ℝ)) ∧
      (∫ σ : ℝ, (Y ^ 2 + σ ^ 2) ^ (-5 / 6 : ℝ)) =
        sigmaConst (5 / 3) * |Y| ^ (-2 / 3 : ℝ) := by
  simpa only [show -(5 / 3 : ℝ) / 2 = -5 / 6 by norm_num,
    show (1 : ℝ) - 5 / 3 = -2 / 3 by norm_num] using
    integral_sigma (p := 5 / 3) (by norm_num) hY

/-- The one-dimensional estimate in Theorem 4.1, uniform over all real centers. -/
theorem integral_layer_le {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (Yv : ℝ) :
    Integrable (fun Y : ℝ => exp (-c * R * |Y - Yv|) * |Y| ^ (-2 / 3 : ℝ)) ∧
      (∫ Y : ℝ, exp (-c * R * |Y - Yv|) * |Y| ^ (-2 / 3 : ℝ)) ≤
        layerConst c * R ^ (-1 / 3 : ℝ) := by
  have h := integral_shifted_le (a := 1 / 3) (by norm_num) (by norm_num) (mul_pos hc hR) Yv
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num, show -(1 / 3 : ℝ) = -1 / 3 by norm_num,
    Real.mul_rpow hc.le hR.le, ← mul_assoc, ← neg_mul] at h
  exact h

/-- At Yv = 0 the constant in the layer estimate is attained. -/
theorem integral_layer_centered {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    (∫ Y : ℝ, exp (-c * R * |Y|) * |Y| ^ (-2 / 3 : ℝ)) =
      layerConst c * R ^ (-1 / 3 : ℝ) := by
  have h := integral_centered (a := 1 / 3) (by norm_num) (mul_pos hc hR)
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num, show -(1 / 3 : ℝ) = -1 / 3 by norm_num,
    Real.mul_rpow hc.le hR.le, ← mul_assoc, ← neg_mul] at h
  exact h

/-- Coefficient for the two-dimensional estimate after integrating in σ. -/
def i2Const (c : ℝ) : ℝ := sigmaConst (5 / 3) * layerConst c

theorem i2Const_pos {c : ℝ} (hc : 0 < c) : 0 < i2Const c :=
  mul_pos (sigmaConst_pos (by norm_num)) (layerConst_pos hc)

/-- The iterated scalar integral from Theorem 4.1. The slice at zero is discarded
only through an almost-everywhere equality. -/
theorem integral_iterated_le {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (Yv : ℝ) :
    Integrable (fun Y : ℝ => exp (-c * R * |Y - Yv|) *
      ∫ σ : ℝ, (Y ^ 2 + σ ^ 2) ^ (-5 / 6 : ℝ)) ∧
      (∫ Y : ℝ, exp (-c * R * |Y - Yv|) *
        ∫ σ : ℝ, (Y ^ 2 + σ ^ 2) ^ (-5 / 6 : ℝ)) ≤ i2Const c * R ^ (-1 / 3 : ℝ) := by
  have heq : (fun Y : ℝ => exp (-c * R * |Y - Yv|) *
      ∫ σ : ℝ, (Y ^ 2 + σ ^ 2) ^ (-5 / 6 : ℝ)) =ᵐ[volume]
      fun Y : ℝ => sigmaConst (5 / 3) * (exp (-c * R * |Y - Yv|) * |Y| ^ (-2 / 3 : ℝ)) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with Y hY
    rw [(integral_sigma_five_thirds hY).2, mul_left_comm]
  obtain ⟨hi, hb⟩ := integral_layer_le hc hR Yv
  refine ⟨(hi.const_mul _).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, i2Const, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (sigmaConst_pos (by norm_num)).le

/-- Joint integrability on the plane and the corresponding bound. -/
theorem integral_prod_le {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (Yv : ℝ) :
    Integrable (fun z : ℝ × ℝ =>
      exp (-c * R * |z.1 - Yv|) * (z.1 ^ 2 + z.2 ^ 2) ^ (-5 / 6 : ℝ)) ∧
      (∫ z : ℝ × ℝ, exp (-c * R * |z.1 - Yv|) *
        (z.1 ^ 2 + z.2 ^ 2) ^ (-5 / 6 : ℝ)) ≤ i2Const c * R ^ (-1 / 3 : ℝ) := by
  obtain ⟨hi, hb⟩ := integral_iterated_le hc hR Yv
  let f := fun z : ℝ × ℝ =>
    exp (-c * R * |z.1 - Yv|) * (z.1 ^ 2 + z.2 ^ 2) ^ (-5 / 6 : ℝ)
  have hf : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff (by unfold f; fun_prop)).2 ⟨?_, ?_⟩
    · filter_upwards [volume.ae_ne (0 : ℝ)] with Y hY
      exact (integral_sigma_five_thirds hY).1.const_mul (exp (-c * R * |Y - Yv|))
    · have hnn : ∀ z, ‖f z‖ = f z := by
        intro z
        rw [Real.norm_eq_abs, abs_of_nonneg (by unfold f; positivity)]
      simp_rw [hnn]
      unfold f
      simp_rw [integral_const_mul]
      exact hi
  refine ⟨hf, ?_⟩
  change (∫ z, f z ∂volume.prod volume) ≤ _
  rw [integral_prod f hf]
  unfold f
  simp_rw [integral_const_mul]
  exact hb

/-- With the Jacobian factors restored, in the reciprocal notation of the paper.
Here K denotes the positive magnitude of the wave vector. -/
theorem i2_scalar_le {c R K : ℝ} (hc : 0 < c) (hR : 0 < R) (hK : 0 < K) (Yv : ℝ) :
    R / K * (∫ Y : ℝ, exp (-c * R * |Y - Yv|) *
      ∫ σ : ℝ, 1 / (Y ^ 2 + σ ^ 2) ^ (5 / 6 : ℝ)) ≤
        i2Const c / K * R ^ (2 / 3 : ℝ) := by
  have h := (integral_iterated_le hc hR Yv).2
  have heq (x : ℝ) (hx : 0 ≤ x) : 1 / x ^ (5 / 6 : ℝ) = x ^ (-5 / 6 : ℝ) := by
    rw [one_div, ← Real.rpow_neg hx, neg_div]
  simp_rw [heq _ (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply (mul_le_mul_of_nonneg_left h (div_nonneg hR.le hK.le)).trans_eq
  rw [show (2 / 3 : ℝ) = -1 / 3 + 1 by norm_num, Real.rpow_add_one hR.ne']
  ring

/-- Translate both coordinates and dilate the second. This version includes the
integrability needed before applying Fubini to the transformed integrand. -/
theorem integral_prod_affine {f : ℝ × ℝ → ℝ} (hm : Measurable f) (hi : Integrable f)
    {K : ℝ} (hK : K ≠ 0) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => f (z.1 - a, K * (z.2 - b))) ∧
      (∫ z : ℝ × ℝ, f (z.1 - a, K * (z.2 - b))) = |K|⁻¹ * ∫ z, f z := by
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  let g := fun z : ℝ × ℝ => f (z.1, K * z.2)
  have hg : Integrable g (volume.prod volume) := by
    have hgm : Measurable g := hm.comp (measurable_fst.prodMk (measurable_snd.const_mul K))
    refine (integrable_prod_iff hgm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hi.prod_right_ae] with x hx
      exact hx.comp_mul_left' hK
    · have hnorm (x : ℝ) : (∫ t, ‖g (x, t)‖) = |K|⁻¹ * ∫ t, ‖f (x, t)‖ := by
        simpa only [abs_inv, smul_eq_mul] using
          Measure.integral_comp_mul_left (fun t => ‖f (x, t)‖) K
      simp_rw [hnorm]
      exact hi.integral_norm_prod_left.const_mul _
  refine ⟨hg.comp_sub_right (a, b), ?_⟩
  change (∫ z, g (z - (a, b)) ∂volume.prod volume) = |K|⁻¹ * ∫ z, f z ∂volume.prod volume
  rw [integral_sub_right_eq_self, integral_prod g hg, integral_prod f hi,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simpa only [abs_inv, smul_eq_mul] using Measure.integral_comp_mul_left (fun t => f (x, t)) K

/-- Scalar majorant in the original variables (ν, w₁), with arbitrary offsets a and b.
The first coordinate of the center is V = ν(v), and K is the wave number magnitude. -/
theorem i2_affine_le {c R K : ℝ} (hc : 0 < c) (hR : 0 < R) (hK : 0 < K) (a b V : ℝ) :
    Integrable (fun z : ℝ × ℝ => R * exp (-c * R * |z.1 - V|) /
      ((z.1 - a) ^ 2 + (K * (z.2 - b)) ^ 2) ^ (5 / 6 : ℝ)) ∧
      (∫ z : ℝ × ℝ, R * exp (-c * R * |z.1 - V|) /
        ((z.1 - a) ^ 2 + (K * (z.2 - b)) ^ 2) ^ (5 / 6 : ℝ)) ≤
          i2Const c / K * R ^ (2 / 3 : ℝ) := by
  let f := fun z : ℝ × ℝ =>
    exp (-c * R * |z.1 - (V - a)|) * (z.1 ^ 2 + z.2 ^ 2) ^ (-5 / 6 : ℝ)
  obtain ⟨hi, hb⟩ := integral_prod_le hc hR (V - a)
  obtain ⟨hgi, hge⟩ := integral_prod_affine (f := f) (by unfold f; fun_prop) hi hK.ne' a b
  have heq : (fun z : ℝ × ℝ => R * exp (-c * R * |z.1 - V|) /
      ((z.1 - a) ^ 2 + (K * (z.2 - b)) ^ 2) ^ (5 / 6 : ℝ)) =
      fun z : ℝ × ℝ => R * f (z.1 - a, K * (z.2 - b)) := by
    funext z
    dsimp only [f]
    rw [show z.1 - a - (V - a) = z.1 - V by ring, div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), neg_div, mul_assoc]
  rw [heq]
  refine ⟨hgi.const_mul R, ?_⟩
  rw [integral_const_mul, hge, abs_of_pos hK, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hR.le (inv_nonneg.mpr hK.le))).trans_eq
  rw [show (2 / 3 : ℝ) = -1 / 3 + 1 by norm_num, Real.rpow_add_one hR.ne']
  ring

/-- Nonnegative iterated form for Tonelli and pointwise majorization, without first
needing integrability of the quantity to be estimated. -/
theorem lintegral_i2_affine_le {c R K : ℝ} (hc : 0 < c) (hR : 0 < R) (hK : 0 < K)
    (a b V : ℝ) :
    (∫⁻ ν : ℝ, ∫⁻ w : ℝ, ENNReal.ofReal (R * exp (-c * R * |ν - V|) /
      ((ν - a) ^ 2 + (K * (w - b)) ^ 2) ^ (5 / 6 : ℝ))) ≤
        ENNReal.ofReal (i2Const c / K * R ^ (2 / 3 : ℝ)) := by
  obtain ⟨hi, hb⟩ := i2_affine_le hc hR hK a b V
  rw [lintegral_lintegral (by unfold Function.uncurry; fun_prop)]
  apply le_trans _ (ENNReal.ofReal_le_ofReal hb)
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by positivity)).symm.le

end

end ExactFluid.Layer
