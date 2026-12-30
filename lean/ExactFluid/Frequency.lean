-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib
public import ExactFluid.Kinetic
public import ExactFluid.ShellMean
public import ExactFluid.ShellSlope

@[expose] public section

noncomputable section
namespace ExactFluid.Frequency

/-! # The collision frequency of the unit Maxwellian

Section 4.
The shell formula is also used for negative radius so that differentiating
at the origin gives an ordinary two-sided derivative.

* `integral_axial` and `integral_spherical` prove the geometric reductions.
* `collision_frequency_slope` is the existential statement. The witnesses
  are `ν`, `ν'`, `lo` and `hi`. `M_eq` identifies the normalization.
* `bracket_bounds` gives the consequent estimate in the velocity variable.
-/

open MeasureTheory Set Filter Topology Real ShellSlope
open scoped RealInnerProductSpace NNReal ENNReal

def gaussian (t : ℝ) : ℝ := (2 * π) ^ (-(3 / 2 : ℝ)) * exp (-t^2 / 2)

def M (v : Velocity) : ℝ := gaussian ‖v‖

theorem M_eq : M = unitMaxwell.value := by
  funext v
  simp [M, gaussian, unitMaxwell, Maxwell.value, Real.rpow_neg (by positivity : 0 ≤ 2 * π)]

def weight (t : ℝ) := 4 * π * t^2 * gaussian t

lemma gaussian_pos (t : ℝ) : 0 < gaussian t := by
  unfold gaussian
  positivity

lemma weight_pos {t : ℝ} (ht : 0 < t) : 0 < weight t := by
  unfold weight
  have := gaussian_pos t
  positivity

lemma continuous_gaussian : Continuous gaussian := by
  unfold gaussian
  fun_prop

lemma continuous_weight : Continuous weight := by
  unfold weight
  exact (by fun_prop : Continuous fun t : ℝ => 4 * π * t^2).mul continuous_gaussian

lemma integrable_moment (n : ℕ) :
    IntegrableOn (fun t : ℝ => t^n * gaussian t) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1:ℝ) < (n:ℝ))
  have h' := h.const_mul ((2 * π) ^ (-(3/2 : ℝ)))
  apply Integrable.congr h'
  filter_upwards with t
  rw [Real.rpow_natCast, show -(1/2:ℝ) * t^2 = -t^2 / 2 by ring]
  unfold gaussian
  ring

lemma integrable_weight : IntegrableOn weight (Ioi 0) := by
  apply Integrable.congr ((integrable_moment 2).const_mul (4 * π))
  filter_upwards with t
  unfold weight
  ring

lemma integrable_weight_linear (a : ℝ) :
    IntegrableOn (fun t => weight t * (a + t)) (Ioi 0) := by
  apply Integrable.congr ((integrable_weight.mul_const a).add
    ((integrable_moment 3).const_mul (4 * π)))
  filter_upwards with t
  rw [Pi.add_apply]
  unfold weight
  ring

def lower (t : ℝ) := weight t * (2 / (3 * (1 + t)))
def upper (t : ℝ) := weight t * (1 + 1 / t)

lemma integrable_upper : IntegrableOn upper (Ioi 0) := by
  apply Integrable.congr (integrable_weight.add ((integrable_moment 1).const_mul (4 * π)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [Pi.add_apply]
  unfold upper weight
  field_simp

lemma integrable_lower : IntegrableOn lower (Ioi 0) := by
  apply Integrable.mono' integrable_weight
  · unfold lower
    exact (continuous_weight.measurable.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hp := weight_pos ht0
  unfold lower
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hp.le ((div_le_one (by positivity)).mpr (by linarith))

lemma integral_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hp : ∀ t > 0, 0 < f t) : 0 < ∫ t in Ioi 0, f t := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hp t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hf]
  apply lt_of_lt_of_le (show 0 < volume (Ioi (0 : ℝ)) by simp)
  exact measure_mono fun t ht => ⟨(hp t ht).ne', ht⟩

def lo := ∫ t in Ioi 0, lower t
def hi := ∫ t in Ioi 0, upper t

theorem lo_pos : 0 < lo := by
  apply integral_pos integrable_lower
  intro t ht
  unfold lower
  have := weight_pos ht
  positivity

theorem hi_pos : 0 < hi := by
  apply integral_pos integrable_upper
  intro t ht
  unfold upper
  have := weight_pos ht
  positivity

lemma measurable_shell (r : ℝ) : Measurable (shell r) := by
  unfold shell
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)

lemma measurable_slope (r : ℝ) : Measurable (slope r) := by
  unfold ShellSlope.slope
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop)

/-- A bound also valid on the polynomial extension to negative radii. -/
lemma shell_bound (r : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖shell r t‖ ≤ |r| + t + (1 + 1 / t) * r^2 := by
  unfold shell
  split
  · rw [Real.norm_of_nonneg (by positivity)]
    have h : r^2 / (3*t) ≤ (1/t)*r^2 := by
      field_simp
      nlinarith [sq_nonneg r]
    linarith [sq_nonneg r, abs_nonneg r]
  · next h =>
    have hr := ht.trans (not_le.mp h)
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hr]
    have hs : t^2 / (3*r) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left (not_le.mp h) ht]
    linarith [show 0 ≤ (1 + 1 / t) * r^2 by positivity]

lemma integrable_shell (r : ℝ) :
    IntegrableOn (fun t => weight t * shell r t) (Ioi 0) := by
  apply Integrable.mono' ((integrable_weight_linear |r|).add (integrable_upper.mul_const (r^2)))
    (continuous_weight.measurable.mul (measurable_shell r)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp := weight_pos (show 0 < t from ht)
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [norm_mul, Real.norm_of_nonneg hp.le]
  unfold upper
  convert mul_le_mul_of_nonneg_left (shell_bound r ht) hp.le using 1
  ring

lemma slope_bound {x t a : ℝ} (ht : 0 < t) (hx : |x| < a) :
    ‖slope x t‖ ≤ (1 + 1 / t) * (a + 1) := by
  have ha := (abs_nonneg x).trans_lt hx
  unfold ShellSlope.slope
  split
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_pos (by positivity : (0:ℝ) < 3*t)]
    field_simp
    nlinarith [mul_pos ha ht, abs_nonneg x]
  · next h =>
    have hxt := not_le.mp h
    have hx0 := ht.trans hxt
    have hfrac : t^2 / (3*x^2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [(sq_le_sq₀ ht.le hx0.le).mpr hxt.le]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hfrac)]
    linarith [show 0 ≤ t^2 / (3*x^2) by positivity, show 0 < (1/t)*(a+1) by positivity]

def ν (r : ℝ) := ∫ t in Ioi (0 : ℝ), weight t * shell r t
def ν' (r : ℝ) := ∫ t in Ioi (0 : ℝ), weight t * slope r t

/-- The local majorant is a constant times `weight t * (1 + 1/t)`.
In particular no one-sided differentiation is needed at zero. -/
theorem derivative (r : ℝ) :
    IntegrableOn (fun t => weight t * slope r t) (Ioi 0) ∧ HasDerivAt ν (ν' r) r := by
  let a := |r| + 1
  have hr : |r| < a := lt_add_one _
  have hs : Ioo (-a) a ∈ 𝓝 r := Ioo_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => weight t * shell x t) (F' := fun x t => weight t * slope x t)
    hs (Eventually.of_forall fun x =>
      (continuous_weight.measurable.mul (measurable_shell x)).aestronglyMeasurable)
    (integrable_shell r)
    (continuous_weight.measurable.mul (measurable_slope r)).aestronglyMeasurable
    ?_ (integrable_upper.mul_const (a + 1)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x hx
    have hp := weight_pos (show 0 < t from ht)
    rw [norm_mul, Real.norm_of_nonneg hp.le, upper, mul_assoc]
    exact mul_le_mul_of_nonneg_left (slope_bound ht (abs_lt.mpr hx)) hp.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x _
    exact (shell_deriv (r := x) ht).const_mul (weight t)

theorem bounds {r : ℝ} (hr : 0 ≤ r) :
    lo * (r / √(1 + r^2)) ≤ ν' r ∧ ν' r ≤ hi * (r / √(1 + r^2)) := by
  let q := r / √(1 + r^2)
  have hd := (derivative r).1
  unfold lo hi ν'
  rw [← integral_mul_const, ← integral_mul_const]
  constructor
  · apply integral_mono_ae (integrable_lower.mul_const q) hd
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [lower, mul_assoc]
    exact mul_le_mul_of_nonneg_left (slope_bounds hr ht).1 (weight_pos ht).le
  · apply integral_mono_ae hd (integrable_upper.mul_const q)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [upper, mul_assoc]
    exact mul_le_mul_of_nonneg_left (slope_bounds hr ht).2 (weight_pos ht).le

section Geometry

/-- For fixed axial coordinate x, convert between the perpendicular
radius ρ and the Euclidean radius t. The change of variables is made
on the open ray, excluding the singular endpoint. -/
def radius (x ρ : ℝ) := √(x^2 + ρ^2)
def perp (x t : ℝ) := √(t^2 - x^2)

lemma perp_pos {x t : ℝ} (ht : |x| < t) : 0 < perp x t := by
  apply Real.sqrt_pos.mpr
  rw [sub_pos, ← sq_abs x]
  exact (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg x).trans ht.le)).mpr ht

lemma radius_perp {x t : ℝ} (ht : |x| < t) : radius x (perp x t) = t := by
  have hp : 0 < t^2 - x^2 := Real.sqrt_pos.mp (perp_pos ht)
  rw [radius, perp, Real.sq_sqrt hp.le, add_sub_cancel, Real.sqrt_sq ((abs_nonneg _).trans ht.le)]

lemma perp_image (x : ℝ) : perp x '' Ioi |x| = Ioi 0 := by
  ext ρ
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact perp_pos ht
  · intro hρ
    have h : 0 < ρ := hρ
    have he : (radius x ρ)^2 = x^2 + ρ^2 := Real.sq_sqrt (by positivity)
    refine ⟨radius x ρ, ?_, ?_⟩
    · apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [sq_abs, Real.sq_sqrt (by positivity)]
      exact lt_add_of_pos_right _ (sq_pos_of_pos h)
    · rw [perp, he, add_sub_cancel_left, Real.sqrt_sq h.le]

lemma perp_inj (x : ℝ) : InjOn (perp x) (Ioi |x|) := by
  intro s hs t ht h
  exact (radius_perp hs).symm.trans ((congrArg (radius x) h).trans (radius_perp ht))

lemma perp_deriv (x : ℝ) (t : ℝ) (ht : t ∈ Ioi |x|) :
    HasDerivWithinAt (perp x) (t / perp x t) (Ioi |x|) t := by
  have hp : 0 < t^2 - x^2 := Real.sqrt_pos.mp (perp_pos ht)
  have h := (((hasDerivAt_id' t).pow 2).sub_const (x^2)).sqrt hp.ne'
  apply HasDerivAt.hasDerivWithinAt
  convert h using 1
  · rfl
  · norm_num [perp, Pi.pow_apply]
    ring

lemma perp_jacobian (x : ℝ) (f : ℝ → ℝ) (t : ℝ) (ht : t ∈ Ioi |x|) :
    |t / perp x t| • (perp x t * f (radius x (perp x t))) = t * f t := by
  have h := perp_pos ht
  have ht' := (abs_nonneg x).trans_lt (show |x| < t from ht)
  rw [radius_perp ht, abs_of_pos (by positivity), smul_eq_mul]
  field_simp

/-- Integrate out the two coordinates perpendicular to a fixed axis. -/
theorem integral_plane (x : ℝ) (f : ℝ → ℝ) :
    (∫ z : ℂ, f (radius x ‖z‖)) = 2 * π * ∫ t in Ioi |x|, t * f t := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (perp_deriv x) (perp_inj x) (fun ρ => ρ * f (radius x ρ))
  rw [perp_image] at h
  have hπ : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [Measure.real, Complex.volume_ball]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (fun ρ => f (radius x ρ)),
    Complex.finrank_real_complex, hπ]
  simp only [show (2:ℕ) - 1 = 1 by decide, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h, ← mul_assoc]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (perp_jacobian x f)

theorem integrable_plane_iff (x : ℝ) (f : ℝ → ℝ) :
    Integrable (fun z : ℂ => f (radius x ‖z‖)) ↔
      IntegrableOn (fun t => t * f t) (Ioi |x|) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (perp_deriv x) (perp_inj x) (fun ρ => ρ * f (radius x ρ))
  rw [perp_image] at h
  rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := fun ρ => f (radius x ρ)),
    Complex.finrank_real_complex]
  simp only [show (2:ℕ) - 1 = 1 by decide, pow_one, smul_eq_mul]
  rw [h]
  exact integrable_congr (ae_restrict_of_forall_mem measurableSet_Ioi (perp_jacobian x f))

/-- The Jacobian in axial and radial coordinates, extended by zero
off the region `|x| < t`. -/
def strip (F : ℝ → ℝ → ℝ) (x t : ℝ) :=
  (Ioi |x|).indicator (fun s => s * F x s) t

lemma strip_norm_integral (F : ℝ → ℝ → ℝ) (x : ℝ) :
    (2 * π)⁻¹ * (∫ z : ℂ, ‖F x (radius x ‖z‖)‖) = ∫ t, ‖strip F x t‖ := by
  rw [integral_plane x (fun t => ‖F x t‖), inv_mul_cancel_left₀ (by positivity : 2 * π ≠ 0)]
  simp only [strip, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change t * ‖F x t‖ = ‖t * F x t‖
  rw [norm_mul, Real.norm_of_nonneg ((abs_nonneg x).trans (le_of_lt ht))]

lemma integrable_strip {F : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry F))
    (hF : Integrable (fun p : ℝ × ℂ => F p.1 (radius p.1 ‖p.2‖)) (volume.prod volume)) :
    Integrable (Function.uncurry (strip F)) (volume.prod volume) := by
  have hmeas : Measurable (Function.uncurry (strip F)) := by
    exact (measurable_snd.mul hm).indicator
      (measurableSet_lt measurable_fst.abs measurable_snd)
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hF.prod_right_ae] with x hx
    exact (integrable_plane_iff x (F x) |>.mp hx).integrable_indicator measurableSet_Ioi
  · apply Integrable.congr (hF.integral_norm_prod_left.const_mul (2 * π)⁻¹)
    exact Eventually.of_forall (strip_norm_integral F)

lemma strip_integral (F : ℝ → ℝ → ℝ) (t : ℝ) :
    (∫ x, strip F x t) = (Ioi (0 : ℝ)).indicator
      (fun s => s * ∫ x in -s..s, F x s) t := by
  by_cases ht : 0 < t
  · have he : (fun x => strip F x t) = (Ioo (-t) t).indicator (fun x => t * F x t) := by
      funext x
      by_cases hx : |x| < t
      · rw [strip, indicator_of_mem (show t ∈ Ioi |x| from hx),
          indicator_of_mem (show x ∈ Ioo (-t) t from abs_lt.mp hx)]
      · rw [strip, indicator_of_notMem (show t ∉ Ioi |x| from hx),
          indicator_of_notMem (show x ∉ Ioo (-t) t from fun h => hx (abs_lt.mpr h))]
    rw [he, integral_indicator measurableSet_Ioo, indicator_of_mem (show t ∈ Ioi 0 from ht),
      intervalIntegral.integral_of_le (by linarith : -t ≤ t), integral_Ioc_eq_integral_Ioo,
      integral_const_mul]
  · have he (x : ℝ) : strip F x t = 0 :=
      indicator_of_notMem (show t ∉ Ioi |x| from not_lt.mpr ((le_of_not_gt ht).trans
        (abs_nonneg x))) _
    simp only [he, integral_zero, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]

/-- Fubini in an axial coordinate and a perpendicular plane, followed by
the change from perpendicular radius to full radius. -/
theorem integral_axial_prod (F : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hF : Integrable (fun p : ℝ × ℂ => F p.1 (radius p.1 ‖p.2‖)) (volume.prod volume)) :
    (∫ p : ℝ × ℂ, F p.1 (radius p.1 ‖p.2‖)) =
      2 * π * ∫ t in Ioi (0 : ℝ), t * ∫ x in -t..t, F x t := by
  rw [Measure.volume_eq_prod, integral_prod _ hF]
  have he (x : ℝ) : (∫ z : ℂ, F x (radius x ‖z‖)) = 2 * π * ∫ t, strip F x t := by
    rw [integral_plane x (F x)]
    simp only [strip, integral_indicator measurableSet_Ioi]
  simp only [he]
  rw [integral_const_mul, integral_integral_swap (integrable_strip hm hF)]
  simp only [strip_integral, integral_indicator measurableSet_Ioi]

/-- An orthonormal choice of axis can point along any prescribed v,
including v = 0. -/
abbrev Frame := WithLp 2 (ℝ × ℂ)

lemma frame_rank : Module.finrank ℝ Frame = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, Complex.finrank_real_complex]

lemma aligned (v : Velocity) :
    ∃ e : Frame ≃ₗᵢ[ℝ] Velocity, e (WithLp.toLp 2 (‖v‖, 0)) = v := by
  let e : Frame ≃ₗᵢ[ℝ] Velocity := by
    unfold Velocity
    rw [← frame_rank]
    exact (stdOrthonormalBasis ℝ Frame).repr
  let a := WithLp.toLp 2 (‖v‖, (0 : ℂ))
  have h : ‖e a‖ = ‖v‖ := by
    rw [e.norm_map, WithLp.prod_norm_eq_of_L2]
    simp [a]
  exact ⟨e.trans (Submodule.reflection (ℝ ∙ (e a - v))ᗮ), Submodule.reflection_sub h⟩

/-- Axial volume formula. For a unit vector v, x is the ordinary signed
coordinate on the axis. The formula also includes the degenerate v = 0. -/
theorem integral_axial (v : Velocity) (F : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F))
    (hi : Integrable (fun w : Velocity => F ⟪v, w⟫ ‖w‖)) :
    (∫ w : Velocity, F ⟪v, w⟫ ‖w‖) =
      2 * π * ∫ t in Ioi (0 : ℝ), t * ∫ x in -t..t, F (‖v‖ * x) t := by
  obtain ⟨e, he⟩ := aligned v
  let A := (MeasurableEquiv.toLp 2 (ℝ × ℂ)).trans e.toMeasurableEquiv
  have hA : MeasurePreserving A volume volume :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℂ)
  have hn (p : ℝ × ℂ) : ‖A p‖ = radius p.1 ‖p.2‖ := by
    change ‖e (WithLp.toLp 2 p)‖ = _
    rw [e.norm_map, WithLp.prod_norm_eq_of_L2]
    simp [radius, Real.norm_eq_abs]
  have hx (p : ℝ × ℂ) : ⟪v, A p⟫ = ‖v‖ * p.1 := by
    change ⟪v, e (WithLp.toLp 2 p)⟫ = _
    conv_lhs => lhs; rw [← he]
    rw [e.inner_map_map, WithLp.prod_inner_apply]
    simp [mul_comm]
  let G (x t : ℝ) := F (‖v‖ * x) t
  have hg : Measurable (Function.uncurry G) :=
    hm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  have hgi : Integrable (fun p : ℝ × ℂ => G p.1 (radius p.1 ‖p.2‖)) (volume.prod volume) := by
    have h := (hA.integrable_comp_emb A.measurableEmbedding).mpr hi
    simpa only [Function.comp_def, hn, hx, G, Measure.volume_eq_prod] using h
  rw [← hA.integral_comp' (fun w : Velocity => F ⟪v, w⟫ ‖w‖)]
  simp only [hn, hx]
  exact integral_axial_prod G hg hgi

/-- The three-dimensional spherical integration formula in terms of
the cosine of the angle with v. -/
theorem integral_spherical (v : Velocity) (F : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F))
    (hi : Integrable (fun w : Velocity => F ⟪v, w⟫ ‖w‖)) :
    (∫ w : Velocity, F ⟪v, w⟫ ‖w‖) =
      2 * π * ∫ t in Ioi (0 : ℝ), t^2 * ∫ x in (-1 : ℝ)..1, F (‖v‖ * (t*x)) t := by
  rw [integral_axial v F hm hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun x => F (‖v‖ * x) t) t
  rw [smul_eq_mul, mul_neg_one, mul_one] at h
  dsimp only
  rw [← h, sq, mul_assoc]

end Geometry

/-- Absolute integrability of the collision frequency integrand. -/
theorem integrable_collision (v : Velocity) :
    Integrable (fun w : Velocity => ‖v - w‖ * M w) := by
  have h : Integrable (fun w : Velocity => (‖v‖ + ‖w‖) * gaussian ‖w‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Velocity)
      (f := fun t => (‖v‖ + t) * gaussian t)]
    simp only [Velocity, finrank_euclideanSpace_fin, show (3:ℕ) - 1 = 2 by decide, smul_eq_mul]
    apply Integrable.congr (((integrable_moment 2).const_mul ‖v‖).add (integrable_moment 3))
    filter_upwards with t
    rw [Pi.add_apply]
    ring
  have hM : Continuous M := continuous_gaussian.comp continuous_norm
  apply Integrable.mono' h ((continuous_const.sub continuous_id).norm.mul hM).aestronglyMeasurable
  filter_upwards with w
  change ‖‖v - w‖ * gaussian ‖w‖‖ ≤ (‖v‖ + ‖w‖) * gaussian ‖w‖
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (gaussian_pos _).le)]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (gaussian_pos _).le

/-- On a sphere, distance is a function of the inner product and the
two radii. Integrating in the cosine gives twice the shell mean. -/
theorem collisionRate_eq (v : Velocity) : collisionRate M v = ν ‖v‖ := by
  let F (x t : ℝ) := √(‖v‖^2 + t^2 - 2*x) * gaussian t
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F
    exact (by fun_prop : Measurable (fun p : ℝ × ℝ => √(‖v‖^2 + p.2^2 - 2*p.1))).mul
      (continuous_gaussian.measurable.comp measurable_snd)
  have he : (fun w : Velocity => F ⟪v, w⟫ ‖w‖) = fun w => ‖v - w‖ * M w := by
    funext w
    unfold F M
    rw [show ‖v‖^2 + ‖w‖^2 - 2 * ⟪v, w⟫ = ‖v - w‖^2 by rw [norm_sub_sq_real]; ring,
      Real.sqrt_sq (norm_nonneg _)]
  have hi : Integrable (fun w : Velocity => F ⟪v, w⟫ ‖w‖) := he.symm ▸ integrable_collision v
  unfold collisionRate ν
  rw [← he, integral_spherical v F hm hi, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ha : (∫ x in (-1:ℝ)..1, F (‖v‖ * (t*x)) t) = 2 * shell ‖v‖ t * gaussian t := by
    unfold F
    simp_rw [show ∀ x : ℝ, 2 * (‖v‖ * (t*x)) = 2 * ‖v‖ * t * x from fun x => by ring]
    rw [intervalIntegral.integral_mul_const, ShellMean.spherical_distance _ _ (norm_nonneg _) ht]
    rfl
  dsimp only
  rw [ha, weight]
  ring

/-- Section 4, equation (nuprime), for the normalized Maxwellian.
Both the radial representation and the slope constants are constructed. -/
theorem collision_frequency_slope :
    ∃ ν ν' : ℝ → ℝ, (∀ v : Velocity, collisionRate M v = ν ‖v‖) ∧
      ∃ lo > (0 : ℝ), ∃ hi > (0 : ℝ),
        (∀ r ≥ 0, HasDerivAt ν (ν' r) r) ∧
        (∀ r ≥ 0, lo * (r / Real.sqrt (1 + r^2)) ≤ ν' r) ∧
        (∀ r ≥ 0, ν' r ≤ hi * (r / Real.sqrt (1 + r^2))) :=
  ⟨ν, ν', collisionRate_eq, lo, lo_pos, hi, hi_pos, fun r _ => (derivative r).2,
    fun _ hr => (bounds hr).1, fun _ hr => (bounds hr).2⟩

/-- The signed comparison implies the bracket estimate used following
(nuprime), as well as strict radial monotonicity. -/
theorem ordered_bounds {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    lo * (√(1 + s^2) - √(1 + r^2)) ≤ ν s - ν r ∧
    ν s - ν r ≤ hi * (√(1 + s^2) - √(1 + r^2)) := by
  let b (x : ℝ) := √(1 + x^2)
  let b' (x : ℝ) := x / √(1 + x^2)
  have db (x : ℝ) : HasDerivAt b (b' x) x := by
    have h := (((hasDerivAt_id' x).pow 2).const_add 1).sqrt
      (by simp only [Pi.pow_apply]; positivity)
    convert h using 1
    norm_num [b', Pi.pow_apply]
    ring
  have grow {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
      (hf' : ∀ x ≥ 0, 0 ≤ f' x) : f r ≤ f s := by
    have hmon : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := f') (convex_Ici _) (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => hf' x (interior_subset hx))
    exact hmon hr (hr.trans hrs) hrs
  have h₁ : ν r - lo * b r ≤ ν s - lo * b s :=
    grow (f := fun x => ν x - lo * b x) (f' := fun x => ν' x - lo * b' x)
      (fun x => (derivative x).2.sub ((db x).const_mul lo))
      (fun _ hx => sub_nonneg.mpr (bounds hx).1)
  have h₂ : hi * b r - ν r ≤ hi * b s - ν s :=
    grow (f := fun x => hi * b x - ν x) (f' := fun x => hi * b' x - ν' x)
      (fun x => ((db x).const_mul hi).sub (derivative x).2)
      (fun _ hx => sub_nonneg.mpr (bounds hx).2)
  unfold b at h₁ h₂
  constructor <;> linarith

theorem strictMonoOn_ν : StrictMonoOn ν (Ici 0) := by
  intro r hr s hs hrs
  have h : √(1 + r^2) < √(1 + s^2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact add_lt_add_right ((sq_lt_sq₀ hr hs).mpr hrs) _
  exact sub_pos.mp ((mul_pos lo_pos (sub_pos.mpr h)).trans_le (ordered_bounds hr hrs.le).1)

theorem bracket_bounds (v w : Velocity) :
    lo * |bracket v - bracket w| ≤ |collisionRate M v - collisionRate M w| ∧
    |collisionRate M v - collisionRate M w| ≤ hi * |bracket v - bracket w| := by
  have h (a b : Velocity) (hab : ‖a‖ ≤ ‖b‖) :
      lo * |bracket b - bracket a| ≤ |ν ‖b‖ - ν ‖a‖| ∧
      |ν ‖b‖ - ν ‖a‖| ≤ hi * |bracket b - bracket a| := by
    have hb : bracket a ≤ bracket b :=
      Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg a) hab 2) _)
    have hn := strictMonoOn_ν.monotoneOn (norm_nonneg a) (norm_nonneg b) hab
    rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (sub_nonneg.mpr hn)]
    exact ordered_bounds (norm_nonneg _) hab
  rw [collisionRate_eq, collisionRate_eq]
  rcases le_total ‖w‖ ‖v‖ with hle | hle
  · exact h w v hle
  · rw [abs_sub_comm (bracket v), abs_sub_comm (ν ‖v‖)]
    exact h v w hle

end ExactFluid.Frequency
end
