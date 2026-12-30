-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Physical
public import ExactFluid.PolyFlow

@[expose] public section

noncomputable section
namespace ExactFluid.PolyPhysical
open MeasureTheory Filter Set HighFrequency
open ExactFluid.Physical
open scoped ENNReal RealInnerProductSpace

/-! # Remark 4.2 in physical variables

The physical functions below are densities before conjugation. The velocity
map acts directly on measurable representatives. No Gaussian L² hypothesis
is used to transport the eigenvalue equation or the mild equation.

* `normalize_eigen` and `transport_mild` give the two coordinate formulas.
* `action_integrable` gives absolute convergence on the physical polynomial class.
* `eigen_graph` gives the Gaussian graph membership after bootstrapping.
* `polynomial_no_closure` combines eigenfunction and ambient invariant-space
  exclusion at a single cutoff. `polynomial_flow_exclusion` and
  `polynomial_no_invariant` give the restricted-flow variants.
-/

variable (m : Maxwell)

theorem root_ne (v : Velocity) : root m v ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne'

theorem root_continuous : Continuous (root m) := by
  unfold root Maxwell.value
  fun_prop

variable (R : Orthogonal)

/-- Spatial pullback and conjugation. Scalar normalization of the L² norm
is unnecessary for the polynomial problem. -/
def normalize (f : Velocity → ℂ) (v : Velocity) : ℂ :=
  (root m (coord m R v))⁻¹ * f (coord m R v)

theorem normalize_measurable {f : Velocity → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (normalize m R f) volume := by
  have hr : Measurable (fun v => (root m (coord m R v))⁻¹) :=
    ((root_continuous m).measurable.comp (coord_embedding m R).measurable).inv
  have hc : AEStronglyMeasurable (f ∘ coord m R) volume :=
    ⟨hf.mk f ∘ coord m R, hf.stronglyMeasurable_mk.comp_measurable
      (coord_embedding m R).measurable, comp_ae m R hf.ae_eq_mk⟩
  exact hr.aestronglyMeasurable.mul hc

theorem normalize_zero {f : Velocity → ℂ} (h : ∀ᵐ v, normalize m R f v = 0) :
    ∀ᵐ v, f v = 0 := by
  rw [ae_coord m R]
  filter_upwards [h] with v hv
  exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (root_ne m _))

theorem damping_coord (k : Velocity) (hR : ∀ v, inner ℝ k (R v) = ‖k‖ * v 0)
    (v : Velocity) :
    damping m k (coord m R v) =
      drift m k + ↑(scale m) * PolyFlow.damping (‖k‖ / m.mass) v := by
  unfold damping PolyFlow.damping drift
  rw [rate_coord, coord_transport m R k hR, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_mul]
  ring

theorem action_coord (A B : ℝ) (f : Velocity → ℂ) (v : Velocity) :
    (root m (coord m R v))⁻¹ * action m A B f (coord m R v) =
      ↑(scale m) * ∫ w, gradKernel A B v w * normalize m R f w := by
  unfold action
  rw [integral_coord m R, Complex.real_smul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  unfold kernel normalize
  rw [← mul_assoc (↑(scale m) : ℂ), ← kernel_coord m R]
  have hr := root_ne m (coord m R v)
  field_simp

theorem normalize_eigen (k : Velocity) (hR : ∀ v, inner ℝ k (R v) = ‖k‖ * v 0)
    {A B : ℝ} {z : ℂ} {f : Velocity → ℂ} (he : Eigen m k A B z f) :
    modeEquation (gradKernel A B) (fun v => UnitGas.ν ‖v‖) (‖k‖ / m.mass)
      ((z + drift m k) / scale m) (normalize m R f) := by
  unfold Eigen at he
  rw [ae_coord m R] at he
  have hs := Complex.ofReal_ne_zero.mpr (scale_pos m).ne'
  filter_upwards [he] with v hv
  apply mul_left_cancel₀ hs
  rw [← action_coord, ← hv, damping_coord m R k hR]
  unfold normalize PolyFlow.damping
  field_simp
  ring

/-! ## Polynomial weights and the Gaussian bootstrap -/

def weightFactor : ℝ := (speed m + 1 + ‖m.mean‖) / speed m

theorem weightFactor_pos : 0 < weightFactor m := by
  have hs := speed_pos m
  unfold weightFactor
  positivity

theorem bracket_coord (v : Velocity) :
    bracket v ≤ weightFactor m * bracket (coord m R v) := by
  have hs := speed_pos m
  have hb (x : Velocity) : 1 ≤ bracket x := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (by nlinarith)
  have hx (x : Velocity) : ‖x‖ ≤ bracket x :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  have hv : bracket v ≤ 1 + ‖v‖ := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [norm_nonneg v]
  have h := norm_sub_le (coord m R v) m.mean
  rw [coord_norm] at h
  unfold weightFactor
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith only [mul_le_mul_of_nonneg_left hv hs.le, h, hx (coord m R v),
    mul_le_mul_of_nonneg_left (hb (coord m R v)) (by positivity : 0 ≤ speed m + ‖m.mean‖)]

def densityFactor : ℝ := Real.sqrt (m.mass / speed m ^ 3)

theorem densityFactor_pos : 0 < densityFactor m := by
  have hs := speed_pos m
  have hρ := m.mass_pos
  unfold densityFactor
  positivity

theorem norm_root_coord (v : Velocity) :
    ‖root m (coord m R v)‖ = densityFactor m * Real.sqrt (ExactFluid.Frequency.M v) := by
  have hs := speed_pos m
  have hρ := m.mass_pos
  unfold root densityFactor
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), maxwell_coord,
    ExactFluid.Frequency.M_eq, Real.sqrt_mul (by positivity)]

theorem normalize_decay {q : ℝ} (hq : 0 ≤ q) {f : Velocity → ℂ} (hf : Decay q f) :
    polyClass q (normalize m R f) := by
  obtain ⟨hm, C, hC, hb⟩ := hf
  have hw := weightFactor_pos m
  have hd := densityFactor_pos m
  refine ⟨normalize_measurable m R hm, C * weightFactor m ^ q / densityFactor m,
    by positivity, ?_⟩
  rw [ae_coord m R] at hb
  filter_upwards [hb] with v hv
  have hp := Real.rpow_le_rpow (bracket_pos v).le (bracket_coord m R v) hq
  rw [Real.mul_rpow hw.le (bracket_pos _).le] at hp
  have h : bracket v ^ q * ‖f (coord m R v)‖ ≤ C * weightFactor m ^ q := by
    refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hm₀ : 0 < ExactFluid.Frequency.M v := ExactFluid.Frequency.gaussian_pos _
  have hb₀ := bracket_pos v
  unfold polynomialWeight normalize
  rw [norm_mul, norm_inv, norm_root_coord]
  field_simp
  rw [mul_comm]
  exact h

/-- Gaussian membership follows from the transported equation at any wave
number. The left side uses physical velocities. -/
theorem gaussian_lift (k : Velocity) {A B q : ℝ} (hq : 0 ≤ q)
    (rows : TailRows (gradKernel A B) q) {z : ℂ} {f : Velocity → ℂ}
    (hf : Decay q f) (he : Eigen m k A B z f) :
    MemLp (fun v => (root m v)⁻¹ * f v) 2 := by
  obtain ⟨R, _, hR⟩ := exists_aligned k
  rw [memLp_coord m R]
  exact HighFrequency.gaussian_lift rows _ _ (normalize_decay m R hq hf)
    (normalize_eigen m R k hR he)

theorem rate_measurable : Measurable (collisionRate m.value) := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  have he : collisionRate m.value =
      fun v => scale m * UnitGas.ν ‖(coord m R).symm v‖ := by
    funext v
    rw [← rate_coord m R, Homeomorph.apply_symm_apply]
  rw [he]
  exact measurable_const.mul
    (UnitGas.bounds.measurable.comp (coord m R).symm.continuous.measurable)

/-- Once the Gaussian lift is available, the unweighted action is absolutely
convergent at each velocity and agrees with the conjugated integral. -/
theorem conjugate_action {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {f : Velocity → ℂ} {u : Y₀} (hu : ⇑u =ᵐ[volume] fun v => (root m v)⁻¹ * f v)
    (v : Velocity) :
    Integrable (fun w => kernel m A B v w * f w) ∧
    action m A B f v = root m v * ∫ w, Physical.kernel m A B v w * u w := by
  have he : (fun w => kernel m A B v w * f w) =ᵐ[volume]
      fun w => root m v * (Physical.kernel m A B v w * u w) := by
    filter_upwards [hu] with w hw
    rw [hw]
    unfold kernel
    ring
  refine ⟨((Physical.kernel_integrable m hA.le hB.le v u).const_mul _).congr he.symm, ?_⟩
  rw [← integral_const_mul]
  exact integral_congr_ae he

/-- At every wave number the lifted eigenfunction belongs to the full
multiplication domain and satisfies the physical Hilbert-space equation. -/
theorem eigen_graph (k : Velocity) {A B q : ℝ} (hA : 0 < A) (hB : 0 < B) (hq : 0 ≤ q)
    (rows : TailRows (gradKernel A B) q) {z : ℂ} {f : Velocity → ℂ}
    (hf : Decay q f) (he : Eigen m k A B z f) :
    ∃ u : Y₀, (⇑u =ᵐ[volume] fun v => (root m v)⁻¹ * f v) ∧
      Physical.graph m k A B u (z • u) := by
  have hlift := gaussian_lift m k hq rows hf he
  let u : Y₀ := hlift.toLp _
  have hu : ⇑u =ᵐ[volume] fun v => (root m v)⁻¹ * f v := hlift.coeFn_toLp
  have hEq : ∀ᵐ v, damping m k v * u v =
      (∫ w, Physical.kernel m A B v w * u w) - z * u v := by
    filter_upwards [he, hu] with v hv hw
    rw [(conjugate_action m hA hB hu v).2] at hv
    rw [hw]
    have hr := root_ne m v
    field_simp
    linear_combination hv
  refine ⟨u, hu, ?_, ?_⟩
  · have hm : Measurable (fun v => (collisionRate m.value v : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (rate_measurable m)
    apply ((Physical.kernel_memLp m hA hB u).sub ((Lp.memLp u).const_mul z)).of_le
      (hm.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
    filter_upwards [hEq] with v hv
    rw [Pi.mul_apply, Pi.sub_apply, ← hv, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [damping] using Complex.abs_re_le_norm (damping m k v)
  · filter_upwards [Lp.coeFn_smul z u, hEq] with v hz hv
    rw [hz, Pi.smul_apply, smul_eq_mul]
    unfold damping at hv
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (eq_sub_iff_add_eq.mp hv)))

/-- Physical polynomial eigenfunction exclusion, uniform in the Maxwellian
and the polynomial exponent. -/
theorem polynomial_exclusion (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ z : ℂ, ∀ f : Velocity → ℂ, Decay q f → Eigen m k A B z f → ∀ᵐ v, f v = 0 := by
  obtain ⟨k₀, h₀, h⟩ := HighFrequency.polynomial_exclusion A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro m k hk q hq rows z f hf he
  obtain ⟨R, _, hR⟩ := exists_aligned k
  exact normalize_zero m R (h _ ((le_div_iff₀ m.mass_pos).mpr hk) q hq rows _ _
    (normalize_decay m R (by linarith) hf) (normalize_eigen m R k hR he))

/-! ## Absolute convergence on the physical polynomial class

This only needs a bound for each fixed output velocity, with no uniform
smallness at infinity. The normalized TailRows estimate is a separate input
to the exclusion argument. -/

section Convergence

open KernelGeometry
open ExactFluid.Frequency (M gaussian gaussian_pos)

theorem sqrt_ratio (v w : Velocity) :
    Real.sqrt (M w) / Real.sqrt (M v) = Real.exp ((‖v‖^2 - ‖w‖^2)/4) := by
  have hc : 0 < Real.sqrt ((2 * Real.pi) ^ (-(3/2:ℝ))) := by positivity
  unfold M gaussian
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    mul_div_mul_left _ _ hc.ne', ← Real.exp_half, ← Real.exp_half, ← Real.exp_sub]
  congr 1
  ring

/-- On the complement of the unit ball around v the singularity is absent.
The Maxwellian quotient cancels the potentially growing exponential. -/
theorem far_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (v w : Velocity) (hs : 1 ≤ sep v w) :
    ‖gradKernel A B v w‖ ≤
      (B + A * sep v w) * (Real.sqrt (M w) / Real.sqrt (M v)) := by
  have hs₀ : 0 < sep v w := by linarith
  have hdiff : axial v w * (2 * sep v w) = ‖w‖^2 - ‖v‖^2 :=
    div_mul_cancel₀ _ (by positivity)
  have h₁ : 1 / sep v w * Real.exp (-(sep v w ^ 2)/8 - axial v w ^ 2/2) ≤
      Real.exp ((‖v‖^2 - ‖w‖^2)/4) := by
    apply le_trans (mul_le_of_le_one_left (Real.exp_pos _).le (one_div_le_one_div_of_le
      zero_lt_one hs |>.trans (by norm_num)))
    apply Real.exp_le_exp.mpr
    linarith only [hdiff, sq_nonneg (sep v w - 2 * axial v w)]
  have h₂ : Real.exp (-(‖v‖^2 + ‖w‖^2)/4) ≤ Real.exp ((‖v‖^2 - ‖w‖^2)/4) := by
    apply Real.exp_le_exp.mpr
    linarith [sq_nonneg ‖v‖]
  unfold gradKernel
  rw [Complex.norm_real, Real.norm_eq_abs, sqrt_ratio, add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ B * (1 / sep v w *
      Real.exp (-(sep v w ^ 2)/8 - axial v w ^ 2/2))),
    abs_of_nonneg (by positivity : 0 ≤ A * (sep v w * Real.exp (-(‖v‖^2+‖w‖^2)/4))),
    ← mul_assoc A]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hB.le)
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem far_weight {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (q : ℝ) (v w : Velocity) (hs : 1 ≤ sep v w) :
    ‖gradKernel A B v w‖ * polynomialWeight q w ≤
      (B + A * (‖v‖ + 1)) / Real.sqrt (M v) * bracket w ^ (-(q-1)) := by
  have hb : 1 ≤ bracket w := by unfold bracket; exact Real.one_le_sqrt.mpr (by nlinarith)
  have hw : ‖w‖ ≤ bracket w :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  have he : B + A * sep v w ≤ (B + A * (‖v‖+1)) * bracket w := by
    have h : sep v w ≤ (‖v‖+1) * bracket w := by
      apply (norm_sub_le v w).trans
      linarith only [hw, mul_le_mul_of_nonneg_left hb (norm_nonneg v)]
    linarith only [mul_le_mul_of_nonneg_left h hA.le, mul_le_mul_of_nonneg_left hb hB.le]
  have hv₀ : 0 < Real.sqrt (M v) := Real.sqrt_pos.mpr (gaussian_pos _)
  have hw₀ : 0 < Real.sqrt (M w) := Real.sqrt_pos.mpr (gaussian_pos _)
  have hb₀ := bracket_pos w
  apply le_trans (mul_le_mul_of_nonneg_right (far_bound hA hB v w hs)
    (polynomialWeight_pos q w).le)
  unfold polynomialWeight
  rw [neg_sub, Real.rpow_sub hb₀, Real.rpow_one]
  field_simp
  exact he

theorem bracket_integrable {q : ℝ} (hq : 6 < q) :
    Integrable (fun w : Velocity => bracket w ^ (-(q-1))) := by
  have hd : (Module.finrank ℝ Velocity : ℝ) < q - 1 := by
    norm_num [Velocity]
    linarith
  have he (w : Velocity) : bracket w ^ (-(q-1)) = (1 + ‖w‖ ^ 2) ^ (-(q-1)/2) := by
    unfold bracket
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  simp_rw [he]
  exact integrable_rpow_neg_one_add_norm_sq (E := Velocity) (μ := volume) (r := q - 1) hd

theorem normalized_action_integrable {A B q : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hq : 6 < q) {u : Velocity → ℂ} (hu : polyClass q u) (v : Velocity) :
    Integrable (fun w => gradKernel A B v w * u w) := by
  obtain ⟨hm, C, hC, hU⟩ := hu
  obtain ⟨D, hD, hball⟩ := polynomial_on_ball q (‖v‖+1)
  obtain ⟨_, _, hK⟩ := Physical.grad_rows hA hB
  let P := (B + A * (‖v‖+1)) / Real.sqrt (M v)
  have hP : 0 ≤ P := by unfold P; positivity
  have hi := (((hK v).1.const_mul D).add ((bracket_integrable hq).const_mul P)).const_mul C
  apply hi.mono' ((measurable_kernel A B v).aestronglyMeasurable.mul hm)
  filter_upwards [hU] with w hw
  rw [Pi.mul_apply, norm_mul, Pi.add_apply]
  apply (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hC
  by_cases hs : 1 ≤ sep v w
  · exact (far_weight hA hB q v w hs).trans (le_add_of_nonneg_left (by positivity))
  · have hnorm : ‖w‖ ≤ ‖v‖+1 := by
      have hh := norm_le_norm_add_norm_sub v w
      unfold sep at hs
      linarith
    have hgw : gaussianWeight w ≤ 1 := by
      unfold gaussianWeight
      exact div_le_self zero_le_one (by nlinarith)
    have hpoly : polynomialWeight q w ≤ D :=
      (hball w hnorm).trans (mul_le_of_le_one_right hD hgw)
    have hb := bracket_pos w
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left hpoly (norm_nonneg _)

/-- The velocity integral exists for every polynomially decaying density,
before any bootstrap or use of the eigenvalue equation. -/
theorem action_integrable {A B q : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hq : 6 < q) {f : Velocity → ℂ} (hf : Decay q f) (v : Velocity) :
    Integrable (fun w => kernel m A B v w * f w) := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  obtain ⟨x, rfl⟩ := (coord m R).surjective v
  rw [← memLp_one_iff_integrable, memLp_coord m R, memLp_one_iff_integrable]
  have hi := normalized_action_integrable hA hB hq (normalize_decay m R (by linarith) hf) x
  apply (hi.const_mul (root m (coord m R x) * ↑(scale m) / (↑(speed m ^ 3) : ℂ))).congr
  filter_upwards with w
  rw [Function.comp_apply]
  unfold kernel normalize
  have hs := speed_pos m
  have hj : (↑(speed m ^ 3) : ℂ) ≠ 0 := by positivity
  have hk := kernel_coord m R A B x w
  rw [div_eq_mul_inv]
  calc
    _ = root m (coord m R x) * (↑(speed m ^ 3) : ℂ)⁻¹ *
        (↑(scale m) * gradKernel A B x w) *
        ((root m (coord m R w))⁻¹ * f (coord m R w)) := by ring
    _ = _ := by
      rw [← hk, mul_assoc _ _ ((↑(speed m ^ 3) : ℂ) * _), inv_mul_cancel_left₀ hj]
      ring

end Convergence

/-! ## Measurable equivalence classes -/

def normalizedState (u : State) : State :=
  AEEqFun.mk (normalize m R u) (normalize_measurable m R u.aestronglyMeasurable)

theorem normalizedState_ae (u : State) :
    ⇑(normalizedState m R u) =ᵐ[volume] normalize m R u := AEEqFun.coeFn_mk _ _

def transport : State →ₗ[ℂ] State where
  toFun := normalizedState m R
  map_add' f g := by
    apply AEEqFun.ext
    filter_upwards [normalizedState_ae m R (f+g), normalizedState_ae m R f,
      normalizedState_ae m R g, comp_ae m R (AEEqFun.coeFn_add f g),
      AEEqFun.coeFn_add (normalizedState m R f) (normalizedState m R g)]
      with v h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃]
    unfold normalize
    rw [h₄, Pi.add_apply, mul_add]
  map_smul' z f := by
    change normalizedState m R (z • f) = z • normalizedState m R f
    apply AEEqFun.ext
    filter_upwards [normalizedState_ae m R (z • f), normalizedState_ae m R f,
      comp_ae m R (AEEqFun.coeFn_smul z f), AEEqFun.coeFn_smul z (normalizedState m R f)]
      with v h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.smul_apply, h₂]
    unfold normalize
    rw [h₃, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem transport_ae (u : State) :
    ⇑(transport m R u) =ᵐ[volume] normalize m R u := normalizedState_ae m R u

theorem transport_injective : Function.Injective (transport m R) := by
  intro f g h
  apply AEEqFun.ext
  apply (ae_coord m R (fun v => f v = g v)).mpr
  filter_upwards [transport_ae m R f, transport_ae m R g] with v hf hg
  rw [h, hg] at hf
  exact (mul_left_cancel₀ (inv_ne_zero (root_ne m _)) hf).symm

theorem transport_decay {q : ℝ} (hq : 0 ≤ q) {u : State} (hu : Decay q u) :
    polyClass q (transport m R u) := by
  obtain ⟨_, C, hC, hb⟩ := normalize_decay m R hq hu
  refine ⟨(transport m R u).aestronglyMeasurable, C, hC, ?_⟩
  filter_upwards [transport_ae m R u, hb] with v hv hh
  rwa [hv]

/-- Pointwise in the output velocity. In particular this can be applied at
every time without intersecting an uncountable family of full measure sets. -/
theorem transport_action (A B : ℝ) (u : State) (v : Velocity) :
    PolyFlow.collision (gradKernel A B) (transport m R u) v =
      (root m (coord m R v))⁻¹ / (scale m : ℂ) * action m A B u (coord m R v) := by
  have hs := Complex.ofReal_ne_zero.mpr (scale_pos m).ne'
  rw [div_mul_eq_mul_div, action_coord, mul_div_cancel_left₀ _ hs]
  unfold PolyFlow.collision
  apply integral_congr_ae
  filter_upwards [transport_ae m R u] with w hw
  rw [hw]

/-! ## Time dilation and removal of the drift -/

/-- Here t is normalized time. Its physical counterpart is t / a. -/
def phase (a : ℝ) (d : ℂ) (t : ℝ) : ℂ := Complex.exp (d * ↑(t / a))

theorem phase_add (a : ℝ) (d : ℂ) (s t : ℝ) :
    phase a d (s+t) = phase a d s * phase a d t := by
  unfold phase
  rw [add_div, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem exp_transport {a : ℝ} (ha : 0 < a) (β d : ℂ) (t s : ℝ) :
    Complex.exp (-β * (t - s)) * phase a d s =
      phase a d t * Complex.exp (-(d + ↑a * β) * (↑(t/a) - ↑(s/a))) := by
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold phase
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_div]
  congr 1
  field_simp
  ring

/-- Scalar Duhamel transport. The factor 1/a multiplying the normalized
source cancels against the Jacobian of time. The input is the integrability
of the physical Duhamel integrand at this one terminal time. -/
theorem duhamel_transport {a : ℝ} (ha : 0 < a) (β d c u : ℂ) (t : ℝ)
    (p n : ℝ → ℂ) (hn : ∀ s, n s = phase a d s * (c / ↑a * p (s/a)))
    (hi : IntervalIntegrable (fun s : ℝ =>
      Complex.exp (-(d + ↑a * β) * (↑(t/a) - s)) * p s) volume 0 (t/a)) :
    IntervalIntegrable (fun s : ℝ => Complex.exp (-β * (t - s)) * n s) volume 0 t ∧
    PolyFlow.duhamel β (c*u) n t =
      phase a d t * c * PolyFlow.duhamel (d + ↑a * β) u p (t/a) := by
  let F (s : ℝ) := Complex.exp (-(d + ↑a * β) * (↑(t/a) - s)) * p s
  have he : (fun s : ℝ => Complex.exp (-β * (t - s)) * n s) =
      fun s : ℝ => (phase a d t * c / ↑a) * F (s/a) := by
    funext s
    rw [hn, ← mul_assoc, exp_transport ha]
    unfold F
    ring
  have hi' : IntervalIntegrable (fun s : ℝ => F (s/a)) volume 0 t := by
    have hF : IntervalIntegrable F volume 0 (t/a) := hi
    have h := hF.comp_mul_right (c := a⁻¹)
    rw [zero_div, div_inv_eq_mul, div_mul_cancel₀ _ ha.ne'] at h
    simpa only [div_eq_mul_inv] using h
  have he₀ : Complex.exp (-β*t) =
      phase a d t * Complex.exp (-(d + ↑a * β) * ↑(t/a)) := by
    simpa [phase] using exp_transport ha β d t 0
  constructor
  · rw [he]
    exact hi'.const_mul _
  · unfold PolyFlow.duhamel
    rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div F ha.ne',
      zero_div, Complex.real_smul, he₀]
    change _ = phase a d t * c *
      (Complex.exp (-(d + ↑a * β) * ↑(t/a)) * u + ∫ s in (0:ℝ)..t/a, F s)
    have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp

def orbit (k : Velocity) (g : ℝ → State) (t : ℝ) : State :=
  phase (scale m) (drift m k) t • transport m R (g (t / scale m))

/-- Transport a single physical orbit. Invariance and the semigroup law
are unnecessary at this stage. -/
theorem transport_mild (k : Velocity) (hR : ∀ v, inner ℝ k (R v) = ‖k‖ * v 0)
    {A B : ℝ} {u : State} {g : ℝ → State} (hm : IsMild m k A B u g) :
    PolyFlow.IsMild (gradKernel A B) (‖k‖ / m.mass) (transport m R u) (orbit m R k g) := by
  intro t ht
  have h := hm (t / scale m) (div_nonneg ht (scale_pos m).le)
  rw [ae_coord m R] at h
  have ht' : ⇑(orbit m R k g t) =ᵐ[volume]
      fun v => phase (scale m) (drift m k) t * normalize m R (g (t / scale m)) v := by
    unfold orbit
    filter_upwards [AEEqFun.coeFn_smul (phase (scale m) (drift m k) t)
      (transport m R (g (t / scale m))), transport_ae m R (g (t / scale m))] with v hs hv
    rw [hs, Pi.smul_apply, smul_eq_mul, hv]
  filter_upwards [h, ht', transport_ae m R u] with v hv hg hu
  rw [damping_coord m R k hR] at hv
  let p := fun s => action m A B (g s) (coord m R v)
  let n := fun s => PolyFlow.collision (gradKernel A B) (orbit m R k g s) v
  have hn (s : ℝ) : n s = phase (scale m) (drift m k) s *
      ((root m (coord m R v))⁻¹ / (scale m : ℂ) * p (s / scale m)) := by
    unfold n orbit p
    rw [PolyFlow.collision_smul, transport_action]
  obtain ⟨hi, he⟩ := duhamel_transport (scale_pos m) (PolyFlow.damping (‖k‖ / m.mass) v)
    (drift m k) (root m (coord m R v))⁻¹ (u (coord m R v)) t p n hn hv.1
  refine ⟨hi, ?_⟩
  rw [hg, hu]
  unfold normalize
  rw [he, hv.2, mul_assoc]

section Flow

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The normalized flow on the same abstract vector space. -/
def flow (k : Velocity) (S : ℝ → Module.End ℂ E) (t : ℝ) : Module.End ℂ E :=
  phase (scale m) (drift m k) t • S (t / scale m)

theorem flow_add (k : Velocity) {S : ℝ → Module.End ℂ E}
    (x : E) (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s+t) x = S s (S t x))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow m k S (s+t) x = flow m k S s (flow m k S t x) := by
  simp only [flow, LinearMap.smul_apply, phase_add, add_div,
    h _ _ (div_nonneg hs (scale_pos m).le) (div_nonneg ht (scale_pos m).le),
    map_smul, mul_smul]
  exact smul_comm _ _ _

theorem flow_mild (k : Velocity) (hR : ∀ v, inner ℝ k (R v) = ‖k‖ * v 0)
    {A B : ℝ} (j : E →ₗ[ℂ] State) (S : ℝ → Module.End ℂ E) (x : E)
    (hm : IsMild m k A B (j x) (fun t => j (S t x))) :
    PolyFlow.IsMild (gradKernel A B) (‖k‖ / m.mass) ((transport m R).comp j x)
      (fun t => (transport m R).comp j (flow m k S t x)) := by
  apply (transport_mild m R k hR hm).congr
  intro t _
  simp only [orbit, flow, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]

end Flow

/-! ## Exclusion of physical invariant spaces -/

/-- The physical version for an abstract finite-dimensional vector space.
The threshold is chosen before the Maxwellian, wave, exponent and flow. -/
theorem polynomial_flow_exclusion (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
        (j : E →ₗ[ℂ] State), Function.Injective j → (∀ x, Decay q (j x)) →
        ∀ S : ℝ → Module.End ℂ E,
          (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) →
          (∀ x, IsMild m k A B (j x) (fun t => j (S t x))) →
          ∀ x : E, x = 0 := by
  obtain ⟨k₀, h₀, h⟩ := PolyFlow.polynomial_flow_exclusion A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro m k hk q hq rows E _ _ _ j hj hp S hadd hm
  obtain ⟨R, _, hR⟩ := exists_aligned k
  refine h _ ((le_div_iff₀ m.mass_pos).mpr hk) q hq rows E ((transport m R).comp j)
    ((transport_injective m R).comp hj) (fun x => transport_decay m R (by linarith) (hp x))
    (flow m k S) ?_ (fun x => flow_mild m R k hR j S x (hm x))
  intro s t hs ht x
  exact flow_add m k x (fun a b ha hb => hadd a b ha hb x) s t hs ht

/-- Version for the restriction of the physical flow to the subspace. -/
theorem polynomial_no_invariant (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ E : Submodule ℂ State, FiniteDimensional ℂ E →
        (∀ x ∈ E, Decay q x) →
        ∀ S : ℝ → Module.End ℂ E,
          (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) →
          (∀ x : E, IsMild m k A B x (fun t => S t x)) → E = ⊥ := by
  obtain ⟨k₀, h₀, h⟩ := polynomial_flow_exclusion A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro m k hk q hq rows E hE hp S hadd hm
  have hz := h m k hk q hq rows E E.subtype Subtype.val_injective
    (fun x => hp x x.property) S hadd hm
  exact eq_bot_iff.mpr fun x hx => congrArg Subtype.val (hz ⟨x, hx⟩)

/-- Ambient version. Only vectors in E are required to have polynomial
decay, invariant orbits, the semigroup law and the physical mild equation. -/
theorem polynomial_no_invariant_subspace (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ (F : Type*) [AddCommGroup F] [Module ℂ F] (j : F →ₗ[ℂ] State),
        Function.Injective j → ∀ (T : ℝ → Module.End ℂ F) (E : Submodule ℂ F),
        FiniteDimensional ℂ E → (∀ x ∈ E, Decay q (j x)) →
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ E, T t x ∈ E) →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ E, T (s + t) x = T s (T t x)) →
        (∀ x ∈ E, IsMild m k A B (j x) (fun t => j (T t x))) →
        E = ⊥ := by
  obtain ⟨k₀, h₀, h⟩ := PolyFlow.polynomial_no_invariant_subspace A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro m k hk q hq rows F _ _ j hj T E hE hp hinv hadd hm
  obtain ⟨R, _, hR⟩ := exists_aligned k
  refine h _ ((le_div_iff₀ m.mass_pos).mpr hk) q hq rows F ((transport m R).comp j)
    ((transport_injective m R).comp hj) (flow m k T) E hE
    (fun x hx => transport_decay m R (by linarith) (hp x hx)) ?_ ?_
    (fun x hx => flow_mild m R k hR j T x (hm x hx))
  · intro t ht x hx
    exact E.smul_mem _ (hinv _ (div_nonneg ht (scale_pos m).le) x hx)
  · intro s t hs ht x hx
    exact flow_add m k x (fun a b ha hb => hadd a b ha hb x hx) s t hs ht

/-- Remark 4.2 with one cutoff for both conclusions. The only row input is
the normalized TailRows structure at the given exponent. -/
theorem polynomial_no_closure (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      (∀ z : ℂ, ∀ f : Velocity → ℂ, Decay q f → Eigen m k A B z f → ∀ᵐ v, f v = 0) ∧
      ∀ (F : Type*) [AddCommGroup F] [Module ℂ F] (j : F →ₗ[ℂ] State),
        Function.Injective j → ∀ (T : ℝ → Module.End ℂ F) (E : Submodule ℂ F),
        FiniteDimensional ℂ E → (∀ x ∈ E, Decay q (j x)) →
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ E, T t x ∈ E) →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ E, T (s + t) x = T s (T t x)) →
        (∀ x ∈ E, IsMild m k A B (j x) (fun t => j (T t x))) →
        E = ⊥ := by
  obtain ⟨a, ha, he⟩ := polynomial_exclusion A B hA hB
  obtain ⟨b, _, hi⟩ := polynomial_no_invariant_subspace A B hA hB
  refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
  intro m k hk q hq rows
  have h (c : ℝ) (hc : c ≤ max a b) : c * m.mass ≤ ‖k‖ :=
    (mul_le_mul_of_nonneg_right hc m.mass_pos.le).trans hk
  exact ⟨he m k (h a (le_max_left _ _)) q hq rows,
    hi m k (h b (le_max_right _ _)) q hq rows⟩

end ExactFluid.PolyPhysical
end
