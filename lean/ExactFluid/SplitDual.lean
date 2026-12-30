-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.FastSource
public import ExactFluid.MemoryPDE

@[expose] public section
noncomputable section
namespace ExactFluid.SplitProjection
open MeasureTheory Set Filter Topology MemoryPDE
open scoped ENNReal RealInnerProductSpace
open Real (exp)

/-! ## Lemma 2.3, projection on sources and forward propagation

We work in the real form of the conjugated Hilbert space. A state in Gas stores
the polynomially weighted density. A source in Gas stores that product divided
by the collision frequency. Time is measured from the initial time.
-/

variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def starWeight (q : ℝ) (m : Maxwell) (z : Phase) := nu m z.2 / poly q z.2
def factor (q : ℝ) (m : Maxwell) (z : Phase) := starWeight q m z / rootM m z

theorem root_pos (m : Maxwell) (z : Phase) : 0 < rootM m z :=
  Real.sqrt_pos.mpr (m.value_pos _)

theorem star_pos (q : ℝ) (m : Maxwell) (z : Phase) : 0 < starWeight q m z :=
  div_pos ((frequency m).nu_pos _) (poly_pos _ _)

theorem factor_pos (q : ℝ) (m : Maxwell) (z : Phase) : 0 < factor q m z :=
  div_pos (star_pos _ _ _) (root_pos _ _)

@[fun_prop] theorem meas_factor (q : ℝ) (m : Maxwell) : Measurable (factor q m) := by
  unfold factor starWeight rootM
  fun_prop

/-- Data with polynomial bound b in the conjugated Hilbert space. -/
def DataBound (q : ℝ) (m : Maxwell) (x : Y) (b : ℝ) : Prop :=
  ∀ᵐ z : Phase, |x z| * rootM m z * poly q z.2 ≤ b

/-- Source with starred bound b, expressed in the conjugated Hilbert space. -/
def StarBound (q : ℝ) (m : Maxwell) (x : Y) (b : ℝ) : Prop :=
  ∀ᵐ z : Phase, |x z| ≤ b * factor q m z

/-- Spectral and small-semigroup inputs. We take U constant to the left of zero
for convenience with derivatives of primitives. Only its values at t ≥ 0 enter
the identities. K is the core operator K_c. -/
structure Flow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : Y →L[ℝ] E
  S : ℝ → Y →L[ℝ] Y
  U : ℝ → Y →L[ℝ] Y
  K : Y →L[ℝ] Y
  R : ℝ → E →L[ℝ] E
  A : E →L[ℝ] E
  zero : R 0 = ContinuousLinearMap.id ℝ E
  group : ∀ t s, R (t+s) = (R t).comp (R s)
  deriv : ∀ t, HasDerivAt R (A.comp (R t)) t
  intertwine : ∀ t, 0 ≤ t → ∀ x, P (S t x) = R t (P x)
  start : ∀ x, U 0 x = x
  add : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, U (t+s) x = U t (U s x)
  cont : ∀ x, Continuous (fun t => U t x)
  integ : ∀ t, 0 ≤ t → ∀ x, IntervalIntegrable (fun s => S (t-s) (K (U s x))) volume 0 t
  duhamel : ∀ t, 0 ≤ t → ∀ x,
    S t x = U t x + ∫ s in (0 : ℝ)..t, S (t-s) (K (U s x))

namespace Flow
variable (L : Flow E)

theorem cancel (t s : ℝ) (e : E) : L.R (-t) (L.R (t-s) e) = L.R (-s) e := by
  rw [← ContinuousLinearMap.comp_apply, ← L.group, show -t+(t-s) = -s by ring]

theorem inv (t : ℝ) (e : E) : L.R (-t) (L.R t e) = e := by
  simpa [L.zero] using L.cancel t 0 e

def kernel (x : Y) (s : ℝ) := L.R (-s) (L.P (L.K (L.U s x)))

theorem continuous_R : Continuous L.R := continuous_iff_continuousAt.mpr
  (fun t => (L.deriv t).continuousAt)

theorem continuous_kernel (x : Y) : Continuous (L.kernel x) :=
  (L.continuous_R.comp continuous_neg).clm_apply
    (L.P.continuous.comp (L.K.continuous.comp (L.cont x)))

variable [CompleteSpace E]

theorem finite_formula (x : Y) {t : ℝ} (ht : 0 ≤ t) :
    L.P x = L.R (-t) (L.P (L.U t x)) + ∫ s in (0 : ℝ)..t, L.kernel x s := by
  have h := congrArg ((L.R (-t)).comp L.P) (L.duhamel t ht x)
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (L.integ t ht x)] at h
  simp only [ContinuousLinearMap.comp_apply, L.intertwine t ht, L.inv] at h
  refine h.trans (congrArg (L.R (-t) (L.P (L.U t x)) + ·) ?_)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact (congrArg (L.R (-t)) (L.intertwine _ (sub_nonneg.mpr hs.2) _)).trans
    (L.cancel t s _)

/-- The projected derivative follows directly from Duhamel. No domain
hypothesis on w and no generator commutation assumption are needed. -/
theorem deriv_projected (w : Y) :
    HasDerivWithinAt (fun t => L.P (L.U t w)) (L.A (L.P w) - L.P (L.K w)) (Ici 0) 0 := by
  have hc := L.continuous_kernel w
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h := (L.deriv 0).clm_apply ((hasDerivAt_const (0 : ℝ) (L.P w)).sub hd)
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero, kernel, neg_zero,
    L.start, L.zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_sub,
    ← sub_eq_add_neg] at h
  refine h.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) le_rfl
  change L.P (L.U t w) = L.R t (L.P w - ∫ s in (0 : ℝ)..t, L.kernel w s)
  rw [L.finite_formula w ht, add_sub_cancel_right]
  simpa using (L.inv (-t) (L.P (L.U t w))).symm

def primitive (x : Y) (t : ℝ) : Y := ∫ s in (0 : ℝ)..t, L.U s x

omit [CompleteSpace E] in
theorem deriv_primitive (x : Y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun h => L.U h (L.primitive x t)) (L.U t x - x) (Ici 0) 0 := by
  have hc := L.cont x
  have hd (r : ℝ) : HasDerivAt (L.primitive x) (L.U r x) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h := ((hd (0+t)).comp_add_const 0 t).sub (hd 0)
  rw [zero_add, L.start] at h
  refine h.hasDerivWithinAt.congr_of_mem (fun r hr => ?_) le_rfl
  change L.U r (L.primitive x t) = L.primitive x (r+t) - L.primitive x r
  unfold primitive
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc.intervalIntegrable _ _)]
  calc
    _ = ∫ s in (0 : ℝ)..t, L.U (r+s) x := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact (L.add _ _ hr hs.1 x).symm
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left (f := fun s => L.U s x), add_zero,
        intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)]

theorem source_identity (x : Y) {t : ℝ} (ht : 0 ≤ t) :
    L.P x = L.P (L.U t x) + L.P (L.K (L.primitive x t)) - L.A (L.P (L.primitive x t)) := by
  have hd := (L.P.hasFDerivAt.comp_hasDerivWithinAt 0 (L.deriv_primitive x ht))
  have h := (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((L.deriv_projected (L.primitive x t)).derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [map_sub] at h
  rw [show L.P x = L.P (L.U t x) - (L.P (L.U t x) - L.P x) by abel, h]
  abel

/-- Primitive estimates from the spectral splitting and Lemma 2.2(ii).
The core estimate uses just the Y consequence of the X bound. The last
input is W with zero initial state and constant source, at finite times. -/
structure Estimates (q : ℝ) (m : Maxwell) where
  a : ℝ
  b : ℝ
  C : ℝ
  pos : 0 < a
  gap : a < b
  nn : 0 ≤ C
  slow : ∀ t, 0 ≤ t → ∀ e, ‖L.R (-t) e‖ ≤ C * exp (a*t) * ‖e‖
  small : ∀ t, 0 ≤ t → ∀ x, ‖L.U t x‖ ≤ C * exp (-b*t) * ‖x‖
  core : ∀ x B, 0 ≤ B → DataBound q m x B → ‖L.K x‖ ≤ C * B
  data : ∀ x B, 0 ≤ B → DataBound q m x B → ∀ t, 0 ≤ t →
    DataBound q m (L.U t x) (C * exp (-b*t) * B)
  force : ∀ x B, 0 ≤ B → StarBound q m x B → ∀ t, 0 ≤ t →
    DataBound q m (L.primitive x t) (C * B)

namespace Estimates
variable {L} (H : L.Estimates q m)
omit [CompleteSpace E] in
theorem decay {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun t => d * exp (-c*t)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul d

omit [CompleteSpace E] in
theorem combine (t : ℝ) (ht : 0 ≤ t) (x : Y) (D : ℝ)
    (hx : ‖x‖ ≤ D * exp (-H.b*t)) :
    ‖L.R (-t) (L.P x)‖ ≤ (H.C * ‖L.P‖ * D) * exp (-(H.b-H.a)*t) := by
  have := H.nn
  refine (H.slow _ ht _).trans ?_
  calc
    _ ≤ H.C * exp (H.a*t) * (‖L.P‖ * (D * exp (-H.b*t))) := by
      gcongr
      exact (L.P.le_opNorm _).trans (by gcongr)
    _ = _ := by
      rw [show -(H.b-H.a)*t = H.a*t + -H.b*t by ring, Real.exp_add]
      ring

include H
omit [CompleteSpace E] in
theorem int_kernel (x : Y) : IntegrableOn (L.kernel x) (Ioi 0) := by
  let D := H.C * ‖L.P‖ * (‖L.K‖ * H.C * ‖x‖)
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr H.gap)) 0).const_mul D).mono'
    (L.continuous_kernel x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  apply H.combine t (le_of_lt ht)
  exact (L.K.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    (H.small t (le_of_lt ht) x) (norm_nonneg _)).trans_eq (by ring))

theorem formula (x : Y) : L.P x = ∫ s in Ioi (0 : ℝ), L.kernel x s := by
  have hz : Tendsto (fun t => L.R (-t) (L.P (L.U t x))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (decay (sub_pos.mpr H.gap) (H.C * ‖L.P‖ * (H.C * ‖x‖)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact H.combine t ht _ _ ((H.small t ht x).trans_eq (by ring))
  have h := hz.add (intervalIntegral_tendsto_integral_Ioi 0 (H.int_kernel x) tendsto_id)
  rw [zero_add] at h
  refine tendsto_nhds_unique tendsto_const_nhds (h.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (L.finite_formula x ht).symm

def dataC : ℝ := (H.C * ‖L.P‖ * (H.C * H.C)) / (H.b-H.a)

theorem data_bound {x : Y} {B : ℝ} (hb : 0 ≤ B) (hx : DataBound q m x B) :
    ‖L.P x‖ ≤ H.dataC * B := by
  have := H.nn
  have hn := neg_lt_zero.mpr (sub_pos.mpr H.gap)
  let D := H.C * ‖L.P‖ * (H.C * H.C * B)
  rw [H.formula]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (H.int_kernel x).norm
    ((integrableOn_exp_mul_Ioi hn 0).const_mul D) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply H.combine t (le_of_lt ht)
    exact (H.core _ _ (by positivity) (H.data x B hb hx t (le_of_lt ht))).trans_eq (by ring)
  · change (∫ t in Ioi (0 : ℝ), D * exp (-(H.b-H.a)*t)) = _
    rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero, neg_div_neg_eq]
    unfold dataC D
    ring

def starC : ℝ := (‖L.P‖ * H.C + ‖L.A‖ * H.dataC) * H.C

theorem star_bound {x : Y} {B : ℝ} (hb : 0 ≤ B) (hx : StarBound q m x B) :
    ‖L.P x‖ ≤ H.starC * B := by
  have := H.nn
  have hlim := (decay (H.pos.trans H.gap) (‖L.P‖ * H.C * ‖x‖)).add_const (H.starC * B)
  rw [zero_add] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hw := H.force x B hb hx t ht
  rw [L.source_identity x ht]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (L.A.le_opNorm _)).trans ?_
  refine (add_le_add (add_le_add (L.P.le_opNorm _) (L.P.le_opNorm _))
    (mul_le_mul_of_nonneg_left (H.data_bound (by positivity) hw) (norm_nonneg _))).trans ?_
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (H.small t ht x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (H.core _ _ (by positivity) hw) (norm_nonneg _))) le_rfl).trans_eq ?_
  unfold starC
  ring
end Estimates
end Flow

/-! ## Dual densities -/

/-- A compact velocity cutoff. -/
def patch (n : ℕ) := {z : Phase | ‖z.2‖ ≤ n}

theorem patch_meas (n : ℕ) : MeasurableSet (patch n) :=
  measurableSet_le measurable_snd.norm measurable_const

theorem patch_finite (n : ℕ) : volume (patch n) ≠ ∞ := by
  have h : patch n = (univ : Set Box) ×ˢ Metric.closedBall (0 : Velocity) n := by
    ext z
    simp [patch, Metric.mem_closedBall]
  rw [h]
  exact (isCompact_univ.prod (isCompact_closedBall _ _)).measure_lt_top.ne

theorem patch_bound (q : ℝ) (m : Maxwell) (n : ℕ) :
    ∃ B : ℝ, ∀ z ∈ patch n, factor q m z ≤ B := by
  obtain ⟨D, hD, hd⟩ := nu_compact m n
  let f : Velocity → ℝ := fun v => D / poly q v / Real.sqrt (m.value v)
  have hp : Continuous (poly q) := by
    unfold poly
    exact (show Continuous bracket by unfold bracket; fun_prop).rpow_const
      (fun v => Or.inl (bracket_pos v).ne')
  have hv : Continuous m.value := by unfold Maxwell.value; fun_prop
  have hf : Continuous f := (continuous_const.div hp (fun v => (poly_pos q v).ne')).div
    hv.sqrt (fun v => (Real.sqrt_pos.mpr (m.value_pos v)).ne')
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Velocity) (n : ℝ)).bddAbove_image hf.continuousOn
  refine ⟨B, fun z hz => le_trans ?_ (hB (mem_image_of_mem f
    (show z.2 ∈ Metric.closedBall (0 : Velocity) n by simpa [patch, Metric.mem_closedBall] using hz)))⟩
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hd z.2 hz)
    (poly_pos _ _).le) (root_pos m z).le

theorem cut_to_Y {f : Phase → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᵐ z, |f z| ≤ b * factor q m z) (n : ℕ) :
    ∃ x : Y, ⇑x =ᵐ[volume] (patch n).indicator f ∧ StarBound q m x b := by
  obtain ⟨D,hD⟩ := patch_bound q m n
  have hm := memLp_indicator_const 2 (patch_meas n).nullMeasurableSet (b*D)
    (Or.inr (patch_finite n))
  have hi : MemLp ((patch n).indicator f) 2 volume := by
    refine hm.mono (hf.indicator (patch_meas n)).aestronglyMeasurable ?_
    filter_upwards [h] with z hz
    by_cases hp : z ∈ patch n
    · simp only [indicator_of_mem hp, Real.norm_eq_abs]
      exact hz.trans ((mul_le_mul_of_nonneg_left (hD z hp) hb).trans (le_abs_self _))
    · simp [hp]
  refine ⟨hi.toLp _, hi.coeFn_toLp, ?_⟩
  filter_upwards [hi.coeFn_toLp, h] with z he hz
  by_cases hp : z ∈ patch n
  · rwa [he, indicator_of_mem hp]
  · rw [he, indicator_of_notMem hp, abs_zero]
    exact mul_nonneg hb (factor_pos _ _ _).le

/-- Riesz representative in the conjugated real L². -/
def dualVec (p : Y →L[ℝ] ℝ) : Y := (InnerProductSpace.toDual ℝ Y).symm p

theorem dual_pair (p : Y →L[ℝ] ℝ) (x : Y) :
    Integrable (fun z => x z * dualVec p z) ∧ p x = ∫ z, x z * dualVec p z := by
  have he : inner ℝ (dualVec p) x = p x := InnerProductSpace.toDual_symm_apply
  rw [L2.inner_def] at he
  constructor
  · simpa only [Real.inner_apply, mul_comm] using L2.integrable_inner (𝕜 := ℝ) (dualVec p) x
  · simpa only [Real.inner_apply, mul_comm] using he.symm

def dualWeight (q : ℝ) (m : Maxwell) (p : Y →L[ℝ] ℝ) (z : Phase) :=
  factor q m z * dualVec p z

theorem meas_dual (p : Y →L[ℝ] ℝ) : Measurable (dualWeight q m p) :=
  (meas_factor _ _).mul (Lp.stronglyMeasurable _).measurable

theorem sign_test (p : Y →L[ℝ] ℝ) (q : ℝ) (m : Maxwell) (n : ℕ) :
    ∃ x : Y, StarBound q m x 1 ∧
      (fun z => x z * dualVec p z) =ᵐ[volume]
        (patch n).indicator (fun z => |dualWeight q m p z|) := by
  let f : Phase → ℝ := fun z =>
    if 0 ≤ dualVec p z then factor q m z else -factor q m z
  have hm : Measurable f := Measurable.ite
    (measurableSet_le measurable_const (Lp.stronglyMeasurable _).measurable)
    (meas_factor _ _) (meas_factor _ _).neg
  have hb : ∀ᵐ z, |f z| ≤ 1 * factor q m z := by
    filter_upwards with z
    unfold f
    split <;> simp [abs_of_pos (factor_pos q m z)]
  obtain ⟨x,hx,h⟩ := cut_to_Y hm zero_le_one hb n
  refine ⟨x,h,?_⟩
  filter_upwards [hx] with z hz
  by_cases hp : z ∈ patch n
  · simp only [hz, indicator_of_mem hp, dualWeight, abs_mul,
      abs_of_pos (factor_pos q m z), f]
    split
    · next he => rw [abs_of_nonneg he]
    · next he => rw [abs_of_neg (not_le.mp he), mul_neg, neg_mul]
  · simp [hz, hp]

theorem dual_integrable (p : Y →L[ℝ] ℝ) (B : ℝ)
    (hb : ∀ x, StarBound q m x 1 → ‖p x‖ ≤ B) :
    Integrable (dualWeight q m p) := by
  have hmeas : AEStronglyMeasurable (dualWeight q m p) volume := (meas_dual (q := q) (m := m) p).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hU : (⋃ n, patch n) = univ := eq_univ_of_forall fun z =>
    mem_iUnion.mpr (exists_nat_ge ‖z.2‖)
  have hd : Directed (· ⊆ ·) patch := by
    intro i j
    exact ⟨max i j, fun z hz => (show ‖z.2‖ ≤ (i : ℝ) from hz).trans (Nat.cast_le.mpr (le_max_left i j)),
      fun z hz => (show ‖z.2‖ ≤ (j : ℝ) from hz).trans (Nat.cast_le.mpr (le_max_right i j))⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) ?_ ENNReal.ofReal_lt_top
  rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hd]
  refine iSup_le fun n => ?_
  obtain ⟨x,hx,he⟩ := sign_test p q m n
  obtain ⟨hi,heq⟩ := dual_pair p x
  have ha := (integrable_indicator_iff (patch_meas n)).mp (hi.congr he)
  have hloc : IntegrableOn (dualWeight q m p) (patch n) :=
    (integrable_norm_iff hmeas.restrict).mp ha
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hloc]
  rw [integral_congr_ae he, integral_indicator (patch_meas n)] at heq
  apply ENNReal.ofReal_le_ofReal
  exact heq.symm.le.trans ((le_abs_self _).trans (hb _ hx))

theorem gas_ae (u : Gas) : ∀ᵐ z : Phase, |u z| ≤ ‖u‖ := by
  rw [Lp.norm_def, toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top (Lp.memLp u)

variable {w : Phase → ℝ}

theorem pair_integrable (hw : Integrable w) (u : Gas) :
    Integrable (fun z => u z * w z) := by
  refine (hw.norm.const_mul ‖u‖).mono'
    ((Lp.stronglyMeasurable u).aestronglyMeasurable.mul hw.1) ?_
  filter_upwards [gas_ae u] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Integration against an L¹ density on the normalized source space. -/
def pair (hw : Integrable w) : Gas →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ z, u z * w z
      map_add' := by
        intro u v
        rw [← integral_add (pair_integrable hw u) (pair_integrable hw v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with z hz
        simp only [hz, Pi.add_apply, add_mul]
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with z hz
        simp only [hz, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (∫ z, ‖w z‖) fun u => by
      change ‖∫ z, u z * w z‖ ≤ _
      rw [mul_comm, ← integral_const_mul]
      apply norm_integral_le_of_norm_le (hw.norm.const_mul _)
      filter_upwards [gas_ae u] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Bounded convergence for either kind of stored field. -/
structure BoundedLimit (u : ℕ → Gas) (v : Gas) : Prop where
  bounded : ∃ b, ∀ n, ‖u n‖ ≤ b
  ae : ∀ᵐ z : Phase, Tendsto (fun n => u n z) atTop (𝓝 (v z))

theorem pair_limit (hw : Integrable w) {u : ℕ → Gas} {v : Gas} (h : BoundedLimit u v) :
    Tendsto (fun n => pair hw (u n)) atTop (𝓝 (pair hw v)) := by
  obtain ⟨b,hb⟩ := h.bounded
  apply tendsto_integral_of_dominated_convergence (F := fun n z => u n z * w z)
    (f := fun z => v z * w z) (fun z => b * ‖w z‖)
    (fun n => (pair_integrable hw _).1) (hw.norm.const_mul b)
  · intro n
    filter_upwards [gas_ae (u n)] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hz.trans (hb n)) (norm_nonneg _)
  · filter_upwards [h.ae] with z hz using hz.mul_const (w z)

variable {ι : Type*} [FiniteDimensional ℝ E]

def row (P : Y →L[ℝ] E) (e : Module.Basis ι ℝ E) (i : ι) : Y →L[ℝ] ℝ :=
  (e.coord i).toContinuousLinearMap.comp P

def psi (P : Y →L[ℝ] E) (e : Module.Basis ι ℝ E) (i : ι) (m : Maxwell) (z : Phase) :=
  dualVec (row P e i) z / rootM m z

theorem psi_L2 (P : Y →L[ℝ] E) (e : Module.Basis ι ℝ E) (i : ι) (m : Maxwell) :
    MemLp (fun z => psi P e i m z * rootM m z) 2 volume := by
  simp only [psi, div_mul_cancel₀ _ (root_pos _ _).ne']
  exact Lp.memLp _

theorem dual_eq (P : Y →L[ℝ] E) (e : Module.Basis ι ℝ E) (i : ι) (q : ℝ) (m : Maxwell)
    (z : Phase) : dualWeight q m (row P e i) z = starWeight q m z * psi P e i m z := by
  unfold dualWeight factor psi
  ring

/-- The only input to the extension is a uniform estimate on Hilbert vectors.
In particular, continuity of any functional on L∞ for the a.e. limit is not assumed. -/
def StarEstimate (q : ℝ) (m : Maxwell) (P : Y →L[ℝ] E) (C : ℝ) : Prop :=
  ∀ ⦃x : Y⦄ ⦃b : ℝ⦄, 0 ≤ b → StarBound q m x b → ‖P x‖ ≤ C * b

variable {P : Y →L[ℝ] E} {C : ℝ}

namespace StarEstimate
variable (h : StarEstimate q m P C) (e : Module.Basis ι ℝ E)
include h

theorem integrable (i : ι) : Integrable (dualWeight q m (row P e i)) := by
  let c := (e.coord i).toContinuousLinearMap
  apply dual_integrable _ (‖c‖ * (C * 1))
  intro x hx
  exact (c.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h zero_le_one hx) (norm_nonneg _))

theorem integrable_psi (i : ι) :
    Integrable (fun z => starWeight q m z * |psi P e i m z|) := by
  simpa only [dual_eq, abs_mul, abs_of_pos (star_pos _ _ _)] using (h.integrable e i).abs

variable [Fintype ι]

def extend : Gas →L[ℝ] E :=
  ∑ i, (pair (h.integrable e i)).smulRight (e i)

theorem apply (u : Gas) :
    h.extend e u = ∑ i, pair (h.integrable e i) u • e i := by
  simp [extend]

theorem formula (u : Gas) :
    h.extend e u = ∑ i, (∫ z, (u z * starWeight q m z) * psi P e i m z) • e i := by
  rw [h.apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ z, u z * dualWeight q m (row P e i) z) • e i = _
  simp only [dual_eq, mul_assoc]

theorem limit {u : ℕ → Gas} {v : Gas} (hu : BoundedLimit u v) :
    Tendsto (fun n => h.extend e (u n)) atTop (𝓝 (h.extend e v)) := by
  simp only [h.apply]
  exact tendsto_finsetSum _ fun i _ => (pair_limit (h.integrable e i) hu).smul_const _

theorem agree {u : Gas} {x : Y} (hu : ∀ᵐ z, x z = u z * factor q m z) :
    h.extend e u = P x := by
  rw [h.apply, ← e.sum_repr (P x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫ z, u z * dualWeight q m (row P e i) z) • e i = row P e i x • e i
  rw [(dual_pair _ _).2]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  simp only [dualWeight, hz, mul_assoc]
end StarEstimate

/-! ## Cutoff approximation and the inclusion of states in the source space -/

def cut (u : Gas) (n : ℕ) : Gas :=
  ((Lp.memLp u).indicator (patch_meas n).nullMeasurableSet).toLp _

theorem cut_eq (u : Gas) (n : ℕ) :
    ⇑(cut u n) =ᵐ[volume] (patch n).indicator (⇑u) := MemLp.coeFn_toLp _

theorem cut_le (u : Gas) (n : ℕ) : ‖cut u n‖ ≤ ‖u‖ := by
  apply Lp.norm_le_of_ae_bound_top (norm_nonneg _)
  filter_upwards [cut_eq u n, gas_ae u] with z hz hb
  by_cases hp : z ∈ patch n
  · simpa only [hz, indicator_of_mem hp, Real.norm_eq_abs] using hb
  · simp [hz, hp]

theorem cut_limit (u : Gas) : BoundedLimit (cut u) u := by
  refine ⟨⟨_, cut_le u⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr (cut_eq u)] with z hz
  obtain ⟨k,hk⟩ := exists_nat_ge ‖z.2‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ((hz n).trans (indicator_of_mem
    (show z ∈ patch n from hk.trans (Nat.cast_le.mpr hn)) _)).symm

def sourceInY (q : ℝ) (m : Maxwell) (u : Gas) (x : Y) : Prop :=
  ∀ᵐ z, x z = u z * factor q m z

theorem cut_repr (q : ℝ) (m : Maxwell) (u : Gas) (n : ℕ) :
    ∃ x : Y, sourceInY q m (cut u n) x ∧ StarBound q m x ‖u‖ := by
  have hb : ∀ᵐ z, |u z * factor q m z| ≤ ‖u‖ * factor q m z := by
    filter_upwards [gas_ae u] with z hz
    rw [abs_mul, abs_of_pos (factor_pos _ _ _)]
    exact mul_le_mul_of_nonneg_right hz (factor_pos _ _ _).le
  obtain ⟨x,hx,hs⟩ := cut_to_Y
    ((Lp.stronglyMeasurable u).measurable.mul (meas_factor _ _)) (norm_nonneg _) hb n
  refine ⟨x,?_,hs⟩
  filter_upwards [hx, cut_eq u n] with z hz he
  by_cases hp : z ∈ patch n <;> simp [hz, he, hp]

/-- The natural map from states to sources divides by ν in stored coordinates. -/
def Jfield (m : Maxwell) (u : Gas) : Gas :=
  (memLp_top_of_bound ((Lp.stronglyMeasurable u).measurable.div
    ((measurable_nu m).comp measurable_snd)).aestronglyMeasurable
    ((frequency m).c⁻¹ * ‖u‖) (by
      filter_upwards [gas_ae u] with z hz
      change ‖u z / nu m z.2‖ ≤ _
      rw [norm_div, Real.norm_eq_abs (nu _ _), abs_of_pos ((frequency m).nu_pos _), inv_mul_eq_div]
      exact div_le_div₀ (norm_nonneg _) hz (frequency m).pos ((frequency m).min_rate _))).toLp _

theorem Jfield_eq (m : Maxwell) (u : Gas) :
    ⇑(Jfield m u) =ᵐ[volume] fun z => u z / nu m z.2 := MemLp.coeFn_toLp _

def J (m : Maxwell) : Gas →L[ℝ] Gas :=
  LinearMap.mkContinuous
    { toFun := Jfield m
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [Jfield_eq m (u+v), Jfield_eq m u, Jfield_eq m v,
          Lp.coeFn_add u v, Lp.coeFn_add (Jfield m u) (Jfield m v)] with z h hu hv he ht
        simp only [ht, h, he, hu, hv, Pi.add_apply, add_div]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [Jfield_eq m (c • u), Jfield_eq m u, Lp.coeFn_smul c u,
          Lp.coeFn_smul c (Jfield m u)] with z h hu he ht
        simp only [RingHom.id_apply, ht, h, hu, he, Pi.smul_apply, smul_eq_mul, mul_div_assoc] }
    (frequency m).c⁻¹ fun u => by
      apply Lp.norm_le_of_ae_bound_top (mul_nonneg (inv_nonneg.mpr (frequency m).pos.le) (norm_nonneg _))
      filter_upwards [Jfield_eq m u, gas_ae u] with z hz hb
      change ‖Jfield m u z‖ ≤ _
      rw [hz, norm_div, Real.norm_eq_abs (nu _ _), abs_of_pos ((frequency m).nu_pos _), inv_mul_eq_div]
      exact div_le_div₀ (norm_nonneg _) hb (frequency m).pos ((frequency m).min_rate _)

theorem J_eq (m : Maxwell) (u : Gas) :
    ⇑(J m u) =ᵐ[volume] fun z => u z / nu m z.2 := Jfield_eq _ _

theorem BoundedLimit.map_J {u : ℕ → Gas} {v : Gas} (h : BoundedLimit u v) (m : Maxwell) :
    BoundedLimit (fun n => J m (u n)) (J m v) := by
  obtain ⟨b,hb⟩ := h.bounded
  refine ⟨⟨‖J m‖*b, fun n => ((J m).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))⟩, ?_⟩
  filter_upwards [h.ae, ae_all_iff.mpr (fun n => J_eq m (u n)), J_eq m v] with z hz he hv
  simp only [he,hv]
  exact hz.div_const _

theorem state_iff (q : ℝ) (m : Maxwell) (u : Gas) (x : Y) :
    stateInY q m u x ↔ sourceInY q m (J m u) x := by
  have hh : ∀ᵐ z, J m u z * factor q m z = u z / (rootM m z * poly q z.2) := by
    filter_upwards [J_eq m u] with z hz
    rw [hz, factor, starWeight]
    have h := ((frequency m).nu_pos z.2).ne'
    have h' := (root_pos m z).ne'
    have h'' := (poly_pos q z.2).ne'
    field_simp
  constructor
  · intro h
    filter_upwards [h, hh] with z hz he
    rw [he, hz, mul_assoc, mul_div_cancel_right₀ _
      (mul_pos (root_pos m z) (poly_pos q z.2)).ne']
  · intro h
    filter_upwards [h, hh] with z hz he
    rw [hz, he, mul_assoc, div_mul_cancel₀ _
      (mul_pos (root_pos m z) (poly_pos q z.2)).ne']

variable [Fintype ι]
theorem StarEstimate.bound (h : StarEstimate q m P C) (e : Module.Basis ι ℝ E) (u : Gas) :
    ‖h.extend e u‖ ≤ C * ‖u‖ := by
  apply le_of_tendsto ((h.limit e (cut_limit u)).norm)
  filter_upwards with n
  obtain ⟨x,hx,hs⟩ := cut_repr q m u n
  rw [h.agree e hx]
  exact h (norm_nonneg _) hs

omit [FiniteDimensional ℝ E] in
theorem Flow.Estimates.starEstimate [CompleteSpace E] {L : Flow E} (H : L.Estimates q m) :
    StarEstimate q m L.P H.starC := fun _ _ => H.star_bound

end ExactFluid.SplitProjection
end
