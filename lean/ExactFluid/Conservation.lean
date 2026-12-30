-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FluidLaw

@[expose] public section

noncomputable section
namespace ExactFluid.Conservation
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! # Conservation laws for Proposition 2.7

The two velocity-space inputs are `CollisionInvariants` and `CompanionBound`.
`MildPath.balance` integrates the product of a Fourier test and the density
along a characteristic. The cubic majorant justifies Fubini in `Mild.balance`
and dominated convergence in `time_continuity`. Differentiating the integrated
identity gives `solution_conserves`, which `determination` passes to
`Fluid.determination` with its slow-mode estimates unchanged.
-/

/-- The classical collision identity concerns one velocity distribution at a time. -/
def CollisionInvariants (q : ℝ) : Prop :=
  ∀ (g : Velocity → ℝ) (A : ℝ), Measurable g → 0 ≤ A →
    (∀ᵐ v, 0 ≤ g v ∧ |g v| * bracket v ^ q ≤ A) →
    ∀ j : Fin 5, (∫ v, invariantTest v j * collision g g v) = 0

/-- Diagonal consequence of the companion quadratic bound in §1.4. -/
def Bounds (q C : ℝ) : Prop :=
  ∀ (g : Velocity → ℝ) (A : ℝ), Measurable g → 0 ≤ A →
    (∀ᵐ v, 0 ≤ g v ∧ |g v| * bracket v ^ q ≤ A) →
    ∀ᵐ v, |collision g g v| * bracket v ^ q ≤ C * A ^ 2 * bracket v

def CollisionBound (q : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ Bounds q C

/-- The companion §1.4 bilinear inequality. A and B are arbitrary
essential upper bounds in the weighted supremum norm. -/
def CompanionBound (q : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (g h : Velocity → ℝ) (A B : ℝ), Measurable g → Measurable h →
    0 ≤ A → 0 ≤ B → (∀ᵐ v, |g v| * bracket v ^ q ≤ A) →
    (∀ᵐ v, |h v| * bracket v ^ q ≤ B) →
    ∀ᵐ v, bracket v ^ q * (gain (fun w => |g w|) (fun w => |h w|) v +
      |g v| * collisionRate (fun w => |h w|) v + |h v| * collisionRate (fun w => |g w|) v) ≤
        C * bracket v * A * B

/-- With relative velocity fixed, both outgoing velocities are translates
of the incoming velocity. Thus they avoid any given velocity null set. -/
private theorem ae_translate (p : Velocity → Prop) (hp : MeasurableSet {v | p v})
    (ha : ∀ᵐ v, p v) (b : Velocity → Direction → Velocity)
    (hb : Continuous (Function.uncurry b)) :
    ∀ᵐ v : Velocity, ∀ᵐ w : Velocity, ∀ᵐ σ ∂uniformSphere, p (v + b (-v + w) σ) := by
  let : SFinite uniformSphere := by unfold uniformSphere; infer_instance
  let μ := (volume : Measure Velocity).prod uniformSphere
  have he : ∀ᵐ v : Velocity, ∀ᵐ y ∂μ, p (v + b y.1 y.2) := by
    refine (ae_ae_comm (p := fun v (y : Velocity × Direction) => p (v + b y.1 y.2))
      (hp.preimage (measurable_fst.add (hb.measurable.comp measurable_snd)))).mpr ?_
    exact Eventually.of_forall fun y =>
      (measurePreserving_add_right volume (b y.1 y.2)).quasiMeasurePreserving.ae ha
  filter_upwards [he] with v hv
  have hw := ae_ae_of_ae_prod (ν := uniformSphere) (μ := (volume : Measure Velocity))
    (p := fun y => p (v + b y.1 y.2)) hv
  exact (measurePreserving_add_left volume (-v)).quasiMeasurePreserving.ae hw

theorem collision_congr {g h : Velocity → ℝ} (hg : Measurable g) (hh : Measurable h)
    (he : g =ᵐ[volume] h) : collision g g =ᵐ[volume] collision h h := by
  let b : Velocity → Direction → Velocity := fun d σ => (‖d‖ / 2) • σ.val
  have hp := measurableSet_eq_fun hg hh
  have h₁ := ae_translate (fun v => g v = h v) hp he
    (fun d σ => (1 / 2 : ℝ) • d + b d σ) (by unfold Function.uncurry b; fun_prop)
  have h₂ := ae_translate (fun v => g v = h v) hp he
    (fun d σ => (1 / 2 : ℝ) • d - b d σ) (by unfold Function.uncurry b; fun_prop)
  filter_upwards [he, h₁, h₂] with v hv hv₁ hv₂
  have hrate : collisionRate g v = collisionRate h v := by
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
  have hgain : gain g g v = gain h h v := by
    unfold gain
    congr 1
    apply integral_congr_ae
    filter_upwards [hv₁,hv₂] with w hw₁ hw₂
    apply integral_congr_ae
    filter_upwards [hw₁,hw₂] with σ hσ₁ hσ₂
    have hc : v + (1 / 2 : ℝ) • (-v + w) = (1 / 2 : ℝ) • (v + w) := by module
    have hd : b (-v + w) σ = (‖v - w‖ / 2) • σ.val := by
      unfold b
      rw [neg_add_eq_sub, norm_sub_rev]
    rw [← add_assoc, hc, hd] at hσ₁
    rw [← add_sub_assoc, hc, hd] at hσ₂
    dsimp only
    rw [hσ₁,hσ₂]
  rw [collision, collision, hv, hrate, hgain]

private theorem gain_nonneg {g : Velocity → ℝ} (hg : ∀ w, 0 ≤ g w) (v : Velocity) :
    0 ≤ gain g g v := by
  unfold gain
  refine mul_nonneg (by norm_num) (integral_nonneg fun w => integral_nonneg fun σ => ?_)
  dsimp only
  exact mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (hg _) (hg _))
    (mul_nonneg (hg _) (hg _)))

theorem CompanionBound.diagonal {q : ℝ} (bound : CompanionBound q) : CollisionBound q := by
  obtain ⟨C,hC,hb⟩ := bound
  refine ⟨C,hC,?_⟩
  intro g A hg hA hw
  let u := fun v => |g v|
  have he : g =ᵐ[volume] u := hw.mono fun _ hv => (abs_of_nonneg hv.1).symm
  have hu : ∀ᵐ v, |g v| * bracket v ^ q ≤ A := hw.mono fun _ hv => hv.2
  filter_upwards [hb g g A A hg hg hA hA hu hu, collision_congr hg hg.abs he] with v hv hv'
  have hgain := gain_nonneg (g := u) (fun _ => abs_nonneg _) v
  have hloss : 0 ≤ u v * collisionRate u v :=
    mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hle : |collision u u v| ≤
      gain u u v + u v * collisionRate u v + u v * collisionRate u v := by
    unfold collision
    rw [abs_le]
    constructor <;> linarith
  rw [hv', mul_comm]
  exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (bracket_pos _).le q)).trans
    (hv.trans_eq (by ring))

def flow (t : ℝ) (z : Phase) : Phase := (travel z.1 z.2 t, z.2)

theorem flow_preserves (t : ℝ) : MeasurePreserving (flow t) volume volume := by
  let a : Velocity → Box := fun v j => ↑(t * v j)
  have h : MeasurePreserving (fun p : Velocity × Box => (p.1, p.2 + a p.1)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure Velocity)).skew_product
      (g := fun v x => x + a v)
    · apply Continuous.measurable
      unfold Function.uncurry a
      fun_prop
    · filter_upwards with v
      exact (measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
        (f := fun j x => x + a v j) (fun j => measurePreserving_add_right volume (a v j))).map_eq
  exact measurePreserving_swap.comp (h.comp measurePreserving_swap)

theorem continuous_flow : Continuous (fun p : ℝ × Phase => flow p.1 p.2) := by
  unfold flow travel
  fun_prop

@[simp] theorem flow_zero (z : Phase) : flow 0 z = z := by
  apply Prod.ext
  · funext j
    simp [flow, travel]
  · rfl

theorem integral_flow (t : ℝ) (u : Phase → ℂ) (hu : Measurable u) :
    (∫ z, u (flow t z)) = ∫ z, u z := by
  have h := flow_preserves t
  have he := integral_map h.measurable.aemeasurable
    (hu.aestronglyMeasurable (μ := volume.map (flow t)))
  rw [h.map_eq] at he
  exact he.symm

def test (k : Wave) (j : Fin 5) (z : Phase) : ℂ :=
  character k z.1 * ↑(invariantTest z.2 j)

def stream (k : Wave) (j : Fin 5) (z : Phase) : ℂ :=
  -Complex.I * character k z.1 * ↑(inner ℝ (frequencyVector k) z.2 * invariantTest z.2 j)

theorem character_flow (k : Wave) (z : Phase) (t : ℝ) :
    character k (flow t z).1 = character k z.1 *
      Complex.exp (↑t * (-Complex.I * ↑(inner ℝ (frequencyVector k) z.2))) := by
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have he : (∑ j, (-k j) • (↑(t * z.2 j) : AddCircle (1 : ℝ))) =
      (↑(∑ j, (-k j) • (t * z.2 j)) : AddCircle (1 : ℝ)) := by
    change (∑ j, (-k j) • π (t * z.2 j)) = π _
    rw [_root_.map_sum]
    simp only [map_zsmul]
  have hr : 2 * Real.pi / 1 * (∑ j, (-k j) • (t * z.2 j)) =
      -t * inner ℝ (frequencyVector k) z.2 := by
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [frequencyVector, zsmul_eq_mul]
    ring
  simp only [character, flow, travel, smul_add, Finset.sum_add_distrib, he,
    AddCircle.toCircle_add, Circle.coe_mul, AddCircle.toCircle_apply_mk, Circle.coe_exp, hr]
  push_cast
  ring_nf

theorem deriv_test (k : Wave) (j : Fin 5) (z : Phase) (t : ℝ) :
    HasDerivAt (fun s => test k j (flow s z)) (stream k j (flow t z)) t := by
  let c := -Complex.I * ↑(inner ℝ (frequencyVector k) z.2)
  have h := ((((hasDerivAt_id' t).ofReal_comp.mul_const c).cexp).const_mul
    (character k z.1)).mul_const (↑(invariantTest z.2 j) : ℂ)
  simp only [test, stream, character_flow]
  convert h using 1 <;> simp [flow, c]
  ring

/-- Measurability is obtained for the actual iterated collision integrals. -/
def source (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  let g := fun w => f t (z.1, w)
  collision g g z.2

private theorem measurable_integral {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {g : α → β → ℝ}
    (h : Measurable (Function.uncurry g)) : Measurable fun x => ∫ y, g x y ∂μ :=
  (h.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

theorem measurable_source {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (source f)) := by
  let : SFinite uniformSphere := by unfold uniformSphere; infer_instance
  let F := Function.uncurry f
  have hF : Measurable F := hf
  change Measurable (fun p : ℝ × Phase =>
    collision (fun w => F (p.1, p.2.1, w)) (fun w => F (p.1, p.2.1, w)) p.2.2)
  unfold collision gain collisionRate
  refine Measurable.sub (measurable_const.mul (measurable_integral ?_)) ?_
  · apply measurable_integral
    dsimp only [Function.uncurry]
    fun_prop
  · have hν : Measurable fun p : ℝ × Phase =>
        ∫ w, ‖p.2.2 - w‖ * F (p.1, p.2.1, w) := by
      apply measurable_integral
      fun_prop
    fun_prop

variable {q : ℝ} {G : Orbit} {f : ℝ → Phase → ℝ}

def along (f : ℝ → Phase → ℝ) (z : Phase) (t : ℝ) : ℝ := f t (flow t z)

def MildPath (f : ℝ → Phase → ℝ) (z : Phase) : Prop :=
  ∀ T : ℝ, 0 ≤ T →
    IntervalIntegrable (along (source f) z) volume 0 T ∧
      along f z T = f 0 z + ∫ s in (0 : ℝ)..T, along (source f) z s

/-- The representative at origin zero from the project's solution definition. -/
structure Mild (q : ℝ) (G : Orbit) (f : ℝ → Phase → ℝ) : Prop where
  measurable : Measurable (Function.uncurry f)
  represents : ∀ t : ℝ, 0 ≤ t → ∀ᵐ z, f t z = density q (G t.toNNReal) z
  paths : ∀ᵐ z, MildPath f z

theorem exists_mild (h : solution q G) : ∃ f, Mild q G f := by
  have h0 := h.2.2 0 0
  rw [show translate 0 (tailOrbit G 0) = G by funext t; simp [translate, tailOrbit, shift_zero]] at h0
  obtain ⟨f, hm, hr, hp⟩ := h0
  refine ⟨f, hm, fun t ht => ?_, ?_⟩
  · simpa only [Real.coe_toNNReal _ ht] using hr t.toNNReal
  · filter_upwards [hp] with z hz
    intro t ht
    exact hz ⟨t,ht⟩

theorem MildPath.continuous {z : Phase} (hz : MildPath f z) (T : ℝ) (hT : 0 ≤ T) :
    ContinuousOn (along f z) (Icc 0 T) := by
  have h := (hz T hT).1.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hc := h.continuousOn
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr (fun s hs => (hz s hs.1).2)

/-- Product rule integrated along one absolutely continuous characteristic.
The time derivative of the density is only available almost everywhere. -/
theorem product_rule {u du : ℝ → ℂ} {b : ℝ → ℝ} {T : ℝ} (a : ℝ)
    (hu : ∀ s, HasDerivAt u (du s) s) (hd : Continuous du)
    (hb : IntervalIntegrable b volume 0 T) :
    let v := fun s => a + ∫ r in (0 : ℝ)..s, b r
    v T • u T - a • u 0 =
      ∫ s in (0 : ℝ)..T, v s • du s + b s • u s := by
  intro v
  have hconst : AbsolutelyContinuousOnInterval (fun _ => a) 0 T :=
    contDiffOn_const.absolutelyContinuousOnInterval
  have hv : AbsolutelyContinuousOnInterval v 0 T :=
    hconst.add (hb.absolutelyContinuousOnInterval_intervalIntegral (by simp))
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
  have hi : IntervalIntegrable (fun s => v s • du s + b s • u s) volume 0 T :=
    (hv.continuousOn.smul hd.continuousOn).intervalIntegrable.add
      (hb.smul_continuousOn hc.continuousOn)
  have proj (L : ℂ →L[ℝ] ℝ) :
      L (v T • u T - a • u 0) =
        L (∫ s in (0 : ℝ)..T, v s • du s + b s • u s) := by
    let w := fun s => L (u s)
    have hw (s : ℝ) : HasDerivAt w (L (du s)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (hu s)
    have hw' : ContDiff ℝ 1 w := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun s => (hw s).differentiableAt, ?_⟩
      rw [show deriv w = fun s => L (du s) from funext fun s => (hw s).deriv]
      exact L.continuous.comp hd
    have hprod := hw'.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hv
    have vzero : v 0 = a := by simp [v]
    rw [← L.intervalIntegral_comp_comm hi, map_sub, map_smul, map_smul]
    rw [vzero, mul_comm (w T), mul_comm (w 0)] at hprod
    refine hprod.symm.trans ?_
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb.ae_hasDerivAt_integral] with s hs hst
    have hvs : HasDerivAt v (b s) s :=
      (hs (uIoc_subset_uIcc hst) 0 (by simp)).const_add a
    rw [(hw s).deriv, hvs.deriv, map_add, map_smul, map_smul]
    simp only [w, smul_eq_mul]
    ring
  exact Complex.ext (proj Complex.reCLM) (proj Complex.imCLM)

theorem continuous_stream (k : Wave) (j : Fin 5) (z : Phase) :
    Continuous fun t => stream k j (flow t z) := by
  simp only [stream, character_flow]
  dsimp only [flow]
  fun_prop

def rate (f : ℝ → Phase → ℝ) (k : Wave) (j : Fin 5) (t : ℝ) (z : Phase) : ℂ :=
  f t z • stream k j z + source f t z • test k j z

theorem MildPath.balance {z : Phase} (hz : MildPath f z)
    (k : Wave) (j : Fin 5) (T : ℝ) (hT : 0 ≤ T) :
    along f z T • test k j (flow T z) - f 0 z • test k j z =
      ∫ s in (0 : ℝ)..T, rate f k j s (flow s z) := by
  have h := product_rule (f 0 z) (deriv_test k j z) (continuous_stream k j z) (hz T hT).1
  dsimp only at h
  rw [flow_zero] at h
  rw [(hz T hT).2, h]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  intro t ht
  dsimp only
  rw [← (hz t ht.1).2]
  rfl

theorem measurable_test (k : Wave) (j : Fin 5) : Measurable (test k j) :=
  ((Fluid.char_measurable k).comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp ((Fluid.measurable_test j).comp measurable_snd))

theorem measurable_stream (k : Wave) (j : Fin 5) : Measurable (stream k j) := by
  have := Fluid.char_measurable k
  have := Fluid.measurable_test j
  unfold stream
  fun_prop

theorem measurable_rate (hf : Measurable (Function.uncurry f)) (k : Wave) (j : Fin 5) :
    Measurable (Function.uncurry (rate f k j)) :=
  (hf.smul ((measurable_stream k j).comp measurable_snd)).add
    ((measurable_source hf).smul ((measurable_test k j).comp measurable_snd))

theorem density_bound (q : ℝ) (g : Gas) :
    ∀ᵐ z, |density q g z| * bracket z.2 ^ q ≤ ‖g‖ := by
  have he : ∀ᵐ z, ‖g z‖ₑ ≤ eLpNorm g ∞ volume := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
    exact ae_le_eLpNormEssSup
  filter_upwards [he] with z hz
  have hp := Real.rpow_pos_of_pos (bracket_pos z.2) q
  rw [density, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne', Lp.norm_def]
  simpa using ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hz

def Weighted (q A : ℝ) (g : Phase → ℝ) : Prop :=
  ∀ᵐ z, 0 ≤ g z ∧ |g z| * bracket z.2 ^ q ≤ A

theorem Mild.weighted (hf : Mild q G f) (h : solution q G) (T : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Icc 0 T, Weighted q A (f t) := by
  obtain ⟨A,hA⟩ := h.2.1 T.toNNReal
  refine ⟨A, (norm_nonneg _).trans (hA _ le_rfl), fun t ht => ?_⟩
  unfold Weighted
  filter_upwards [hf.represents t ht.1, density_bound q (G t.toNNReal), h.1 t.toNNReal]
    with z hz hb hn
  rw [hz]
  exact ⟨div_nonneg hn (Real.rpow_nonneg (bracket_pos z.2).le _),
    hb.trans (hA _ (Real.toNNReal_mono ht.2))⟩

def major (q A : ℝ) (z : Phase) : ℝ :=
  (3 * A) * ((1 + ‖z.2‖ ^ 3) / bracket z.2 ^ q)

theorem integrable_major (hq : 6 < q) (A : ℝ) : Integrable (major q A) :=
  (integrable_const (μ := (volume : Measure Box)) (3 * A)).mul_prod
    (MomentWeights.integrable_cubic q hq)

private theorem le_major {A : ℝ} (hA : 0 ≤ A) (z : Phase) (u : ℂ)
    (hu : ‖u‖ * bracket z.2 ^ q ≤ A * (1 + ‖z.2‖) * (1 + ‖z.2‖ ^ 2)) :
    ‖u‖ ≤ major q A z := by
  rw [major, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _)]
  refine hu.trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Fluid.cubic_bound _ (norm_nonneg z.2)) hA).trans_eq (by ring)

theorem test_norm (k : Wave) (j : Fin 5) (z : Phase) : ‖test k j z‖ ≤ 1 + ‖z.2‖ ^ 2 := by
  rw [test, norm_mul, Fluid.char_norm, one_mul, Complex.norm_real]
  exact Fluid.bound_test _ _

theorem stream_norm (k : Wave) (j : Fin 5) (z : Phase) :
    ‖stream k j z‖ ≤ ‖frequencyVector k‖ * (1 + ‖z.2‖) * (1 + ‖z.2‖ ^ 2) := by
  rw [stream, norm_mul, norm_mul, norm_neg, Complex.norm_I, Fluid.char_norm, one_mul, one_mul,
    Complex.norm_real, norm_mul]
  exact mul_le_mul ((norm_inner_le_norm (𝕜 := ℝ) (frequencyVector k) z.2).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))
    (Fluid.bound_test _ _) (norm_nonneg _) (by positivity)

variable {A C : ℝ} {g : Phase → ℝ}

theorem Weighted.test_bound (hg : Weighted q A g) (hA : 0 ≤ A) (k : Wave) (j : Fin 5) :
    ∀ᵐ z, ‖g z • test k j z‖ ≤ major q A z := by
  filter_upwards [hg] with z hz
  apply le_major hA
  rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
  exact mul_le_mul (hz.2.trans (le_mul_of_one_le_right hA (by simp)))
    (test_norm _ _ _) (norm_nonneg _) (by positivity)

theorem Weighted.stream_bound (hg : Weighted q A g) (hA : 0 ≤ A) (k : Wave) (j : Fin 5) :
    ∀ᵐ z, ‖g z • stream k j z‖ ≤ major q (A * ‖frequencyVector k‖) z := by
  filter_upwards [hg] with z hz
  apply le_major (mul_nonneg hA (norm_nonneg _))
  rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
  exact (mul_le_mul hz.2 (stream_norm k j z) (norm_nonneg _) hA).trans_eq (by ring)

theorem Weighted.slices (hg : Weighted q A g) :
    ∀ᵐ x : Box, ∀ᵐ v : Velocity, 0 ≤ g (x,v) ∧ |g (x,v)| * bracket v ^ q ≤ A :=
  ae_ae_of_ae_prod (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
    (p := fun z => 0 ≤ g z ∧ |g z| * bracket z.2 ^ q ≤ A) hg

private theorem measurable_at_time {α : Type} [MeasurableSpace α] {u : ℝ → Phase → α}
    (hu : Measurable (Function.uncurry u)) (t : ℝ) : Measurable (u t) :=
  hu.comp (measurable_prodMk_left (x := t))

theorem measurable_source_at (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable (source f t) :=
  measurable_at_time (u := source f) (measurable_source hf) t

theorem Bounds.phase (hb : Bounds q C) (hf : Measurable (Function.uncurry f))
    (t : ℝ) (ht : Weighted q A (f t)) (hA : 0 ≤ A) :
    ∀ᵐ z : Phase, |source f t z| * bracket z.2 ^ q ≤ C * A ^ 2 * bracket z.2 := by
  have hm : Measurable (f t) := hf.comp (measurable_prodMk_left (x := t))
  have hs := measurable_source_at hf t
  have hbr : Measurable (fun z : Phase => bracket z.2) := by unfold bracket; fun_prop
  refine (ae_prod_iff_ae_ae (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
    (p := fun z => |source f t z| * bracket z.2 ^ q ≤ C * A ^ 2 * bracket z.2) ?_).mpr ?_
  · exact measurableSet_le (hs.abs.mul (hbr.pow_const q)) (measurable_const.mul hbr)
  filter_upwards [ht.slices] with x hx
  exact hb (fun v => f t (x,v)) A (hm.comp (measurable_prodMk_left (x := x))) hA hx

theorem source_bound (hC : 0 ≤ C) (hb : Bounds q C) (hf : Measurable (Function.uncurry f))
    (t : ℝ) (ht : Weighted q A (f t)) (hA : 0 ≤ A) (k : Wave) (j : Fin 5) :
    ∀ᵐ z, ‖source f t z • test k j z‖ ≤ major q (C * A ^ 2) z := by
  filter_upwards [hb.phase hf t ht hA] with z hz
  have hp : 0 ≤ C * A ^ 2 := by positivity
  have hv : bracket z.2 ≤ 1 + ‖z.2‖ := by
    rw [bracket, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [norm_nonneg z.2]⟩
  apply le_major hp
  rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
  exact mul_le_mul (hz.trans (mul_le_mul_of_nonneg_left hv hp))
    (test_norm _ _ _) (norm_nonneg _) (by positivity)

theorem integral_source (inv : CollisionInvariants q) (hf : Measurable (Function.uncurry f))
    (t : ℝ) (ht : Weighted q A (f t)) (hA : 0 ≤ A) (k : Wave) (j : Fin 5)
    (hi : Integrable (fun z => source f t z • test k j z)) :
    (∫ z, source f t z • test k j z) = 0 := by
  have hm : Measurable (f t) := hf.comp measurable_prodMk_left
  refine (integral_prod _ hi).trans ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ht.slices] with x hx
  have hv := inv (fun v => f t (x,v)) A (hm.comp measurable_prodMk_left) hA hx j
  calc
    _ = ∫ v, (invariantTest v j * source f t (x,v)) • character k x := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [test, Complex.real_smul, Complex.ofReal_mul]
      ring
    _ = 0 := by
      rw [integral_smul_const]
      change (∫ v, invariantTest v j * collision (fun w => f t (x,w)) (fun w => f t (x,w)) v)
        • character k x = 0
      rw [hv, zero_smul]

variable {K : Finset Wave}

theorem Mild.moment_eq (hf : Mild q G f) (k : ↥K) (j : Fin 5) (t : ℝ) (ht : 0 ≤ t) :
    moments q K (G t.toNNReal) k j = ∫ z, along f z t • test k.val j (flow t z) := by
  have hm : Measurable (f t) := hf.measurable.comp measurable_prodMk_left
  refine Eq.trans ?_ (integral_flow t (fun z => f t z • test k.val j z)
    (hm.smul (measurable_test _ _))).symm
  apply integral_congr_ae
  filter_upwards [hf.represents t ht] with z hz
  simp only [test, hz, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem Mild.flux_eq (hf : Mild q G f) (k : ↥K) (j : Fin 5) (t : ℝ) (ht : 0 ≤ t) :
    flux q K (G t.toNNReal) k j = ∫ z, f t z • stream k.val j z := by
  apply integral_congr_ae
  filter_upwards [hf.represents t ht] with z hz
  simp only [stream, hz, Complex.real_smul, Complex.ofReal_mul]
  ring

theorem Mild.rate_eq (hf : Mild q G f) (hq : 6 < q) (inv : CollisionInvariants q)
    (hC : 0 ≤ C) (hb : Bounds q C) (hA : 0 ≤ A) (k : ↥K) (j : Fin 5)
    (t : ℝ) (ht : 0 ≤ t) (hw : Weighted q A (f t)) :
    flux q K (G t.toNNReal) k j = ∫ z, rate f k.val j t (flow t z) := by
  have hm : Measurable (f t) := hf.measurable.comp measurable_prodMk_left
  have hs := measurable_source_at hf.measurable t
  have hi : Integrable (fun z => f t z • stream k.val j z) :=
    (integrable_major hq (A * ‖frequencyVector k.val‖)).mono'
      (hm.smul (measurable_stream k.val j)).aestronglyMeasurable (hw.stream_bound hA k.val j)
  have hi' : Integrable (fun z => source f t z • test k.val j z) :=
    (integrable_major hq (C * A ^ 2)).mono' (hs.smul (measurable_test k.val j)).aestronglyMeasurable
      (source_bound hC hb hf.measurable t hw hA k.val j)
  have hr : Measurable (rate f k.val j t) :=
    measurable_at_time (measurable_rate hf.measurable k.val j) t
  refine Eq.trans ?_ (integral_flow t _ hr).symm
  unfold rate
  rw [integral_add hi hi', integral_source inv hf.measurable t hw hA k.val j hi', add_zero]
  exact hf.flux_eq k j t ht

theorem integrable_rate (hf : Measurable (Function.uncurry f)) (hq : 6 < q)
    (hC : 0 ≤ C) (hb : Bounds q C) (hA : 0 ≤ A) (k : Wave) (j : Fin 5)
    (T : ℝ) (hT : 0 ≤ T) (hw : ∀ t ∈ Icc 0 T, Weighted q A (f t)) :
    Integrable (Function.uncurry fun t z => rate f k j t (flow t z))
      ((volume.restrict (uIoc 0 T)).prod volume) := by
  let B := fun z => major q (A * ‖frequencyVector k‖) z + major q (C * A ^ 2) z
  let U := fun p : ℝ × Phase => rate f k j p.1 (flow p.1 p.2)
  have hm : Measurable U := (measurable_rate hf k j).comp
    (measurable_fst.prodMk continuous_flow.measurable)
  have hi : Integrable B := (integrable_major hq _).add (integrable_major hq _)
  have hmB : Measurable B := by unfold B major bracket; fun_prop
  rw [uIoc_of_le hT]
  have h1 := integrable_const (μ := volume.restrict (Ioc 0 T)) (1 : ℝ)
  refine (h1.mul_prod hi).mono' hm.aestronglyMeasurable ?_
  refine (ae_prod_iff_ae_ae (p := fun p => ‖U p‖ ≤ 1 * B p.2)
    (measurableSet_le hm.norm (measurable_const.mul (hmB.comp measurable_snd)))).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hw' := hw t ⟨ht.1.le,ht.2⟩
  have hmp := (flow_preserves t).quasiMeasurePreserving
  filter_upwards [hmp.ae (hw'.stream_bound hA k j),
    hmp.ae (source_bound hC hb hf t hw' hA k j)] with z hs hc
  rw [one_mul]
  exact (norm_add_le _ _).trans (add_le_add hs hc)

theorem Mild.integrable_moment (hf : Mild q G f) (hq : 6 < q)
    (k : Wave) (j : Fin 5) (t : ℝ) (hw : Weighted q A (f t)) (hA : 0 ≤ A) :
    Integrable (fun z => along f z t • test k j (flow t z)) := by
  have hm : Measurable (f t) := hf.measurable.comp (measurable_prodMk_left (x := t))
  have hi : Integrable (fun z => f t z • test k j z) :=
    (integrable_major hq A).mono' (hm.smul (measurable_test k j)).aestronglyMeasurable
      (hw.test_bound hA k j)
  exact ((flow_preserves t).integrable_comp hi.aestronglyMeasurable).mpr hi

/-- Fourier balance, before differentiation. The collision term vanishes at each time. -/
theorem Mild.balance (hf : Mild q G f) (h : solution q G) (hq : 6 < q)
    (inv : CollisionInvariants q) (bound : CollisionBound q)
    (k : ↥K) (j : Fin 5) (T : ℝ) (hT : 0 ≤ T) :
    moments q K (G T.toNNReal) k j - moments q K (G (0 : ℝ).toNNReal) k j =
      ∫ t in (0 : ℝ)..T, flux q K (G t.toNNReal) k j := by
  obtain ⟨A,hA,hw⟩ := hf.weighted h T
  obtain ⟨C,hC,hb⟩ := bound
  have hi := integrable_rate hf.measurable hq hC hb hA k.val j T hT hw
  have h0 := hf.integrable_moment hq k.val j 0 (hw 0 ⟨le_rfl,hT⟩) hA
  have he := hf.integrable_moment hq k.val j T (hw T ⟨hT,le_rfl⟩) hA
  rw [hf.moment_eq k j T hT, hf.moment_eq k j 0 le_rfl, ← integral_sub he h0]
  refine Eq.trans ?_ ((intervalIntegral_integral_swap hi).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hf.paths] with z hz
    simpa only [along, flow_zero] using hz.balance k.val j T hT
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    exact fun t ht => (hf.rate_eq hq inv hC hb hA k j t ht.1 (hw t ht)).symm

/-- The bound may have a different exceptional set at each time. Dominated
convergence is applied after transport, where almost every path is continuous. -/
private theorem Mild.continuous_pairing (hf : Mild q G f) (h : solution q G) (hq : 6 < q)
    (H : ℝ≥0 → ℂ) (u : Phase → ℂ) (hu : Measurable u)
    (hu' : ∀ z, Continuous fun t => u (flow t z))
    (hpair : ∀ t : ℝ, 0 ≤ t → H t.toNNReal = ∫ z, along f z t • u (flow t z))
    (B : ℝ → ℝ) (hb : ∀ {A : ℝ} {g : Phase → ℝ}, Weighted q A g → 0 ≤ A →
      ∀ᵐ z, ‖g z • u z‖ ≤ major q (B A) z) :
    Continuous (fun t : ℝ => H t.toNNReal) := by
  let U := fun (t : ℝ) (z : Phase) => along f z t • u (flow t z)
  have hcT (T : ℝ) (hT : 0 ≤ T) :
      ContinuousOn (fun t : ℝ => H t.toNNReal) (Icc 0 T) := by
    obtain ⟨A,hA,hw⟩ := hf.weighted h T
    have he : EqOn (fun t : ℝ => H t.toNNReal) (fun t => ∫ z, U t z) (Icc 0 T) :=
      fun t ht => hpair t ht.1
    apply ContinuousOn.congr _ he
    refine continuousOn_of_dominated (F := U) ?_ ?_ (integrable_major hq (B A)) ?_
    · intro t _
      have hm := (measurable_at_time hf.measurable t).smul hu
      exact (hm.comp (flow_preserves t).measurable).aestronglyMeasurable
    · intro t ht
      exact (flow_preserves t).quasiMeasurePreserving.ae (hb (hw t ht) hA)
    · filter_upwards [hf.paths] with z hz
      exact (hz.continuous T hT).smul (hu' z).continuousOn
  have hc : ContinuousOn (fun t : ℝ => H t.toNNReal) (Ici 0) := by
    intro t ht
    have h0 : 0 ≤ t := ht
    have h1 := hcT (t+1) (by linarith)
    apply (h1 t ⟨h0,by linarith⟩).mono_of_mem_nhdsWithin
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t+1), Iio_mem_nhds (by linarith), fun _ hx => ⟨hx.2, le_of_lt hx.1⟩⟩
  have hproj : Continuous (fun t : ℝ => (t.toNNReal : ℝ)) := by fun_prop
  simpa only [Function.comp_def, Real.toNNReal_coe] using
    hc.comp_continuous hproj (fun t => t.toNNReal.coe_nonneg)

theorem continuous_flux (hq : 6 < q) (h : solution q G) (k : ↥K) (j : Fin 5) :
    Continuous (fun t : ℝ => flux q K (G t.toNNReal) k j) := by
  obtain ⟨f,hf⟩ := exists_mild h
  refine hf.continuous_pairing h hq (fun t => flux q K (G t) k j) (stream k.val j)
    (measurable_stream _ _) (continuous_stream _ _) ?_ (fun A => A * ‖frequencyVector k.val‖)
    (fun hw hA => hw.stream_bound hA k.val j)
  intro t ht
  have hm := (measurable_at_time hf.measurable t).smul (measurable_stream k.val j)
  exact (hf.flux_eq k j t ht).trans (integral_flow t _ hm).symm

/-- Time continuity of both finite fields follows from the mild solution
alone, before using the two velocity-space inputs. -/
theorem time_continuity (hq : 6 < q) (h : solution q G) (K : Finset Wave) :
    Continuous (fun t : ℝ => moments q K (G t.toNNReal)) ∧
    Continuous (fun t : ℝ => flux q K (G t.toNNReal)) := by
  refine ⟨continuous_pi fun k => continuous_pi fun j => ?_,
    continuous_pi fun k => continuous_pi fun j => continuous_flux hq h k j⟩
  obtain ⟨f,hf⟩ := exists_mild h
  exact hf.continuous_pairing h hq (fun t => moments q K (G t) k j) (test k.val j)
    (measurable_test _ _)
    (fun z => continuous_iff_continuousAt.mpr fun t => (deriv_test k.val j z t).continuousAt)
    (hf.moment_eq k j) id (fun hw hA => hw.test_bound hA k.val j)

/-- Every mild solution has the stated moment derivatives, including the
right derivative at the initial time. No continuity into the weighted
essential supremum space is required. -/
theorem solution_conserves_of_diagonal (hq : 6 < q) (inv : CollisionInvariants q)
    (bound : CollisionBound q) (K : Finset Wave) :
    ∀ G, solution q G → conserves q K G := by
  intro G h t ht
  obtain ⟨f,hf⟩ := exists_mild h
  apply hasDerivWithinAt_pi.mpr
  intro k
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hc := continuous_flux hq h k j
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (s : ℝ) (hs : 0 ≤ s) : moments q K (G s.toNNReal) k j =
      moments q K (G (0 : ℝ).toNNReal) k j +
        ∫ r in (0 : ℝ)..s, flux q K (G r.toNNReal) k j :=
    sub_eq_iff_eq_add'.mp (hf.balance h hq inv bound k j s hs)
  exact (hd.const_add (moments q K (G (0 : ℝ).toNNReal) k j)).hasDerivWithinAt.congr
    (fun s hs => he s hs) (he t ht)

/-- The required conservation law from the classical velocity identity
and the full gain and loss bound printed in §1.4. -/
theorem solution_conserves (hq : 6 < q) (inv : CollisionInvariants q)
    (bound : CompanionBound q) (K : Finset Wave) :
    ∀ G, solution q G → conserves q K G :=
  solution_conserves_of_diagonal hq inv bound.diagonal K

open Fluid

/-- Proposition 2.7 with the conservation premise of Fluid.determination
discharged for the actual mild kinetic equation. -/
theorem determination (p : Constants) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (q γ : ℝ) (i : E →L[ℝ] Gas),
      6 < q → γ ≤ cStar * ρ → SlowEstimates p q ρ γ i →
      CollisionInvariants q → CompanionBound q →
      (∀ x k, active q (i x) k → k ∈ K) ∧
      Function.Injective (fun x => moments q K (i x)) ∧
      ∃ (D : Fields K →L[ℝ] E) (η : ℝ), 0 < η ∧
        (∀ x, D (moments q K (i x)) = x) ∧
        ∀ (M : Gas) (h : E → Gas) (δ : ℝ),
          (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
            ‖h x - h y‖ ≤ η * ‖x - y‖) → closedLaw q (graphSet M i h δ) K D := by
  obtain ⟨cStar, hc, H⟩ := Fluid.determination p
  refine ⟨cStar, hc, ?_⟩
  intro ρ hρ
  obtain ⟨K,hK⟩ := H ρ hρ
  refine ⟨K, ?_⟩
  intro E _ _ _ q γ i hq hγ he inv bound
  exact hK q γ i hq hγ he (solution_conserves hq inv bound K)

/-- Conservation of the velocity sum and of kinetic energy gives equality
for each of the five collision invariants. -/
theorem test_sum {a b v w : Velocity} (momentum : ∀ i : Fin 3, a i + b i = v i + w i)
    (energy : ‖a‖^2 + ‖b‖^2 = ‖v‖^2 + ‖w‖^2) (j : Fin 5) :
    invariantTest a j + invariantTest b j = invariantTest v j + invariantTest w j := by
  fin_cases j <;> simp [invariantTest, momentum, energy]

end ExactFluid.Conservation
end
