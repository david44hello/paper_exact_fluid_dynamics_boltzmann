-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib
public import ExactFluid.Kinetic
public import ExactFluid.Memory

@[expose] public section

namespace ExactFluid.MemoryPDE

/-!
# Whole-space fading memory for hard spheres
Version 1.00. Polynomial weights, measurable trajectories and characteristic equations.

The time supremum is pointwise. Spatial and velocity suprema are essential.
Both the state and the source are stored in weighted coordinates in `Field`.

## Entry points

* `proposition31_of_duhamel` takes the companion velocity estimates `R1`
  (q > 6, absolute convergence and the bilinear estimate) and `GainLarge`
  (nonnegative inputs only), plus `GaussianDecay` and `DuhamelLaw` for
  the same damped flow S₁. The latter two are the remaining linear analysis.
  The former gives exponential decay for initial data in X. The latter
  supplies measurable propagation and the zero-datum characteristic identity.
  `proposition31_uniform` packages the result over all windows.
* `proposition31` instead accepts the inhomogeneous estimate
  `GaussianResponse` directly. `linear_of_gaussian` isolates the linear
  polynomial-space result. `linear_bounds_of_core` suffices if a Gaussian
  response is available only for the low-velocity output of K minus P.
* `FadingMemory` states all conclusions for one functional, including
  the true Boltzmann equation for M + f and reconstruction using its
  five local moments. The constants are chosen before the window.

The proof constructs the continuous bilinear map on weighted L∞ by a.e.
congruence. It derives the Maxwellian identities, the frequency lower
bound, the moment estimates and the cutoff, constructs the free solution
and the W path by contraction, and adds the compact-source correction.
The time-weighted characteristic bound also gives homogeneous uniqueness.
`Memory.System` then handles the nonlinear contraction and absorption.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

local notation "FunctionRep" => (ℝ × Point → ℝ)

theorem finiteWindow {T : ℝ} (h : 0 < T) : Window (Ico 0 T) where
  start := ⟨le_rfl, h⟩
  nonneg t := t.property.1
  past t _ hr := ⟨hr.1, lt_of_le_of_lt hr.2 t.property.2⟩
  measurable := measurableSet_Ico

theorem infiniteWindow : Window (Ici (0 : ℝ)) where
  start := le_rfl
  nonneg t := t.property
  past _ _ hr := hr.1
  measurable := measurableSet_Ici

variable {I : Set ℝ}

theorem field_ae_le (x : Field) : ∀ᵐ z : Point, ‖x z‖ ≤ ‖x‖ := by
  rw [Lp.norm_def, toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top (Lp.memLp x)

theorem ae_tendsto_field {u : ℕ → Field} {x : Field} (h : Tendsto u atTop (𝓝 x)) :
    ∀ᵐ z : Point, Tendsto (fun n => u n z) atTop (𝓝 (x z)) := by
  have ha : ∀ n : ℕ, ∀ᵐ z : Point, dist (u n z) (x z) ≤ dist (u n) x := by
    intro n
    filter_upwards [field_ae_le (u n - x), Lp.coeFn_sub (u n) x] with z hz he
    rw [dist_eq_norm, dist_eq_norm]
    rw [he] at hz
    exact hz
  filter_upwards [ae_all_iff.mpr ha] with z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hz (tendsto_iff_dist_tendsto_zero.mp h)

/-- Uniform convergence in the time supremum space gives a measurable
representative by taking a single pointwise limsup. For each time the
exceptional set is allowed to depend on that time. -/
theorem paths_closed (I : Set ℝ) : IsClosed (paths I : Set (Bounded I)) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  choose f hf using (show ∀ n : ℕ, Joint (fun t => u n t) from hu)
  refine ⟨fun a => limsup (fun n => f n a) atTop,
    Measurable.limsup (fun n => (hf n).1), fun t => ?_⟩
  have ht : Tendsto (fun n => u n t) atTop (𝓝 (x t)) :=
    ((lp.evalCLM ℝ (fun _ : I => Field) ∞ t).continuous.tendsto x).comp hx
  filter_upwards [ae_all_iff.mpr (fun n => (hf n).2 t), ae_tendsto_field ht] with z hz he
  simpa only [hz] using he.limsup_eq

instance pathComplete (I : Set ℝ) : CompleteSpace (Path I) :=
  (paths_closed I).isComplete.completeSpace_coe

theorem path_le (W : Window I) (g : Path I) (b : ℝ) (h : ∀ t, ‖ev t g‖ ≤ b) :
    ‖g‖ ≤ b := by
  let : Nonempty I := ⟨⟨0, W.start⟩⟩
  exact lp.norm_le_of_forall_le' b h

/-- Admissible sources have the same time regularity as paths. -/
def sources (I : Set ℝ) : Submodule ℝ (I → Field) where
  carrier := {u | Joint u ∧ ∃ b : ℝ, ∀ t, ‖u t‖ ≤ b}
  zero_mem' := ⟨joint_zero, 0, fun _ => norm_zero.le⟩
  add_mem' := by
    rintro u v ⟨hu, b, hb⟩ ⟨hv, c, hc⟩
    exact ⟨hu.add hv, b + c, fun t => (norm_add_le _ _).trans (add_le_add (hb t) (hc t))⟩
  smul_mem' := by
    rintro c u ⟨hu, b, hb⟩
    refine ⟨hu.smul c, ‖c‖ * b, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)

/-! ## Coordinates and the physical operators -/

theorem poly_pos (q : ℝ) (v : Velocity) : 0 < poly q v :=
  Real.rpow_pos_of_pos (bracket_pos v) _

@[fun_prop] theorem measurable_poly (q : ℝ) : Measurable (poly q) := by
  unfold poly bracket
  fun_prop

@[fun_prop] theorem measurable_maxwell (m : Maxwell) : Measurable m.value := by
  unfold Maxwell.value
  fun_prop

theorem integral_meas {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure B} [SFinite μ] {f : A → B → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => ∫ b, f a b ∂μ :=
  hf.stronglyMeasurable.integral_prod_right.measurable

@[fun_prop] theorem measurable_nu (m : Maxwell) : Measurable (nu m) := by
  unfold nu collisionRate
  apply integral_meas
  unfold Function.uncurry
  fun_prop

def sourceValue (q : ℝ) (m : Maxwell) (N : Field) (z : Point) : ℝ :=
  N z * nu m z.2 / poly q z.2

def SourceRep (q : ℝ) (m : Maxwell) (u : I → Field) (n : FunctionRep) : Prop :=
  Measurable n ∧ ∀ t : I, ∀ᵐ z : Point, n (t.val, z) = sourceValue q m (u t) z

theorem state_rep (q : ℝ) (g : Path I) :
    ∃ f, StateRep q (fun t => ev t g) f := by
  obtain ⟨u, hm, hu⟩ := joint_ev g
  refine ⟨fun a => u a / poly q a.2.2, by fun_prop, fun t => ?_⟩
  filter_upwards [hu t] with z hz
  simp only [hz, physical]

theorem source_rep (q : ℝ) (m : Maxwell) (N : sources I) :
    ∃ n, SourceRep q m N.val n := by
  obtain ⟨u, hm, hu⟩ := N.property.1
  refine ⟨fun a => u a * nu m a.2.2 / poly q a.2.2, by fun_prop, fun t => ?_⟩
  filter_upwards [hu t] with z hz
  simp only [hz, sourceValue]

@[fun_prop] theorem measurable_background (m : Maxwell) : Measurable (background m) := by
  unfold background
  fun_prop

@[fun_prop] theorem measurable_projection (m : Maxwell) {f : FunctionRep}
    (hf : Measurable f) : Measurable (projection m f) := by
  have hm : ∀ k : Velocity → ℝ, Measurable k →
      Measurable (fun a : ℝ × Point => ∫ w, k w * slice f a w) := by
    intro k hk
    apply integral_meas
    unfold Function.uncurry slice
    fun_prop
  have h0 : Measurable (fun a : ℝ × Point => ∫ w, slice f a w) := by
    apply integral_meas
    unfold Function.uncurry slice
    fun_prop
  have hi := fun i : Fin 3 => hm (fun w => (w - m.mean) i) (by fun_prop)
  have he := hm (fun w => ‖w - m.mean‖ ^ 2 / m.temperature - 3) (by fun_prop)
  unfold projection localP
  fun_prop

theorem sphere_sfinite : SFinite uniformSphere := by
  unfold uniformSphere
  infer_instance

@[fun_prop] theorem measurable_collide {f h : FunctionRep}
    (hf : Measurable f) (hh : Measurable h) : Measurable (collide f h) := by
  let : SFinite uniformSphere := sphere_sfinite
  have hr : ∀ u : FunctionRep, Measurable u →
      Measurable (fun a : ℝ × Point => collisionRate (slice u a) a.2.2) := by
    intro u hu
    unfold collisionRate
    apply integral_meas
    unfold Function.uncurry slice
    fun_prop
  have hg : Measurable (fun a : ℝ × Point => gain (slice f a) (slice h a) a.2.2) := by
    unfold gain
    apply Measurable.const_mul
    apply integral_meas
    unfold Function.uncurry
    apply integral_meas
    unfold Function.uncurry slice
    fun_prop
  have hrf := hr f hf
  have hrh := hr h hh
  unfold collide collision
  exact hg.sub (((hf.mul hrh).add (hh.mul hrf)).div_const _)

/-! ## From the companion estimate to an operator on equivalence classes -/

/-- Lower comparison with the actual Maxwellian frequency. -/
structure Frequency (m : Maxwell) where
  c : ℝ
  pos : 0 < c
  lower : ∀ v, c * bracket v ≤ nu m v

variable {q : ℝ} {m : Maxwell}

theorem Frequency.nu_pos (F : Frequency m) (v : Velocity) : 0 < nu m v :=
  (mul_pos F.pos (bracket_pos v)).trans_le (F.lower v)

theorem Frequency.min_rate (F : Frequency m) (v : Velocity) : F.c ≤ nu m v := by
  have h : 1 ≤ bracket v := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖v‖])
  exact (le_mul_of_one_le_right F.pos.le h).trans (F.lower v)

theorem collision_symm (f g : Velocity → ℝ) (v : Velocity) :
    collision f g v = collision g f v := by
  have hg : gain f g v = gain g f v := by
    unfold gain
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    apply integral_congr_ae
    filter_upwards with σ
    dsimp
    rw [add_comm (_ * _) (_ * _)]
  unfold collision
  rw [hg, add_comm (f v * _)]

theorem collision_add_left {f g h : Velocity → ℝ} {v : Velocity}
    (hf : Converges f h v) (hg : Converges g h v) :
    collision (f + g) h v = collision f h v + collision g h v := by
  have ha : angular (f + g) h v =ᵐ[volume] angular f h v + angular g h v := by
    filter_upwards [hf.inner, hg.inner] with w hw hw'
    simp only [Pi.add_apply, angular]
    rw [← integral_add hw hw']
    apply integral_congr_ae
    filter_upwards with σ
    simp only [kernel, Pi.add_apply]
    ring
  have hb : gain (f + g) h v = gain f h v + gain g h v := by
    change (1 / 2 : ℝ) * (∫ w, angular (f + g) h v w) =
      1 / 2 * (∫ w, angular f h v w) + 1 / 2 * (∫ w, angular g h v w)
    rw [integral_congr_ae ha]
    simp only [Pi.add_apply, integral_add hf.outer hg.outer, mul_add]
  have hl : collisionRate (f + g) v = collisionRate f v + collisionRate g v := by
    unfold collisionRate
    rw [← integral_add hf.loss hg.loss]
    simp only [Pi.add_apply, mul_add]
  unfold collision
  rw [hb, hl, Pi.add_apply]
  ring

theorem collision_smul_left (f h : Velocity → ℝ) (v : Velocity) (c : ℝ) :
    collision (c • f) h v = c * collision f h v := by
  have ha : ∀ w, angular (c • f) h v w = c * angular f h v w := by
    intro w
    unfold angular
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [kernel, Pi.smul_apply, smul_eq_mul]
    ring
  have hb : gain (c • f) h v = c * gain f h v := by
    change 1 / 2 * (∫ w, angular (c • f) h v w) = c * (1 / 2 * (∫ w, angular f h v w))
    simp only [ha, integral_const_mul]
    ring
  have hl : collisionRate (c • f) v = c * collisionRate f v := by
    unfold collisionRate
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold collision
  rw [hb, hl, Pi.smul_apply, smul_eq_mul]
  ring

/-- An a.e. null input has a.e. null output. Use the zero norm bound on
the difference before descending to the quotient. -/
theorem R1.congr_left (R : R1 q) {f g h : Velocity → ℝ} {a b : ℝ}
    (hf : Measurable f) (hg : Weighted q a g) (hh : Weighted q b h)
    (he : f =ᵐ[volume] g) : collision f h =ᵐ[volume] collision g h := by
  have hz : Weighted q 0 (f - g) := by
    refine ⟨hf.sub hg.1, ?_⟩
    filter_upwards [he] with v hv
    simp [hv]
  filter_upwards [R.bound hz hh, R.bound hg hh] with v hv hv'
  have hzero : collision (f - g) h v = 0 := by
    have hb := hv.2
    simp only [mul_zero, zero_mul] at hb
    exact abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hb (poly_pos q v))
  have hadd := collision_add_left hv.1 hv'.1
  rwa [sub_add_cancel, hzero, zero_add] at hadd

theorem R1.congr (R : R1 q) {f g h k : Velocity → ℝ} {a b : ℝ}
    (hf : Weighted q a f) (hg : Weighted q a g)
    (hh : Weighted q b h) (hk : Weighted q b k)
    (he : f =ᵐ[volume] g) (he' : h =ᵐ[volume] k) :
    collision f h =ᵐ[volume] collision g k := by
  filter_upwards [R.congr_left hf.1 hg hh he, R.congr_left hh.1 hk hg he'] with v h₁ h₂
  rw [h₁, collision_symm g h, h₂, collision_symm k g]

@[fun_prop] theorem measurable_physical (q : ℝ) (u : Field) : Measurable (physical q u) :=
  (Lp.stronglyMeasurable u).measurable.div ((measurable_poly q).comp measurable_snd)

theorem weighted_slice {u : Field} {f : Point → ℝ} (hf : Measurable f)
    (he : f =ᵐ[volume] physical q u) :
    ∀ᵐ x : Velocity, Weighted q ‖u‖ (fun w => f (x,w)) := by
  have hh : ∀ᵐ z : Point, |f z| * poly q z.2 ≤ ‖u‖ := by
    filter_upwards [he, field_ae_le u] with z hz hu
    rw [hz, physical, abs_div, abs_of_pos (poly_pos q _), div_mul_cancel₀ _ (poly_pos q _).ne']
    exact hu
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
  exact ⟨hf.comp (measurable_const.prodMk measurable_id), hx⟩

def rawQ (f g : Point → ℝ) (z : Point) :=
  collision (fun w => f (z.1, w)) (fun w => g (z.1, w)) z.2

@[fun_prop] theorem measurable_rawQ {f g : Point → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (rawQ f g) := by
  have hf' : Measurable (fun a : ℝ × Point => f a.2) := hf.comp measurable_snd
  have hg' : Measurable (fun a : ℝ × Point => g a.2) := hg.comp measurable_snd
  have hz : Measurable (fun z : Point => ((0 : ℝ), z)) := measurable_const.prodMk measurable_id
  have h := (measurable_collide hf' hg').comp hz
  simp only [Function.comp_def, collide] at h
  exact h

theorem ae_eq_of_slices {f g : Point → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ᵐ x : Velocity, ∀ᵐ v : Velocity, f (x,v) = g (x,v)) :
    f =ᵐ[volume] g :=
  (Measure.ae_prod_iff_ae_ae (p := fun z : Point => f z = g z)
    (measurableSet_eq_fun hf hg)).mpr ha

theorem rawQ_congr (R : R1 q) {u v : Field} {f g : Point → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] physical q u) (he' : g =ᵐ[volume] physical q v) :
    rawQ f g =ᵐ[volume] rawQ (physical q u) (physical q v) := by
  refine ae_eq_of_slices (measurable_rawQ hf hg)
    (measurable_rawQ (measurable_physical q u) (measurable_physical q v)) ?_
  filter_upwards [weighted_slice hf he, weighted_slice hg he',
    weighted_slice (measurable_physical q u) ae_eq_rfl,
    weighted_slice (measurable_physical q v) ae_eq_rfl,
    Measure.ae_ae_of_ae_prod he, Measure.ae_ae_of_ae_prod he'] with x hx hy hu hv h₁ h₂
  simp only [rawQ]
  exact R.congr hx hu hy hv h₁ h₂

theorem physical_add (q : ℝ) (u v : Field) :
    physical q u + physical q v =ᵐ[volume] physical q (u + v) := by
  filter_upwards [Lp.coeFn_add u v] with z hz
  simp only [Pi.add_apply, physical, hz, add_div]

theorem physical_smul (q : ℝ) (c : ℝ) (u : Field) :
    c • physical q u =ᵐ[volume] physical q (c • u) := by
  filter_upwards [Lp.coeFn_smul c u] with z hz
  simp only [Pi.smul_apply, smul_eq_mul, physical, hz, mul_div_assoc]

theorem rawQ_add (R : R1 q) (u v h : Field) :
    rawQ (physical q (u + v)) (physical q h) =ᵐ[volume]
      rawQ (physical q u) (physical q h) + rawQ (physical q v) (physical q h) := by
  have hu := measurable_physical q u
  have hv := measurable_physical q v
  have hh := measurable_physical q h
  refine (rawQ_congr R (hu.add hv) hh (physical_add q u v) ae_eq_rfl).symm.trans ?_
  refine ae_eq_of_slices (measurable_rawQ (hu.add hv) hh)
    ((measurable_rawQ hu hh).add (measurable_rawQ hv hh)) ?_
  filter_upwards [weighted_slice hu ae_eq_rfl, weighted_slice hv ae_eq_rfl,
    weighted_slice hh ae_eq_rfl] with x hx hy hz
  filter_upwards [R.bound hx hz, R.bound hy hz] with w hw hw'
  exact collision_add_left hw.1 hw'.1

theorem rawQ_smul (R : R1 q) (c : ℝ) (u h : Field) :
    rawQ (physical q (c • u)) (physical q h) =ᵐ[volume]
      c • rawQ (physical q u) (physical q h) := by
  refine (rawQ_congr R (measurable_const.smul (measurable_physical q u))
    (measurable_physical q h) (physical_smul q c u) ae_eq_rfl).symm.trans ?_
  filter_upwards with z
  exact collision_smul_left (fun w => physical q u (z.1, w))
    (fun w => physical q h (z.1, w)) z.2 c

def starred (q : ℝ) (m : Maxwell) (f : Point → ℝ) (z : Point) : ℝ :=
  f z * poly q z.2 / nu m z.2

@[fun_prop] theorem measurable_starred {f : Point → ℝ} (hf : Measurable f) :
    Measurable (starred q m f) := by
  unfold starred
  fun_prop

variable (R : R1 q) (F : Frequency m)

include R F in
theorem starred_bound (u v : Field) :
    ∀ᵐ z : Point, ‖starred q m (rawQ (physical q u) (physical q v)) z‖ ≤
      R.C / F.c * ‖u‖ * ‖v‖ := by
  have hm := measurable_starred (q := q) (m := m)
    (measurable_rawQ (measurable_physical q u) (measurable_physical q v))
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : Point =>
    ‖starred q m (rawQ (physical q u) (physical q v)) z‖ ≤ R.C / F.c * ‖u‖ * ‖v‖)
    (measurableSet_le hm.norm measurable_const)).mpr ?_
  filter_upwards [weighted_slice (measurable_physical q u) ae_eq_rfl,
    weighted_slice (measurable_physical q v) ae_eq_rfl] with x hx hy
  filter_upwards [R.bound hx hy] with w hw
  simp only [starred, rawQ, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos (poly_pos q w), abs_of_pos (F.nu_pos w)]
  apply (div_le_iff₀ (F.nu_pos w)).mpr
  refine hw.2.trans ?_
  calc
    _ = R.C / F.c * ‖u‖ * ‖v‖ * (F.c * bracket w) := by
      have hc := F.pos.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (F.lower w)
      (mul_nonneg (mul_nonneg (div_nonneg R.pos.le F.pos.le) (norm_nonneg _)) (norm_nonneg _))

def Qfield (u v : Field) : Field :=
  (memLp_top_of_bound (measurable_starred (measurable_rawQ (measurable_physical q u)
    (measurable_physical q v))).aestronglyMeasurable _ (starred_bound R F u v)).toLp _

theorem Qfield_eq (u v : Field) :
    ⇑(Qfield R F u v) =ᵐ[volume] starred q m (rawQ (physical q u) (physical q v)) :=
  MemLp.coeFn_toLp _

theorem Qfield_add (u v h : Field) :
    Qfield R F (u + v) h = Qfield R F u h + Qfield R F v h := by
  apply Lp.ext
  filter_upwards [Qfield_eq R F (u + v) h, Qfield_eq R F u h, Qfield_eq R F v h,
    Lp.coeFn_add (Qfield R F u h) (Qfield R F v h), rawQ_add R u v h] with z ha hu hv hs he
  simp only [hs, Pi.add_apply, ha, hu, hv, starred, he, add_mul, add_div]

theorem Qfield_smul (c : ℝ) (u h : Field) :
    Qfield R F (c • u) h = c • Qfield R F u h := by
  apply Lp.ext
  filter_upwards [Qfield_eq R F (c • u) h, Qfield_eq R F u h,
    Lp.coeFn_smul c (Qfield R F u h), rawQ_smul R c u h] with z ha hu hs he
  simp only [hs, Pi.smul_apply, smul_eq_mul, ha, hu, starred, he, mul_assoc, mul_div_assoc]

theorem Qfield_symm (u v : Field) : Qfield R F u v = Qfield R F v u := by
  apply Lp.ext
  filter_upwards [Qfield_eq R F u v, Qfield_eq R F v u] with z hu hv
  rw [hu, hv]
  unfold starred rawQ
  rw [collision_symm (fun w => physical q u (z.1, w))]

theorem Qfield_bound (u v : Field) : ‖Qfield R F u v‖ ≤ R.C / F.c * ‖u‖ * ‖v‖ := by
  apply Lp.norm_le_of_ae_bound_top
  · exact mul_nonneg (mul_nonneg (div_nonneg R.pos.le F.pos.le) (norm_nonneg _)) (norm_nonneg _)
  filter_upwards [Qfield_eq R F u v, starred_bound R F u v] with z hz hb
  exact hz.symm ▸ hb

theorem bounded_bilinear :
    IsBoundedBilinearMap ℝ (fun p : Field × Field => Qfield R F p.1 p.2) where
  add_left := Qfield_add R F
  smul_left := Qfield_smul R F
  add_right := by
    intro h u v
    rw [Qfield_symm R F h (u + v), Qfield_add, Qfield_symm R F u h, Qfield_symm R F v h]
  smul_right := by
    intro c h u
    rw [Qfield_symm R F h (c • u), Qfield_smul, Qfield_symm R F u h]
  bound := ⟨R.C / F.c, div_pos R.pos F.pos, Qfield_bound R F⟩

/-- The hard-sphere bilinear map from the polynomial norm to the starred norm. -/
def Q : Field →L[ℝ] Field →L[ℝ] Field := (bounded_bilinear R F).toContinuousLinearMap

theorem Q_formula {u v : Field} {f g : Point → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] physical q u) (he' : g =ᵐ[volume] physical q v) :
    rawQ f g =ᵐ[volume] sourceValue q m (Q R F u v) := by
  filter_upwards [Qfield_eq R F u v, rawQ_congr R hf hg he he'] with z hz hz'
  change rawQ f g z = sourceValue q m (Qfield R F u v) z
  rw [hz', sourceValue, hz, starred, div_mul_cancel₀ _ (F.nu_pos _).ne',
    mul_div_cancel_right₀ _ (poly_pos q _).ne']

include F in
/-- Natural inclusion, which divides the stored state by the collision frequency. -/
theorem J_bound (u : Field) : ∀ᵐ z : Point, ‖u z / nu m z.2‖ ≤ F.c⁻¹ * ‖u‖ := by
  filter_upwards [field_ae_le u] with z hz
  rw [norm_div, Real.norm_eq_abs (nu _ _), abs_of_pos (F.nu_pos _), inv_mul_eq_div]
  exact div_le_div₀ (norm_nonneg _) hz F.pos (F.min_rate _)

def Jfield (u : Field) : Field :=
  (memLp_top_of_bound ((Lp.stronglyMeasurable u).measurable.div
    ((measurable_nu m).comp measurable_snd)).aestronglyMeasurable _ (J_bound F u)).toLp _

theorem Jfield_eq (u : Field) : ⇑(Jfield F u) =ᵐ[volume] fun z => u z / nu m z.2 :=
  MemLp.coeFn_toLp _

def Jlin : Field →ₗ[ℝ] Field where
  toFun := Jfield F
  map_add' u v := by
    apply Lp.ext
    filter_upwards [Jfield_eq F (u + v), Jfield_eq F u, Jfield_eq F v, Lp.coeFn_add u v,
      Lp.coeFn_add (Jfield F u) (Jfield F v)] with z h hu hv he ht
    simp only [ht, h, hu, hv, he, Pi.add_apply, add_div]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [Jfield_eq F (c • u), Jfield_eq F u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (Jfield F u)] with z h hu he ht
    simp only [RingHom.id_apply, ht, h, hu, he, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

def J : Field →L[ℝ] Field :=
  (Jlin F).mkContinuous F.c⁻¹ fun u => by
    apply Lp.norm_le_of_ae_bound_top (mul_nonneg (inv_nonneg.mpr F.pos.le) (norm_nonneg _))
    filter_upwards [Jfield_eq F u, J_bound F u] with z hz hb
    change ‖Jfield F u z‖ ≤ _
    rwa [hz]

theorem J_formula (q : ℝ) (u : Field) :
    physical q u =ᵐ[volume] sourceValue q m (J F u) := by
  filter_upwards [Jfield_eq F u] with z hz
  change physical q u z = sourceValue q m (Jfield F u) z
  rw [sourceValue, hz, div_mul_cancel₀ _ (F.nu_pos _).ne']
  rfl

theorem source_joint {N : I → Field} {n : FunctionRep} (hn : SourceRep q m N n)
    (hpos : ∀ v, 0 < nu m v) : Joint N := by
  refine ⟨fun a => n a * poly q a.2.2 / nu m a.2.2, ?_, fun t => ?_⟩
  · have := hn.1
    fun_prop
  filter_upwards [hn.2 t] with z hz
  rw [hz, sourceValue, div_mul_cancel₀ _ (poly_pos _ _).ne',
    mul_div_cancel_right₀ _ (hpos _).ne']

theorem state_J {u : I → Field} {f : FunctionRep} (hf : StateRep q u f) (F : Frequency m) :
    SourceRep q m (fun t => J F (u t)) f := by
  refine ⟨hf.1, fun t => ?_⟩
  filter_upwards [hf.2 t, J_formula F q (u t)] with z hz he
  exact hz.trans he

theorem state_Q {u v : I → Field} {f g : FunctionRep} (hf : StateRep q u f)
    (hg : StateRep q v g) : SourceRep q m (fun t => Q R F (u t) (v t)) (collide f g) := by
  refine ⟨measurable_collide hf.1 hg.1, fun t => ?_⟩
  have he := Q_formula R F (hf.1.comp (measurable_const.prodMk measurable_id))
    (hg.1.comp (measurable_const.prodMk measurable_id)) (hf.2 t) (hg.2 t)
  exact he

theorem J_mem (u : Path I) : (fun t => J F (ev t u)) ∈ sources I := by
  obtain ⟨f, hf⟩ := state_rep 0 u
  refine ⟨source_joint (state_J hf F) F.nu_pos, ‖J F‖ * ‖u‖, fun t => ?_⟩
  exact (J F).le_of_opNorm_le_of_le le_rfl (ev_le _ _)

theorem Q_mem (u v : Path I) : (fun t => Q R F (ev t u) (ev t v)) ∈ sources I := by
  obtain ⟨f, hf⟩ := state_rep q u
  obtain ⟨g, hg⟩ := state_rep q v
  refine ⟨source_joint (state_Q R F hf hg) F.nu_pos, ‖Q R F‖ * ‖u‖ * ‖v‖, fun t => ?_⟩
  exact (Q R F).le_of_opNorm₂_le_of_le le_rfl (ev_le _ _) (ev_le _ _)

theorem SourceRep.add {N D : I → Field} {f g : FunctionRep}
    (hf : SourceRep q m N f) (hg : SourceRep q m D g) :
    SourceRep q m (N + D) (f + g) := by
  refine ⟨hf.1.add hg.1, fun t => ?_⟩
  filter_upwards [hf.2 t, hg.2 t, Lp.coeFn_add (N t) (D t)] with z hz hw he
  simp only [Pi.add_apply, hz, hw, sourceValue, he, add_mul, add_div]

/-! ## Almost every characteristic, simultaneously at all terminal times -/

theorem ae_flow {f g : Point → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] g) (s : ℝ) :
    (fun z => f (flow s z)) =ᵐ[volume] (fun z => g (flow s z)) := by
  have hs : Measurable (flow s) := by unfold flow; fun_prop
  have h := (Measure.ae_ae_comm (μ := volume) (ν := volume)
    (p := fun x v : Velocity => f (x,v) = g (x,v)) (measurableSet_eq_fun hf hg)).mp
      (Measure.ae_ae_of_ae_prod he)
  refine ae_eq_of_slices (hf.comp hs) (hg.comp hs) ?_
  apply (Measure.ae_ae_comm (p := fun x v : Velocity => f (flow s (x,v)) = g (flow s (x,v)))
    (measurableSet_eq_fun (hf.comp hs) (hg.comp hs))).mpr
  filter_upwards [h] with v hv
  exact (measurePreserving_add_right (volume : Measure Velocity) (s • v)).quasiMeasurePreserving.ae hv

/-- Fubini after translating each spatial slice. No uniform exceptional set
in phase space across all time slices is assumed. -/
theorem trace_ae (W : Window I) {f g : FunctionRep} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ t : I, ∀ᵐ z : Point, f (t.val,z) = g (t.val,z)) :
    ∀ᵐ z : Point, traceAt f z =ᵐ[volume.restrict I] traceAt g z := by
  have hs : Measurable (fun a : ℝ × Point => (a.1, flow a.1 a.2)) := by
    unfold flow
    fun_prop
  apply (Measure.ae_ae_comm (p := fun s z => traceAt f z s = traceAt g z s)
    (measurableSet_eq_fun (hf.comp hs) (hg.comp hs))).mp
  refine (ae_restrict_iff' W.measurable).mpr (Eventually.of_forall fun s hs' => ?_)
  exact ae_flow (hf.comp (measurable_const.prodMk measurable_id))
    (hg.comp (measurable_const.prodMk measurable_id)) (he ⟨s,hs'⟩) s

theorem Along.congr_rhs {x : Field} {f r d : FunctionRep} (ha : Along I q x f r)
    (W : Window I) (hr : Measurable r) (hd : Measurable d)
    (he : ∀ t : I, ∀ᵐ z : Point, r (t.val,z) = d (t.val,z)) : Along I q x f d := by
  filter_upwards [ha, trace_ae W hr hd he] with z hz hzd
  intro t
  have hsub : uIoc (0 : ℝ) t.val ⊆ I := by
    rw [uIoc_of_le (W.nonneg t)]
    exact Ioc_subset_Icc_self.trans (W.past t)
  have ht : traceAt r z =ᵐ[volume.restrict (uIoc 0 t.val)] traceAt d z :=
    ae_restrict_of_ae_restrict_of_subset hsub hzd
  exact ⟨(hz t).1.congr_ae ht, (hz t).2.trans
    (congrArg (physical q x z + ·) (intervalIntegral.integral_congr_ae_restrict ht))⟩

theorem Along.initial {x : Field} {f r : FunctionRep} {g : Path I}
    (ha : Along I q x f r) (W : Window I) (hf : StateRep q (fun t => ev t g) f) :
    ev ⟨0, W.start⟩ g = x := by
  apply Lp.ext
  filter_upwards [ha, hf.2 ⟨0,W.start⟩] with z hz he
  have hi := (hz ⟨0, W.start⟩).2
  simp only [traceAt, flow, zero_smul, add_zero, Prod.mk.eta, intervalIntegral.integral_same] at hi
  exact (div_left_inj₀ (poly_pos q z.2).ne').mp (he.symm.trans hi)

@[fun_prop] theorem measurable_damped {f : FunctionRep} (hf : Measurable f) :
    Measurable (damped m f) :=
  (measurable_const.mul (measurable_collide (measurable_background m) hf)).sub
    (measurable_projection m hf)

/-- The linear problem. Its data and source are arbitrary. -/
def LinearMild (q : ℝ) (m : Maxwell) (x : Field) (N : sources I) (g : Path I) : Prop :=
  ∃ f n, StateRep q (fun t => ev t g) f ∧ SourceRep q m N.val n ∧
    Along I q x f (damped m f + n)

/-! ## Application of the contraction and memory estimates -/

/-- The linear solution operator interface. The constants may be fixed
before varying the window. All quantifiers here are over linear problems. -/
structure LinearTheory (q : ℝ) (m : Maxwell) (I : Set ℝ) (A rate : ℝ) where
  solve : (Field × sources I) →ₗ[ℝ] Path I
  iff_mild : ∀ x N g, solve (x,N) = g ↔ LinearMild q m x N g
  one_le : 1 ≤ A
  rate_pos : 0 < rate
  memlin : ∀ x (N : sources I) (t : I),
    ‖ev t (solve (x,N))‖ ≤ A * (Real.exp (-rate * t.val) * ‖x‖ +
      Memory.pastSup t (fun r => Real.exp (-rate * (t.val - r.val)) * ‖N.val r‖))

variable {A rate : ℝ} (W : Window I) (L : LinearTheory q m I A rate)

def system : Memory.System I Field Field (Path I) where
  start := W.start
  nonneg := W.nonneg
  ev := ev
  ev_le := ev_le
  norm_le := path_le W
  J := J F
  Q := Q R F
  U := sources I
  J_mem := J_mem F
  Q_mem := Q_mem R F
  lin := L.solve
  initial x N := by
    obtain ⟨f, n, hf, _, ha⟩ := (L.iff_mild x N _).mp rfl
    exact ha.initial W hf
  A := A
  one_le_A := L.one_le
  rate := rate
  rate_pos := L.rate_pos
  memlin := L.memlin

theorem forced_iff {p g : Path I} {x : Field} :
    Forced q m p x g ↔ (system R F W L).Solves p x g := by
  let N : sources I := ⟨_, J_mem F p⟩ + ⟨_, Q_mem R F g g⟩
  change Forced q m p x g ↔ L.solve (x,N) = g
  rw [L.iff_mild]
  constructor
  · rintro ⟨f, h, hf, hh, ha⟩
    exact ⟨f, h + collide f f, hf, (state_J hh F).add (state_Q R F hf hf), ha⟩
  · rintro ⟨f, n, hf, hn, ha⟩
    obtain ⟨h, hh⟩ := state_rep q p
    have hs : SourceRep q m N.val (h + collide f f) :=
      (state_J hh F).add (state_Q R F hf hf)
    refine ⟨f, h, hf, hh, ha.congr_rhs W ((measurable_damped hf.1).add hn.1)
      ((measurable_damped hf.1).add hs.1) ?_⟩
    intro t
    filter_upwards [hn.2 t, hs.2 t] with z hz hw
    simp only [Pi.add_apply, hz, hw]

/-- Both constants are independent of the time horizon and the linear solver. -/
def C (A : ℝ) := 2 * A * (1 + ‖J F‖)
def epsilon (A : ℝ) := 1 / (4 * A * (‖Q R F‖ + 1) * C F A)

theorem existsUnique_forced {p : Path I} {x : Field}
    (hp : ∀ t, ‖ev t p‖ ≤ epsilon R F A) (hx : ‖x‖ ≤ epsilon R F A)
    (W : Window I) (L : LinearTheory q m I A rate) :
    ∃! g : Path I, Forced q m p x g ∧ ∀ t, ‖ev t g‖ ≤ C F A * epsilon R F A := by
  have he := (system R F W L).existsUnique_small (path_le W p _ hp) hx
  have hb : ∀ g : Path I, ‖g‖ ≤ C F A * epsilon R F A ↔
      ∀ t, ‖ev t g‖ ≤ C F A * epsilon R F A :=
    fun _ => (system R F W L).norm_le_iff
  simp only [forced_iff R F W L, ← hb]
  exact he

def G (p : Path I) (x : Field)
    (hp : ‖p‖ ≤ epsilon R F A) (hx : ‖x‖ ≤ epsilon R F A) : Path I :=
  (system R F W L).G p x hp hx

theorem G_spec {p : Path I} {x : Field}
    (hp : ‖p‖ ≤ epsilon R F A) (hx : ‖x‖ ≤ epsilon R F A) :
    Forced q m p x (G R F W L p x hp hx) ∧ ev ⟨0,W.start⟩ (G R F W L p x hp hx) = x ∧
      ∀ t, ‖ev t (G R F W L p x hp hx)‖ ≤ C F A * epsilon R F A := by
  obtain ⟨he, hb⟩ := (system R F W L).G_spec hp hx
  exact ⟨(forced_iff R F W L).mpr he, (system R F W L).G_initial hp hx,
    fun t => (ev_le t _).trans hb⟩

theorem forget {p : Path I} {x y : Field}
    (hp : ‖p‖ ≤ epsilon R F A) (hx : ‖x‖ ≤ epsilon R F A) (hy : ‖y‖ ≤ epsilon R F A)
    (t : I) : ‖ev t (G R F W L p x hp hx) - ev t (G R F W L p y hp hy)‖ ≤
      C F A * Real.exp (-rate * t.val) * ‖x - y‖ :=
  (system R F W L).G_forget hp hx hy t

theorem history {p h : Path I} {x : Field}
    (hp : ‖p‖ ≤ epsilon R F A) (hh : ‖h‖ ≤ epsilon R F A) (hx : ‖x‖ ≤ epsilon R F A)
    {s t : I} (hst : s.val ≤ t.val)
    (agree : ∀ r : I, s.val < r.val → r.val ≤ t.val → ev r p = ev r h) :
    ‖ev t (G R F W L p x hp hx) - ev t (G R F W L h x hh hx)‖ ≤
      C F A * Real.exp (-rate * (t.val - s.val)) *
        Memory.pastSup s (fun r => ‖ev r p - ev r h‖) :=
  (system R F W L).G_history hp hh hx hst agree

/-! ## Maxwellian identities and polynomial moments -/

theorem energy_identity (u v w : Velocity) (σ : Direction) :
    let c := (1 / 2 : ℝ) • (v + w)
    let d := (‖v - w‖ / 2) • σ.val
    ‖c + d - u‖ ^ 2 + ‖c - d - u‖ ^ 2 = ‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 := by
  intro c d
  have hs : ‖σ.val‖ = 1 := by simp
  have hc : c - u = (1 / 2 : ℝ) • ((v - u) + (w - u)) := by
    unfold c
    module
  have hd : ‖d‖ = ‖(v - u) - (w - u)‖ / 2 := by
    unfold d
    rw [norm_smul, hs, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_sub_sub_cancel_right]
  rw [show c + d - u = (c - u) + d by abel, show c - d - u = c - u - d by abel,
    parallelogram_law_with_norm ℝ, hc, hd, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith only [parallelogram_law_with_norm ℝ (v - u) (w - u)]

theorem detailed_balance (m : Maxwell) (v w : Velocity) (σ : Direction) :
    let c := (1 / 2 : ℝ) • (v + w)
    let d := (‖v - w‖ / 2) • σ.val
    m.value (c + d) * m.value (c - d) = m.value v * m.value w := by
  intro c d
  have he : ‖c + d - m.mean‖ ^ 2 + ‖c - d - m.mean‖ ^ 2 =
      ‖v - m.mean‖ ^ 2 + ‖w - m.mean‖ ^ 2 := energy_identity _ _ _ _
  unfold Maxwell.value
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp (-‖v - m.mean‖ ^ 2 / _)),
    ← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div, ← neg_add, ← neg_add, he]

theorem sphere_probability : IsProbabilityMeasure uniformSphere := by
  have : NeZero (volume : Measure Velocity).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  unfold uniformSphere
  infer_instance

theorem collision_maxwell (m : Maxwell) (v : Velocity) : collision m.value m.value v = 0 := by
  let : IsProbabilityMeasure uniformSphere := sphere_probability
  have ha (w : Velocity) : angular m.value m.value v w =
      (2 * m.value v) * (‖v - w‖ * m.value w) := by
    have hfun : kernel m.value m.value v w = fun _ => (2 * m.value v) * (‖v - w‖ * m.value w) := by
      funext σ
      unfold kernel
      dsimp only
      have hd := detailed_balance m v w σ
      dsimp only at hd
      rw [hd]
      ring
    unfold angular
    rw [hfun, integral_const]
    simp
  have hg : gain m.value m.value v = m.value v * collisionRate m.value v := by
    change 1 / 2 * (∫ w, angular m.value m.value v w) = _
    simp only [ha, integral_const_mul, collisionRate]
    ring
  unfold collision
  rw [hg]
  ring

theorem pow_exp_bound (s b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → r ^ s * Real.exp (-b * r) ≤ C := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb
  obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  have hc : ContinuousOn (fun r : ℝ => r ^ s * Real.exp (-b * r)) (Icc 1 T) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact continuousOn_id.rpow_const fun r hr => Or.inl ((zero_lt_one.trans_le hr.1).ne')
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max D 1, fun r hr => ?_⟩
  rcases le_total r T with h | h
  · exact (hD ⟨r, ⟨hr,h⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hT r h).le.trans (le_max_right _ _)

theorem poly_eq (q : ℝ) (v : Velocity) :
    poly q v = (1 + ‖v‖ ^ 2) ^ (q / 2) :=
  (Real.rpow_div_two_eq_sqrt _ (by positivity)).symm

theorem maxwell_weighted (m : Maxwell) {q : ℝ} (hq : 0 ≤ q) :
    ∃ D, Weighted q D m.value := by
  let b := (2 * m.temperature)⁻¹
  let K := 3 + 2 * ‖m.mean‖ ^ 2
  let a := m.mass / (2 * Real.pi * m.temperature) ^ (3 / 2 : ℝ)
  have ht := m.temp_pos
  have hm := m.mass_pos
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨D, hD⟩ := pow_exp_bound (q / 2) b hb
  refine ⟨a * Real.exp b * K ^ (q / 2) * D, measurable_maxwell _,
    Eventually.of_forall fun v => ?_⟩
  let r := 1 + ‖v - m.mean‖ ^ 2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  have hdist : ‖v‖ ≤ ‖v - m.mean‖ + ‖m.mean‖ := norm_le_norm_sub_add _ _
  have he : 1 + ‖v‖ ^ 2 ≤ K * r := by
    unfold K r
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdist 2,
      sq_nonneg (‖v - m.mean‖ - ‖m.mean‖),
      mul_nonneg (sq_nonneg ‖m.mean‖) (sq_nonneg ‖v - m.mean‖)]
  have hv : m.value v = a * Real.exp b * Real.exp (-b * r) := by
    rw [mul_assoc, ← Real.exp_add]
    unfold Maxwell.value a
    congr 2
    unfold r b
    rw [div_eq_mul_inv]
    ring
  rw [abs_of_pos (m.value_pos _), poly_eq]
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) he (by positivity : 0 ≤ q / 2)) (m.value_pos v).le).trans ?_
  rw [hv, Real.mul_rpow hk.le (zero_le_one.trans hr)]
  convert (mul_le_mul_of_nonneg_left (hD r hr)
    (by positivity : 0 ≤ a * Real.exp b * K ^ (q / 2))) using 1
  ring

/-- Integrability against any kernel growing at most quadratically.
This applies to all five local moments as well as the collision frequency. -/
theorem Weighted.integrable_mul {f k : Velocity → ℝ} {a D : ℝ} (hf : Weighted q a f)
    (hq : 6 < q) (hk : Measurable k) (hD : 0 ≤ D)
    (hk' : ∀ w, |k w| ≤ D * (1 + ‖w‖ ^ 2)) : Integrable (fun w => k w * f w) := by
  have hd : (Module.finrank ℝ Velocity : ℝ) < q - 2 := by
    simp [Velocity]
    linarith
  have hi : Integrable (fun w : Velocity => (1 + ‖w‖ ^ 2) ^ (-(q - 2) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq hd
  refine (hi.const_mul (D * a)).mono' (hk.mul hf.1).aestronglyMeasurable ?_
  filter_upwards [hf.2] with w hw
  have hpoly : poly q w * (1 + ‖w‖ ^ 2) ^ (-(q - 2) / 2) = 1 + ‖w‖ ^ 2 := by
    rw [poly_eq, ← Real.rpow_add (by positivity), show q / 2 + -(q - 2) / 2 = 1 by ring,
      Real.rpow_one]
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (hk' w) (abs_nonneg _)).trans ?_
  calc
    _ = D * (|f w| * poly q w) * (1 + ‖w‖ ^ 2) ^ (-(q - 2) / 2) := by
      rw [mul_assoc D, mul_assoc, mul_assoc |f w|, hpoly]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hD) (by positivity)

theorem Weighted.mass {f : Velocity → ℝ} {a : ℝ} (hf : Weighted q a f) (hq : 6 < q) :
    Integrable f := by
  simpa only [one_mul] using hf.integrable_mul (k := fun _ => 1) hq measurable_const
    zero_le_one (by intro w; simp)

theorem Weighted.velocity {f : Velocity → ℝ} {a : ℝ} (hf : Weighted q a f) (hq : 6 < q)
    (u : Velocity) (i : Fin 3) : Integrable (fun w => (w - u) i * f w) := by
  apply hf.integrable_mul hq (by fun_prop) (D := 1 + ‖u‖) (by positivity)
  intro w
  refine (PiLp.norm_apply_le (w - u) i).trans ((norm_sub_le w u).trans ?_)
  nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w, mul_nonneg (norm_nonneg u) (sq_nonneg ‖w‖)]

theorem Weighted.loss {f : Velocity → ℝ} {a : ℝ} (hf : Weighted q a f) (hq : 6 < q)
    (v : Velocity) : Integrable (fun w => ‖v - w‖ * f w) := by
  apply hf.integrable_mul hq (by fun_prop) (D := 1 + ‖v‖) (by positivity)
  intro w
  rw [abs_norm]
  refine (norm_sub_le v w).trans ?_
  nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w, mul_nonneg (norm_nonneg v) (sq_nonneg ‖w‖)]

theorem Weighted.energy {f : Velocity → ℝ} {a : ℝ} (hf : Weighted q a f) (hq : 6 < q)
    (m : Maxwell) :
    Integrable (fun w => (‖w - m.mean‖ ^ 2 / m.temperature - 3) * f w) := by
  have ht := m.temp_pos
  refine hf.integrable_mul hq (by fun_prop) (D := (2 + 2 * ‖m.mean‖ ^ 2) / m.temperature + 3)
    (by positivity) (fun w => ?_)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖w - m.mean‖ ^ 2 / m.temperature), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h : ‖w - m.mean‖ ^ 2 ≤ (2 + 2 * ‖m.mean‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w m.mean) 2,
      sq_nonneg (‖w‖ - ‖m.mean‖), mul_nonneg (sq_nonneg ‖m.mean‖) (sq_nonneg ‖w‖)]
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right h ht.le) (by nlinarith [sq_nonneg ‖w‖])

theorem localP_add {f h : Velocity → ℝ} {a b : ℝ} (hf : Weighted q a f) (hh : Weighted q b h)
    (hq : 6 < q) (m : Maxwell) (v : Velocity) :
    localP m (f + h) v = localP m f v + localP m h v := by
  have hv (i : Fin 3) := integral_add (hf.velocity hq m.mean i) (hh.velocity hq m.mean i)
  have he := integral_add (hf.energy hq m) (hh.energy hq m)
  unfold localP
  simp only [Pi.add_apply, mul_add, integral_add (hf.mass hq) (hh.mass hq), hv, he, Finset.sum_add_distrib]
  ring

theorem localP_smul (f : Velocity → ℝ) (m : Maxwell) (v : Velocity) (c : ℝ) :
    localP m (c • f) v = c * localP m f v := by
  have h (k : Velocity → ℝ) :
      (∫ w, k w * (c • f) w) = c * ∫ w, k w * f w := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm c]
  unfold localP
  have hv (i : Fin 3) := h (fun w => (w - m.mean) i)
  have he := h (fun w => ‖w - m.mean‖ ^ 2 / m.temperature - 3)
  simp only [hv, he]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, Fin.sum_univ_three]
  ring

/-- In the near region integrate on an outer set. In the far region
integrate on the unit ball. Both contain positive Gaussian mass. -/
theorem exists_frequency (m : Maxwell) : Nonempty (Frequency m) := by
  obtain ⟨D, hm⟩ := maxwell_weighted m (q := 7) (by norm_num)
  have hi := hm.mass (by norm_num)
  have hp {s : Set Velocity} (ho : IsOpen s) (hne : s.Nonempty) : 0 < ∫ w in s, m.value w := by
    apply (integral_pos_iff_support_of_nonneg (fun w => (m.value_pos w).le) hi.integrableOn).mpr
    have h : Function.support m.value = univ := by
      ext w
      simp [Function.mem_support, (m.value_pos w).ne']
    rw [h, Measure.restrict_apply_univ]
    exact ho.measure_pos _ hne
  let B : Set Velocity := {w | ‖w‖ < 1}
  let D' : Set Velocity := {w | 3 < ‖w‖}
  have hB : IsOpen B := isOpen_lt continuous_norm continuous_const
  have hD : IsOpen D' := isOpen_lt continuous_const continuous_norm
  have hb := hp hB ⟨0, by simp [B]⟩
  obtain ⟨u, hu⟩ := exists_norm_eq Velocity (show (0 : ℝ) ≤ 4 by norm_num)
  have hd := hp hD ⟨u, by norm_num [D', hu]⟩
  let c := min (∫ w in B, m.value w) (∫ w in D', m.value w) / 3
  refine ⟨c, div_pos (lt_min hb hd) (by norm_num), fun v => ?_⟩
  have hl := hm.loss (by norm_num) v
  have aux (s : Set Velocity) (hs : MeasurableSet s)
      (h₁ : c * 3 ≤ ∫ w in s, m.value w)
      (h₂ : ∀ w ∈ s, bracket v / 3 ≤ ‖v - w‖) :
      c * bracket v ≤ nu m v := by
    have h := mul_le_mul_of_nonneg_left h₁ (div_nonneg (bracket_pos v).le (by norm_num : (0:ℝ) ≤ 3))
    calc
      c * bracket v = bracket v / 3 * (c * 3) := by ring
      _ ≤ bracket v / 3 * (∫ w in s, m.value w) := h
      _ = ∫ w in s, bracket v / 3 * m.value w := (integral_const_mul _ _).symm
      _ ≤ ∫ w in s, ‖v - w‖ * m.value w :=
        setIntegral_mono_on (hi.const_mul _).integrableOn hl.integrableOn hs
          (fun w hw => mul_le_mul_of_nonneg_right (h₂ w hw) (m.value_pos w).le)
      _ ≤ nu m v := setIntegral_le_integral hl
        (Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (m.value_pos w).le)
  have hv : bracket v ≤ 1 + ‖v‖ := sqrt_one_add_norm_sq_le v
  rcases le_total 2 ‖v‖ with hr | hr
  · apply aux B hB.measurableSet
    · unfold c
      rw [div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
      exact min_le_left _ _
    · intro w hw
      change ‖w‖ < 1 at hw
      linarith [norm_sub_norm_le v w]
  · apply aux D' hD.measurableSet
    · unfold c
      rw [div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
      exact min_le_right _ _
    · intro w hw
      change 3 < ‖w‖ at hw
      have h := norm_sub_norm_le w v
      rw [norm_sub_rev] at h
      linarith

def frequency (m : Maxwell) : Frequency m := (exists_frequency m).some

/-! ## The undamped equation and the five observed fields -/

theorem Weighted.add {f g : Velocity → ℝ} {a b : ℝ}
    (hf : Weighted q a f) (hg : Weighted q b g) : Weighted q (a+b) (f+g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with v hv hw
  refine (mul_le_mul_of_nonneg_right (abs_add_le (f v) (g v)) (poly_pos q v).le).trans ?_
  rw [add_mul]
  exact add_le_add hv hw

include R in
theorem collision_expand {f : Velocity → ℝ} {a : ℝ} (hf : Weighted q a f) (m : Maxwell) :
    ∀ᵐ v, collision (m.value + f) (m.value + f) v =
      2 * collision m.value f v + collision f f v := by
  obtain ⟨b, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  have hs := hm.add hf
  filter_upwards [R.bound hm hs, R.bound hf hs, R.bound hm hm, R.bound hf hm,
    R.bound hm hf, R.bound hf hf] with v h₁ h₂ h₃ h₄ h₅ h₆
  rw [collision_add_left h₁.1 h₂.1, collision_symm m.value (m.value + f),
    collision_symm f (m.value + f), collision_add_left h₃.1 h₄.1, collision_add_left h₅.1 h₆.1,
    collision_maxwell, collision_symm f m.value]
  ring

theorem meas_slice_time {f : FunctionRep} (hf : Measurable f) (s : ℝ) :
    Measurable (fun z : Point => f (s,z)) :=
  hf.comp (measurable_const.prodMk measurable_id)

theorem state_slices {g : Path I} {f : FunctionRep} (hf : StateRep q (fun t => ev t g) f)
    (t : I) : ∀ᵐ x : Velocity, Weighted q ‖ev t g‖ (fun w => f (t.val, x, w)) :=
  weighted_slice (meas_slice_time hf.1 t.val) (hf.2 t)

include R in
theorem full_collision {g : Path I} {f : FunctionRep} (hf : StateRep q (fun t => ev t g) f)
    (m : Maxwell) (t : I) :
    ∀ᵐ z : Point, collide (background m + f) (background m + f) (t.val,z) =
      linearPart m f (t.val,z) + collide f f (t.val,z) := by
  have hm := (measurable_background m).add hf.1
  have hg : Measurable (linearPart m f + collide f f) :=
    (measurable_const.mul (measurable_collide (measurable_background m) hf.1)).add
      (measurable_collide hf.1 hf.1)
  refine ae_eq_of_slices (meas_slice_time (measurable_collide hm hm) t.val)
    (meas_slice_time hg t.val) ?_
  filter_upwards [state_slices hf t] with x hx
  exact collision_expand R hx m

theorem localP_congr {f h : Velocity → ℝ} (he : f =ᵐ[volume] h) (m : Maxwell) (v : Velocity) :
    localP m f v = localP m h v := by
  have hi (k : Velocity → ℝ) : (∫ w, k w * f w) = ∫ w, k w * h w := by
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
  have hu (i : Fin 3) := hi (fun w => (w - m.mean) i)
  have ht := hi (fun w => ‖w - m.mean‖ ^ 2 / m.temperature - 3)
  unfold localP
  simp only [hu, ht, integral_congr_ae he]

@[fun_prop] theorem projected_measurable (q : ℝ) (m : Maxwell) (x : Field) :
    Measurable (projected q m x) := by
  have hf : Measurable (fun a : ℝ × Point => physical q x a.2) :=
    (measurable_physical q x).comp measurable_snd
  exact meas_slice_time (measurable_projection m hf) 0

theorem projection_eq {g : Path I} {f : FunctionRep}
    (hf : StateRep q (fun t => ev t g) f) (m : Maxwell) (t : I) :
    (fun z => projection m f (t.val,z)) =ᵐ[volume] projected q m (ev t g) := by
  refine ae_eq_of_slices (meas_slice_time (measurable_projection m hf.1) _)
    (projected_measurable _ _ _) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (hf.2 t)] with x hx
  exact Eventually.of_forall (fun v => localP_congr hx m v)

/-- In the reconstruction hypothesis, the assumed pointwise bound on
the five-moment projection suffices to build its whole trajectory. -/
theorem projection_path {g : Path I} {b : ℝ} (hb : 0 ≤ b)
    (h : ProjectionBound q m g b) (W : Window I) :
    ∃ p : Path I, IsProjection q m g p ∧ ‖p‖ ≤ b := by
  let k (t : I) (z : Point) := projected q m (ev t g) z * poly q z.2
  have hk (t : I) : MemLp (k t) ∞ (volume : Measure Point) := by
    refine memLp_top_of_bound (Measurable.aestronglyMeasurable ?_) b ?_
    · unfold k
      fun_prop
    filter_upwards [h t] with z hz
    unfold k
    rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)]
  let u (t : I) := (hk t).toLp _
  have hu (t : I) : ⇑(u t) =ᵐ[volume] k t := (hk t).coeFn_toLp
  have hn (t : I) : ‖u t‖ ≤ b := by
    apply Lp.norm_le_of_ae_bound_top hb
    filter_upwards [h t, hu t] with z hz he
    rw [he]
    unfold k
    rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)]
  have hj : Joint u := by
    obtain ⟨f, hf⟩ := state_rep q g
    refine ⟨fun a => projection m f a * poly q a.2.2,
      (measurable_projection m hf.1).mul ((measurable_poly q).comp measurable_snd.snd),
      fun t => ?_⟩
    filter_upwards [hu t, projection_eq hf m t] with z hz he
    rw [hz, he]
  refine ⟨pathOf u hj hn, ?_, path_le W _ _ hn⟩
  intro t
  filter_upwards [hu t] with z hz
  change u t z / poly q z.2 = _
  rw [hz]
  unfold k
  rw [mul_div_cancel_right₀ _ (poly_pos _ _).ne']

include R in
theorem boltzmann_forced {g p : Path I} (he : Boltzmann q m g)
    (hp : IsProjection q m g p) (W : Window I) :
    Forced q m p (ev ⟨0,W.start⟩ g) g := by
  obtain ⟨U, hU, hu, ha⟩ := he
  let f := U - background m
  have hf : StateRep q (fun t => ev t g) f := by
    refine ⟨hU.sub (measurable_background m), fun t => ?_⟩
    filter_upwards [hu t] with z hz
    simp only [f, Pi.sub_apply, background, hz, add_sub_cancel_left]
  have hproj : StateRep q (fun t => ev t p) (projection m f) := by
    refine ⟨measurable_projection m hf.1, fun t => ?_⟩
    exact (projection_eq hf m t).trans (hp t).symm
  have hlin : Along I q (ev ⟨0,W.start⟩ g) f (collide U U) := by
    filter_upwards [ha, hu ⟨0,W.start⟩] with z hz hzero
    intro t
    refine ⟨(hz t).1, ?_⟩
    change traceAt U z t.val - m.value z.2 = _
    rw [(hz t).2, hzero]
    ring
  refine ⟨f, projection m f, hf, hproj, hlin.congr_rhs W (measurable_collide hU hU)
    ((measurable_damped hf.1).add (hproj.1.add (measurable_collide hf.1 hf.1))) ?_⟩
  intro t
  have hs : background m + f = U := add_sub_cancel _ _
  filter_upwards [full_collision R hf m t] with z hz
  rw [hs] at hz
  simp only [damped, Pi.add_apply, Pi.sub_apply, hz]
  ring

theorem epsilon_pos (A : ℝ) (ha : 1 ≤ A) : 0 < epsilon R F A := by
  have ha' : 0 < A := zero_lt_one.trans_le ha
  unfold epsilon C
  positivity

/-- Full reconstruction and the exponentially accurate zero-datum evaluation,
with the projected history constructed from its moment formula. -/
theorem reconstruction {g : Path I} (he : Boltzmann q m g)
    (hg : ∀ t, ‖ev t g‖ ≤ epsilon R F A / C F A)
    (hp : ProjectionBound q m g (epsilon R F A)) (W : Window I)
    (L : LinearTheory q m I A rate) :
    ∃ p : Path I, IsProjection q m g p ∧
      ∃ (hb : ‖p‖ ≤ epsilon R F A) (hx : ‖ev ⟨0,W.start⟩ g‖ ≤ epsilon R F A),
      g = G R F W L p (ev ⟨0,W.start⟩ g) hb hx ∧
      ∀ t : I, ‖ev t g - ev t (G R F W L p 0 hb (system R F W L).zero_small)‖ ≤
        C F A * Real.exp (-rate * t.val) * ‖ev ⟨0,W.start⟩ g‖ := by
  obtain ⟨p, heq, hb⟩ := projection_path (epsilon_pos R F A L.one_le).le hp W
  have hsmall := path_le W g _ hg
  have hforced := boltzmann_forced R he heq W
  refine ⟨p, heq, hb, (system R F W L).datum_small hsmall, ?_⟩
  exact (system R F W L).recover hb hsmall ((forced_iff R F W L).mp hforced)

/-! ## Building the linear operator from existence and an a priori estimate -/

theorem StateRep.add {u v : I → Field} {f g : FunctionRep}
    (hf : StateRep q u f) (hg : StateRep q v g) : StateRep q (u + v) (f + g) := by
  refine ⟨hf.1.add hg.1, fun t => ?_⟩
  filter_upwards [hf.2 t, hg.2 t, physical_add q (u t) (v t)] with z hz hw he
  simp only [Pi.add_apply, hz, hw]
  exact he

theorem StateRep.smul {u : I → Field} {f : FunctionRep}
    (hf : StateRep q u f) (c : ℝ) : StateRep q (c • u) (c • f) := by
  refine ⟨measurable_const.smul hf.1, fun t => ?_⟩
  filter_upwards [hf.2 t, physical_smul q c (u t)] with z hz he
  simp only [Pi.smul_apply, hz]
  exact he

theorem SourceRep.smul {u : I → Field} {f : FunctionRep}
    (hf : SourceRep q m u f) (c : ℝ) : SourceRep q m (c • u) (c • f) := by
  refine ⟨measurable_const.smul hf.1, fun t => ?_⟩
  filter_upwards [hf.2 t, Lp.coeFn_smul c (u t)] with z hz he
  simp only [Pi.smul_apply, hz, sourceValue, he, smul_eq_mul, mul_assoc, mul_div_assoc]

theorem Along.add {x y : Field} {f g h k : FunctionRep}
    (ha : Along I q x f h) (hb : Along I q y g k) : Along I q (x+y) (f+g) (h+k) := by
  filter_upwards [ha, hb, physical_add q x y] with z hz hw he
  intro t
  refine ⟨(hz t).1.add (hw t).1, ?_⟩
  change traceAt f z t.val + traceAt g z t.val = physical q (x+y) z +
    ∫ s in (0 : ℝ)..t.val, traceAt h z s + traceAt k z s
  rw [intervalIntegral.integral_add (hz t).1 (hw t).1, (hz t).2, (hw t).2, ← he, Pi.add_apply]
  abel_nf

theorem Along.smul {x : Field} {f h : FunctionRep} (ha : Along I q x f h) (c : ℝ) :
    Along I q (c • x) (c • f) (c • h) := by
  filter_upwards [ha, physical_smul q c x] with z hz he
  intro t
  refine ⟨(hz t).1.const_mul c, ?_⟩
  change c * traceAt f z t.val = physical q (c • x) z +
    ∫ s in (0 : ℝ)..t.val, c * traceAt h z s
  rw [intervalIntegral.integral_const_mul, (hz t).2, mul_add, ← he]
  rfl

include R in
theorem damped_add_ae {g h : Path I} {f k : FunctionRep}
    (hf : StateRep q (fun t => ev t g) f) (hk : StateRep q (fun t => ev t h) k)
    (m : Maxwell) (t : I) : ∀ᵐ z : Point, damped m (f+k) (t.val,z) =
      damped m f (t.val,z) + damped m k (t.val,z) := by
  obtain ⟨a, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  refine ae_eq_of_slices (meas_slice_time (measurable_damped (m := m) (hf.1.add hk.1)) t.val)
    (meas_slice_time ((measurable_damped (m := m) hf.1).add (measurable_damped hk.1)) t.val) ?_
  filter_upwards [state_slices hf t, state_slices hk t] with x hx hy
  filter_upwards [R.bound hx hm, R.bound hy hm] with v hv hw
  let u := fun w => f (t.val, x, w)
  let d := fun w => k (t.val, x, w)
  change 2 * collision m.value (u+d) v - localP m (u+d) v =
    (2 * collision m.value u v - localP m u v) + (2 * collision m.value d v - localP m d v)
  have hp : localP m (u+d) v = localP m u v + localP m d v := localP_add hx hy R.exponent _ _
  have hc : collision (u+d) m.value v = collision u m.value v + collision d m.value v :=
    collision_add_left hv.1 hw.1
  rw [hp, collision_symm m.value (u+d), hc, collision_symm u m.value, collision_symm d m.value]
  ring

theorem damped_smul (m : Maxwell) (f : FunctionRep) (c : ℝ) :
    damped m (c • f) = c • damped m f := by
  funext a
  change 2 * collision m.value (c • slice f a) a.2.2 - localP m (c • slice f a) a.2.2 =
    c * (2 * collision m.value (slice f a) a.2.2 - localP m (slice f a) a.2.2)
  rw [localP_smul, collision_symm m.value (c • slice f a), collision_smul_left,
    collision_symm (slice f a) m.value]
  ring

include R W in
theorem LinearMild.add {x y : Field} {N D : sources I} {g h : Path I}
    (hg : LinearMild q m x N g) (hh : LinearMild q m y D h) :
    LinearMild q m (x+y) (N+D) (g+h) := by
  obtain ⟨f, n, hf, hn, ha⟩ := hg
  obtain ⟨k, d, hk, hd, hb⟩ := hh
  have hu := (measurable_damped (m := m) hf.1).add hn.1
  have hv := (measurable_damped (m := m) hk.1).add hd.1
  refine ⟨f+k, n+d, hf.add hk, hn.add hd, (ha.add hb).congr_rhs W (hu.add hv)
    ((measurable_damped (hf.1.add hk.1)).add (hn.1.add hd.1)) ?_⟩
  intro t
  filter_upwards [damped_add_ae R hf hk m t] with z hz
  simp only [Pi.add_apply, hz]
  ring

theorem LinearMild.smul {x : Field} {N : sources I} {g : Path I}
    (hg : LinearMild q m x N g) (c : ℝ) : LinearMild q m (c • x) (c • N) (c • g) := by
  obtain ⟨f, n, hf, hn, ha⟩ := hg
  refine ⟨c • f, c • n, hf.smul c, hn.smul c, ?_⟩
  rw [damped_smul, ← smul_add]
  exact ha.smul c

include R W in
theorem linear_sub {x y : Field} {N D : sources I} {g h : Path I}
    (hg : LinearMild q m x N g) (hh : LinearMild q m y D h) :
    LinearMild q m (x-y) (N-D) (g-h) := by
  have he : (-1 : ℝ) • D = -D := by
    apply Subtype.ext
    change (-1 : ℝ) • D.val = -D.val
    exact neg_one_smul ℝ _
  simpa only [he, neg_one_smul, sub_eq_add_neg] using LinearMild.add R W hg (hh.smul (-1))

/-- Minimal linear input used below. Existence is required only for bounded
sources. The estimate applies to every bounded solution. In particular no
uniqueness or linearity of a solution selector is an extra assumption. -/
structure LinearBounds (q : ℝ) (m : Maxwell) (I : Set ℝ) (A rate : ℝ) : Prop where
  one_le : 1 ≤ A
  rate_pos : 0 < rate
  existence : ∀ (x : Field) (N : sources I), ∃ g : Path I, LinearMild q m x N g
  memlin : ∀ {x : Field} {N : sources I} {g : Path I}, LinearMild q m x N g → ∀ t : I,
    ‖ev t g‖ ≤ A * (Real.exp (-rate * t.val) * ‖x‖ +
      Memory.pastSup t (fun r => Real.exp (-rate * (t.val - r.val)) * ‖N.val r‖))

variable (B : LinearBounds q m I A rate)

include R W B in
theorem linear_unique {x : Field} {N : sources I} {g h : Path I}
    (hg : LinearMild q m x N g) (hh : LinearMild q m x N h) : g = h := by
  have hd := linear_sub R W hg hh
  rw [sub_self, sub_self] at hd
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply path_le W
  intro t
  refine (B.memlin hd t).trans ?_
  rw [norm_zero, mul_zero, zero_add]
  apply mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans B.one_le)
  apply Memory.pastSup_le
  intro r _
  change Real.exp _ * ‖(0 : Field)‖ ≤ _
  rw [norm_zero, mul_zero]

def linearTheory (R : R1 q) (W : Window I) (B : LinearBounds q m I A rate) :
    LinearTheory q m I A rate := by
  let f (p : Field × sources I) := (B.existence p.1 p.2).choose
  have hf (p : Field × sources I) : LinearMild q m p.1 p.2 (f p) :=
    (B.existence p.1 p.2).choose_spec
  let solve : (Field × sources I) →ₗ[ℝ] Path I :=
    { toFun := f
      map_add' := fun x y => linear_unique R W B (hf (x+y)) (LinearMild.add R W (hf x) (hf y))
      map_smul' := fun c x => linear_unique R W B (hf (c • x)) ((hf x).smul c) }
  refine ⟨solve, ?_, B.one_le, B.rate_pos, fun x N t => B.memlin (hf (x,N)) t⟩
  intro x N g
  exact ⟨fun e => e ▸ hf (x,N), fun hg => linear_unique R W B (hf (x,N)) hg⟩

/-! ## Reduction of the linear estimate to the velocity split

The next lemmas use the scalar integrating factor on almost every characteristic.
They permit negative rates as well, for uniqueness on a bounded time interval.
-/

open Memory (weight weight_pos weight_chain weight_self pastSup pastSup_le le_pastSup)

theorem exp_derivative (k b s : ℝ) :
    HasDerivAt (weight k b) (weight k b s * k) s := by
  have h := (((hasDerivAt_id' s).const_sub b).const_mul (-k)).exp
  unfold weight
  simpa only [neg_mul_neg, mul_one] using h

theorem exp_integral (k b : ℝ) :
    (∫ s in (0 : ℝ)..b, weight k b s * k) = 1 - weight k b 0 := by
  have hc : Continuous (fun s => weight k b s * k) := by unfold weight; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => exp_derivative k b s)
    (hc.intervalIntegrable _ _), weight_self]

/-- Variation of constants for the integrated equation. Differentiability
of the density at every time is unnecessary. -/
theorem integrating_factor {d y : ℝ → ℝ} {b x : ℝ} (a : ℝ)
    (hi : IntervalIntegrable d volume 0 b)
    (hy : ∀ s ∈ uIcc (0 : ℝ) b, y s = x + ∫ r in (0 : ℝ)..s, d r) :
    y b = weight a b 0 * x +
      ∫ s in (0 : ℝ)..b, weight a b s * (d s + a * y s) := by
  let u (s : ℝ) := x + ∫ r in (0 : ℝ)..s, d r
  have hA : AbsolutelyContinuousOnInterval (weight a b) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold weight; fun_prop)
  have hc : AbsolutelyContinuousOnInterval (fun _ => x) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hu : AbsolutelyContinuousOnInterval u 0 b :=
    hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have he : (∫ s in (0 : ℝ)..b, weight a b s * (d s + a * y s)) =
      weight a b b * u b - weight a b 0 * u 0 := by
    rw [← hA.integral_deriv_mul_eq_sub hu]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hmem
    have hs' := uIoc_subset_uIcc hmem
    have hd : deriv u s = d s := ((hs hs' 0 (by simp)).const_add x).deriv
    rw [hd, (exp_derivative a b s).deriv, show y s = u s from hy s hs']
    ring
  rw [he, weight_self, one_mul, show y b = u b from hy b (by simp)]
  have hu0 : u 0 = x := by simp [u]
  rw [hu0, add_sub_cancel]

theorem weight_shift (a l T b s : ℝ) :
    weight l T b * weight a b s = weight (a-l) b s * weight l T s := by
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem damped_scalar {d y : ℝ → ℝ} {b x a l T p M : ℝ}
    (hb : 0 ≤ b) (hl : l ≤ a) (hp : 0 ≤ p) (hM : 0 ≤ M)
    (hi : IntervalIntegrable d volume 0 b)
    (hy : ∀ s ∈ uIcc (0 : ℝ) b, y s = x + ∫ r in (0 : ℝ)..s, d r)
    (hs : ∀ᵐ s ∂volume.restrict (Ioc 0 b),
      weight l T s * (|d s + a * y s| * p) ≤ (a-l) * M) :
    weight l T b * (|y b| * p) ≤ weight l T 0 * (|x| * p) + M := by
  let k := a - l
  let j (s : ℝ) := weight l T b * (weight a b s * (d s + a * y s) * p)
  have hbound : |∫ s in (0 : ℝ)..b, j s| ≤ M := by
    rw [← Real.norm_eq_abs]
    have hc : Continuous (fun s => weight k b s * k * M) := by unfold weight; fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le hb ?_ (hc.intervalIntegrable 0 b)).trans ?_
    · filter_upwards [ae_imp_of_ae_restrict hs] with s h ht
      unfold j
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (weight_pos _ _ _),
        abs_of_pos (weight_pos _ _ _), abs_of_nonneg hp]
      calc
        _ = weight k b s * (weight l T s * (|d s + a * y s| * p)) := by
          rw [mul_assoc (weight a b s)]
          rw [← mul_assoc, weight_shift]
          ring
        _ ≤ weight k b s * k * M := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (h ht) (weight_pos _ _ _).le
    · rw [intervalIntegral.integral_mul_const, exp_integral]
      exact mul_le_of_le_one_left hM (sub_le_self _ (weight_pos _ _ _).le)
  have hx : weight l T b * (|weight a b 0 * x| * p) ≤ weight l T 0 * (|x| * p) := by
    rw [abs_mul, abs_of_pos (weight_pos _ _ _), mul_assoc (weight a b 0), ← mul_assoc,
      weight_shift, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (weight_pos _ _ _).le (mul_nonneg (abs_nonneg _) hp))
      (Memory.weight_le_one (sub_nonneg.mpr hl) hb)
  have hj : (∫ s in (0 : ℝ)..b, j s) = weight l T b *
      ((∫ s in (0 : ℝ)..b, weight a b s * (d s + a * y s)) * p) := by
    unfold j
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  rw [hj, abs_mul, abs_of_pos (weight_pos _ _ _), abs_mul, abs_of_nonneg hp] at hbound
  rw [integrating_factor a hi hy]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp) (weight_pos _ _ _).le).trans ?_
  rw [add_mul, mul_add]
  exact add_le_add hx hbound

theorem trace_le {b : ℝ} (hb : 0 ≤ b) {f g : FunctionRep} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ s ∈ Icc (0 : ℝ) b, ∀ᵐ z : Point, f (s,z) ≤ g (s,z)) :
    ∀ᵐ z : Point, ∀ᵐ s ∂volume.restrict (Ioc 0 b), traceAt f z s ≤ traceAt g z s := by
  have Wb : Window (Icc (0 : ℝ) b) :=
    ⟨⟨le_rfl,hb⟩, fun t => t.property.1, fun t _ hr => ⟨hr.1,hr.2.trans t.property.2⟩,
      measurableSet_Icc⟩
  have h := trace_ae Wb (hf.min hg) hf (by
    intro t
    filter_upwards [he t.val t.property] with z hz
    exact min_eq_left hz)
  filter_upwards [h] with z hz
  apply ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
  filter_upwards [hz] with s hs
  exact min_eq_left_iff.mp hs

theorem field_bound_of_trace {g : Field} {f : Point → ℝ} {p M : ℝ}
    (hf : Measurable f) (he : f =ᵐ[volume] physical q g) (b : ℝ)
    (hp : 0 < p) (hM : 0 ≤ M)
    (h : ∀ᵐ z : Point, p * (|f (flow b z)| * poly q z.2) ≤ M) :
    p * ‖g‖ ≤ M := by
  let r (z : Point) := p * (|f (flow b z)| * poly q z.2)
  have hr : Measurable r := by unfold r flow; fun_prop
  have hh : (fun z => min (r z) M) =ᵐ[volume] r := by
    filter_upwards [h] with z hz
    exact min_eq_left hz
  apply (le_div_iff₀' hp).mp
  apply Lp.norm_le_of_ae_bound_top (div_nonneg hM hp.le)
  filter_upwards [ae_flow (hr.min measurable_const) hr hh (-b), he] with z hz hz'
  have hzr : r (flow (-b) z) ≤ M := min_eq_left_iff.mp hz
  have hs : flow b (flow (-b) z) = z := by simp [flow, neg_smul]
  change p * (|f (flow b (flow (-b) z))| * poly q z.2) ≤ M at hzr
  rw [hs, hz', physical, abs_div, abs_of_pos (poly_pos q _), div_mul_cancel₀ _ (poly_pos q _).ne'] at hzr
  exact (le_div_iff₀' hp).mpr hzr

include W in
/-- The time-weighted characteristic estimate. It only requires a bound
on the source after moving the frequency term to the left. -/
theorem characteristic_bound {g : Path I} {x : Field} {f d : FunctionRep} {T M : ℝ}
    (hf : StateRep q (fun t => ev t g) f) (hd : Measurable d) (ha : Along I q x f d)
    (b : I) (hM : 0 ≤ M) (hr : ∀ v, rate ≤ nu m v)
    (hs : ∀ s : I, s.val ≤ b.val → ∀ᵐ z : Point,
      weight rate T s.val * (|d (s.val,z) + nu m z.2 * f (s.val,z)| * poly q z.2)
        ≤ (nu m z.2 - rate) * M) :
    weight rate T b.val * ‖ev b g‖ ≤ weight rate T 0 * ‖x‖ + M := by
  let u : FunctionRep := fun a => weight rate T a.1 *
    (|d a + nu m a.2.2 * f a| * poly q a.2.2)
  let v : FunctionRep := fun a => (nu m a.2.2 - rate) * M
  have huv : ∀ s ∈ Icc (0 : ℝ) b.val, ∀ᵐ z : Point, u (s,z) ≤ v (s,z) :=
    fun s hs' => hs ⟨s, W.past b hs'⟩ hs'.2
  have hu : Measurable u := by
    have h := hf.1
    unfold u weight
    fun_prop
  have hv : Measurable v := by unfold v; fun_prop
  apply field_bound_of_trace (meas_slice_time hf.1 b.val) (hf.2 b) b.val (weight_pos _ _ _)
    (add_nonneg (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)) hM)
  filter_upwards [trace_le (W.nonneg b) hu hv huv, ha, field_ae_le x] with z hz he hx
  have hy : ∀ s ∈ uIcc (0 : ℝ) b.val,
      traceAt f z s = physical q x z + ∫ r in (0 : ℝ)..s, traceAt d z r := by
    rw [uIcc_of_le (W.nonneg b)]
    exact fun s hs' => (he ⟨s, W.past b hs'⟩).2
  refine (damped_scalar (W.nonneg b) (hr z.2) (poly_pos q z.2).le hM
    (he b).1 hy (T := T) hz).trans ?_
  rw [physical, abs_div, abs_of_pos (poly_pos q _), div_mul_cancel₀ _ (poly_pos q _).ne']
  exact add_le_add (mul_le_mul_of_nonneg_left hx (weight_pos _ _ _).le) le_rfl

/-- A past supremum for either sign of the exponent. -/
def budget (l : ℝ) (t : I) (g : I → Field) :=
  pastSup t (fun r => weight l t.val r.val * ‖g r‖)

theorem le_budget (W : Window I) {g : I → Field} {D : ℝ} (hg : ∀ s, ‖g s‖ ≤ D)
    (l : ℝ) {s t : I} (hs : s.val ≤ t.val) :
    weight l t.val s.val * ‖g s‖ ≤ budget l t g := by
  refine le_pastSup (t := t) (r := s) (b := Real.exp (|l| * t.val) * D)
    (a := fun r => weight l t.val r.val * ‖g r‖) ?_ hs
  intro r hr
  apply mul_le_mul _ (hg r) (norm_nonneg _) (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul (neg_le_abs l) (sub_le_self _ (W.nonneg r)) (sub_nonneg.mpr hr) (abs_nonneg _)

theorem le_budget_self (W : Window I) {g : I → Field} {D : ℝ} (hg : ∀ s, ‖g s‖ ≤ D)
    (l : ℝ) (t : I) : ‖g t‖ ≤ budget l t g := by
  simpa only [weight_self, one_mul] using le_budget W hg l (t := t) (s := t) le_rfl

theorem source_budget (W : Window I) (N : sources I) (l : ℝ) {s t : I} (hs : s.val ≤ t.val) :
    weight l t.val s.val * ‖N.val s‖ ≤ budget l t N.val := by
  obtain ⟨D, hD⟩ := N.property.2
  exact le_budget W hD l hs

theorem budget_nonneg (W : Window I) (N : sources I) (l : ℝ) (t : I) :
    0 ≤ budget l t N.val := by
  have h := source_budget W N l (s := t) (t := t) le_rfl
  exact (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)).trans h

include W in
/-- Absorb the part of the source proportional to the unknown path.
Only the supremum through the current time enters the estimate. -/
theorem absorb {g : Path I} {x : Field} {f d : FunctionRep} {θ K : ℝ}
    (hf : StateRep q (fun t => ev t g) f) (hd : Measurable d) (ha : Along I q x f d)
    (N : sources I) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hK : 1 ≤ K) (hr : ∀ v, rate ≤ nu m v)
    (hs : ∀ s : I, ∀ᵐ z : Point,
      |d (s.val,z) + nu m z.2 * f (s.val,z)| * poly q z.2 ≤
        (nu m z.2 - rate) * ((1-θ) * ‖ev s g‖ + K * ‖N.val s‖)) (t : I) :
    ‖ev t g‖ ≤ K / θ * (weight rate t.val 0 * ‖x‖ + budget rate t N.val) := by
  let D := budget rate t (fun s => ev s g)
  let P := budget rate t N.val
  have hD : ‖ev t g‖ ≤ D := le_budget_self W (fun s => ev_le s g) rate t
  have hP : 0 ≤ P := budget_nonneg W N rate t
  have h₁ := sub_nonneg.mpr hθ'
  have h₂ := zero_le_one.trans hK
  have hM : 0 ≤ (1-θ) * D + K * P :=
    add_nonneg (mul_nonneg h₁ ((norm_nonneg _).trans hD)) (mul_nonneg h₂ hP)
  have hb : D ≤ weight rate t.val 0 * ‖x‖ + ((1-θ)*D + K*P) := by
    apply pastSup_le
    intro b hb
    apply characteristic_bound W hf hd ha b hM hr
    intro s hsb
    filter_upwards [hs s] with z hz
    refine (mul_le_mul_of_nonneg_left hz (weight_pos _ _ _).le).trans ?_
    rw [mul_left_comm, mul_add, mul_left_comm _ (1-θ), mul_left_comm _ K]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (le_budget W (fun s => ev_le s g) rate (hsb.trans hb)) h₁)
      (mul_le_mul_of_nonneg_left (source_budget W N rate (hsb.trans hb)) h₂))
      (sub_nonneg.mpr (hr z.2))
  refine hD.trans ?_
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hθ).mpr
  have h0 := le_mul_of_one_le_left (mul_nonneg (weight_pos rate t.val 0).le (norm_nonneg x)) hK
  change D * θ ≤ K * (weight rate t.val 0 * ‖x‖ + P)
  linarith only [hb, h0]

/-- The gain part of the damped linear operator, i.e. K minus P. -/
def K₁ (m : Maxwell) (g : Velocity → ℝ) (v : Velocity) : ℝ :=
  2 * collision m.value g v - localP m g v + nu m v * g v

/-- Two velocity-only estimates at a cutoff V. The high part is the
gain-at-large-velocity estimate with the Gaussian projection subtracted. -/
structure Cutoff (q : ℝ) (m : Maxwell) where
  V : ℝ
  η : ℝ
  D : ℝ
  pos : 0 < η
  le_one : η ≤ 1
  D_nonneg : 0 ≤ D
  high : ∀ {g : Velocity → ℝ} {a}, 0 ≤ a → Weighted q a g →
    ∀ᵐ v, V < ‖v‖ → |K₁ m g v| * poly q v ≤ (1-η) * nu m v * a
  low : ∀ {g : Velocity → ℝ} {a}, 0 ≤ a → Weighted q a g →
    ∀ᵐ v, ‖v‖ ≤ V → |K₁ m g v| * poly q v ≤ D * a

variable (H : Cutoff q m)

def kernelPart (m : Maxwell) (f : FunctionRep) (a : ℝ × Point) : ℝ :=
  damped m f a + nu m a.2.2 * f a

def tailPart (m : Maxwell) (V : ℝ) (f : FunctionRep) (a : ℝ × Point) : ℝ :=
  if V < ‖a.2.2‖ then kernelPart m f a else 0

def corePart (m : Maxwell) (V : ℝ) (f : FunctionRep) := kernelPart m f - tailPart m V f

@[fun_prop] theorem kernelPart_meas {f : FunctionRep} (hf : Measurable f) :
    Measurable (kernelPart m f) := by
  unfold kernelPart
  fun_prop

@[fun_prop] theorem tailPart_meas {f : FunctionRep} (hf : Measurable f) {V : ℝ} :
    Measurable (tailPart m V f) := by
  unfold tailPart
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd.snd.norm)
    (kernelPart_meas hf) measurable_const

@[fun_prop] theorem corePart_meas {f : FunctionRep} (hf : Measurable f) {V : ℝ} :
    Measurable (corePart m V f) :=
  (kernelPart_meas hf).sub (tailPart_meas hf)

theorem ae_le_of_slices {f g : Point → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ᵐ x : Velocity, ∀ᵐ v : Velocity, f (x,v) ≤ g (x,v)) :
    ∀ᵐ z : Point, f z ≤ g z :=
  (Measure.ae_prod_iff_ae_ae (p := fun z : Point => f z ≤ g z)
    (measurableSet_le hf hg)).mpr ha

theorem tail_bound {g : Path I} {f : FunctionRep} (hf : StateRep q (fun t => ev t g) f)
    (t : I) : ∀ᵐ z : Point, |tailPart m H.V f (t.val,z)| * poly q z.2 ≤
      (1-H.η) * nu m z.2 * ‖ev t g‖ := by
  have hm := meas_slice_time (tailPart_meas (m := m) (V := H.V) hf.1) t.val
  apply ae_le_of_slices (hm.abs.mul ((measurable_poly q).comp measurable_snd)) (by fun_prop)
  filter_upwards [state_slices hf t] with x hx
  filter_upwards [H.high (norm_nonneg _) hx] with v hv
  simp only [tailPart, Pi.mul_apply, Function.comp_apply]
  split
  · exact hv ‹_›
  · rw [abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr H.le_one) ((frequency m).nu_pos _).le)
      (norm_nonneg _)

theorem core_bound {g : Path I} {f : FunctionRep} (hf : StateRep q (fun t => ev t g) f)
    (t : I) : ∀ᵐ z : Point, |corePart m H.V f (t.val,z)| * poly q z.2 ≤ H.D * ‖ev t g‖ := by
  have hm := meas_slice_time (corePart_meas (m := m) (V := H.V) hf.1) t.val
  apply ae_le_of_slices (hm.abs.mul ((measurable_poly q).comp measurable_snd)) measurable_const
  filter_upwards [state_slices hf t] with x hx
  filter_upwards [H.low (norm_nonneg _) hx] with v hv
  simp only [corePart, Pi.sub_apply, tailPart, Pi.mul_apply, Function.comp_apply]
  split
  · rw [sub_self, abs_zero, zero_mul]
    exact mul_nonneg H.D_nonneg (norm_nonneg _)
  · rw [sub_zero]
    exact hv (le_of_not_gt ‹_›)

theorem source_bound {n : FunctionRep} {N : sources I} (hn : SourceRep q m N.val n)
    (s : I) : ∀ᵐ z : Point, |n (s.val,z)| * poly q z.2 ≤ nu m z.2 * ‖N.val s‖ := by
  filter_upwards [hn.2 s, field_ae_le (N.val s)] with z hz hs
  have hv := (frequency m).nu_pos z.2
  rw [hz, sourceValue, abs_div, abs_mul, abs_of_pos hv, abs_of_pos (poly_pos q _),
    div_mul_cancel₀ _ (poly_pos _ _).ne', mul_comm]
  exact mul_le_mul_of_nonneg_left hs hv.le

def freeLoss (m : Maxwell) (f : FunctionRep) (a : ℝ × Point) := -(nu m a.2.2 * f a)

@[fun_prop] theorem freeLoss_meas {f : FunctionRep} (hf : Measurable f) :
    Measurable (freeLoss m f) := by
  unfold freeLoss
  fun_prop

def tailRhs (m : Maxwell) (V : ℝ) (f n : FunctionRep) :=
  freeLoss m f + (tailPart m V f + n)

/-- The W problem retains the high-velocity output of K minus P. -/
def TailMild (q : ℝ) (m : Maxwell) (V : ℝ) (x : Field) (N : sources I) (g : Path I) : Prop :=
  ∃ f n, StateRep q (fun t => ev t g) f ∧ SourceRep q m N.val n ∧
    Along I q x f (tailRhs m V f n)

def Cutoff.admissible (H : Cutoff q m) (l : ℝ) : Prop :=
  0 < l ∧ l ≤ H.η / 2 * (frequency m).c

theorem tail_memlin {x : Field} {N : sources I} {w : Path I}
    (hw : TailMild q m H.V x N w) (hl : H.admissible rate) (W : Window I) (t : I) :
    ‖ev t w‖ ≤ 2 / (H.η / 2) * (weight rate t.val 0 * ‖x‖ + budget rate t N.val) := by
  obtain ⟨f, n, hf, hn, ha⟩ := hw
  have hd : Measurable (tailRhs m H.V f n) :=
    (freeLoss_meas hf.1).add ((tailPart_meas hf.1).add hn.1)
  have hη := H.pos
  have hη' := H.le_one
  have hrate (v : Velocity) : rate ≤ H.η / 2 * nu m v :=
    hl.2.trans (mul_le_mul_of_nonneg_left ((frequency m).min_rate v) (by positivity))
  have hν (v : Velocity) : rate ≤ nu m v :=
    (hrate v).trans (mul_le_of_le_one_left ((frequency m).nu_pos v).le (by linarith))
  refine absorb W hf hd ha N (by positivity) (by linarith) (by norm_num) hν ?_ t
  intro s
  filter_upwards [tail_bound H hf s, source_bound hn s] with z hz hz'
  simp only [tailRhs, freeLoss, Pi.add_apply, neg_add_eq_sub, sub_add_cancel]
  have hp := (frequency m).nu_pos z.2
  have hl' := hrate z.2
  have h₁ : (1-H.η) * nu m z.2 ≤ (nu m z.2 - rate) * (1-H.η/2) := by
    nlinarith [mul_nonneg hη.le hl.1.le]
  have h₂ : nu m z.2 ≤ (nu m z.2 - rate) * 2 := by nlinarith
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos _ _).le).trans ?_
  rw [add_mul, mul_add (nu m z.2 - rate), ← mul_assoc (nu m z.2 - rate),
    ← mul_assoc (nu m z.2 - rate)]
  exact add_le_add (hz.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
    (hz'.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))

include H W in
/-- A negative exponential weight absorbs the bounded low-velocity part
on each finite past interval, and gives homogeneous uniqueness. -/
theorem homogeneous_zero {g : Path I} (hg : LinearMild q m 0 0 g) : g = 0 := by
  obtain ⟨f, n, hf, hn, ha⟩ := hg
  let l := -(2 * H.D)
  have hl : ∀ v, l ≤ nu m v := fun v => (neg_nonpos.mpr
    (mul_nonneg (by norm_num) H.D_nonneg)).trans ((frequency m).nu_pos v).le
  have hη := H.pos
  have hη' := H.le_one
  have hD := H.D_nonneg
  have hs (s : I) : ∀ᵐ z : Point,
      |(damped m f + n) (s.val,z) + nu m z.2 * f (s.val,z)| * poly q z.2 ≤
        (nu m z.2 - l) * ((1-H.η/2) * ‖ev s g‖ + 1 * ‖(0 : Field)‖) := by
    filter_upwards [tail_bound H hf s, core_bound H hf s, hn.2 s,
      (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Point)))] with z ht hc hz hzero
    change n (s.val,z) = sourceValue q m 0 z at hz
    simp only [sourceValue, hzero, Pi.zero_apply, zero_mul, zero_div] at hz
    rw [Pi.add_apply, hz, add_zero, norm_zero, mul_zero, add_zero]
    have he : damped m f (s.val,z) + nu m z.2 * f (s.val,z) =
        tailPart m H.V f (s.val,z) + corePart m H.V f (s.val,z) := by
      simp only [corePart, Pi.sub_apply, add_sub_cancel]
      rfl
    rw [he]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos _ _).le).trans ?_
    rw [add_mul]
    refine (add_le_add ht hc).trans ?_
    rw [← add_mul, ← mul_assoc (nu m z.2 - l)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold l
    nlinarith [mul_nonneg hη.le ((frequency m).nu_pos z.2).le]
  apply norm_le_zero_iff.mp
  apply path_le W
  intro t
  have hbudget : budget l t (0 : sources I).val ≤ 0 := by
    apply pastSup_le
    intro s _
    change weight _ _ _ * ‖(0 : Field)‖ ≤ _
    rw [norm_zero, mul_zero]
  have he := absorb W hf ((measurable_damped hf.1).add hn.1) ha (0 : sources I)
    (θ := H.η / 2) (by positivity) (by linarith) le_rfl hl hs t
  rw [norm_zero, mul_zero, zero_add] at he
  exact he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbudget)

open scoped Classical in
/-- Extend the norm by zero only for writing real interval integrals. -/
def normAt (w : Path I) (s : ℝ) := if h : s ∈ I then ‖ev ⟨s,h⟩ w‖ else 0

/-- The input for the compact-velocity source. A Gaussian-space semigroup
bound with rate σ, together with the embedding and the compact-output
estimate, gives this inhomogeneous response. It is only needed for zero
initial datum and the specific source K₁,c w. -/
def CoreResponse (q : ℝ) (m : Maxwell) (I : Set ℝ) (V σ B₀ : ℝ) : Prop :=
  ∀ (w : Path I) (f : FunctionRep), StateRep q (fun t => ev t w) f →
    ∃ (z : Path I) (h : FunctionRep), StateRep q (fun t => ev t z) h ∧
      Along I q 0 h (damped m h + corePart m V f) ∧
      ∀ t : I, ‖ev t z‖ ≤ B₀ *
        ∫ s in (0 : ℝ)..t.val, weight σ t.val s * normAt w s

theorem budget_shift (W : Window I) (N : sources I) {s t : I} (hs : s.val ≤ t.val) :
    weight rate t.val s.val * budget rate s N.val ≤ budget rate t N.val := by
  apply (le_div_iff₀' (weight_pos _ _ _)).mp
  apply pastSup_le
  intro r hr
  apply (le_div_iff₀' (weight_pos _ _ _)).mpr
  rw [← mul_assoc, weight_chain]
  exact source_budget W N rate (hr.trans hs)

theorem response_integral (W : Window I) {w : Path I} {B₁ σ : ℝ} (t : I)
    (hσ : rate < σ)
    (hw : ∀ s : I, s.val ≤ t.val → weight rate t.val s.val * ‖ev s w‖ ≤ B₁) :
    (∫ s in (0 : ℝ)..t.val, weight σ t.val s * normAt w s) ≤ B₁ / (σ - rate) := by
  have hb : 0 ≤ B₁ := (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)).trans (hw t le_rfl)
  have hpos := sub_pos.mpr hσ
  have hc : Continuous (fun s => weight (σ-rate) t.val s * (σ-rate) * (B₁ / (σ-rate))) := by
    unfold weight
    fun_prop
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (W.nonneg t) ?_
    (hc.intervalIntegrable 0 t.val)).trans ?_
  · filter_upwards with s hs
    have hI := W.past t (Ioc_subset_Icc_self hs)
    rw [normAt, dite_eq_left hI, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)), mul_assoc,
      mul_div_cancel₀ _ hpos.ne']
    have hu := mul_le_mul_of_nonneg_left (hw ⟨s,hI⟩ hs.2) (weight_pos (σ-rate) t.val s).le
    rw [← mul_assoc, ← weight_shift σ rate t.val t.val s, weight_self, one_mul] at hu
    exact hu
  · rw [intervalIntegral.integral_mul_const, exp_integral]
    exact mul_le_of_le_one_left (div_nonneg hb hpos.le) (sub_le_self _ (weight_pos _ _ _).le)

include R W in
theorem sum_mild {w z : Path I} {n f h : FunctionRep} {N : sources I} {x : Field} {V : ℝ}
    (hf : StateRep q (fun t => ev t w) f) (hn : SourceRep q m N.val n)
    (hw : Along I q x f (tailRhs m V f n))
    (hh : StateRep q (fun t => ev t z) h)
    (hz : Along I q 0 h (damped m h + corePart m V f)) :
    LinearMild q m x N (w + z) := by
  have ha := hw.add hz
  rw [add_zero] at ha
  have hmeas : Measurable (tailRhs m V f n) :=
    (freeLoss_meas hf.1).add ((tailPart_meas hf.1).add hn.1)
  refine ⟨f+h, n, hf.add hh, hn, ha.congr_rhs W
    (hmeas.add ((measurable_damped hh.1).add (corePart_meas hf.1)))
    ((measurable_damped (hf.1.add hh.1)).add hn.1) ?_⟩
  intro t
  filter_upwards [damped_add_ae R hf hh m t] with a he
  simp only [tailRhs, Pi.add_apply, he, freeLoss, corePart, Pi.sub_apply, kernelPart]
  ring

def splitConstant (H : Cutoff q m) (rate σ B₀ : ℝ) : ℝ :=
  2 / (H.η / 2) * (1 + B₀ / (σ-rate))

include R W in
theorem bounds_of_split {σ B₀ : ℝ} (hl : H.admissible rate) (hσ : rate < σ) (hB : 0 ≤ B₀)
    (hW : ∀ (x : Field) (N : sources I), ∃ w : Path I, TailMild q m H.V x N w)
    (hZ : CoreResponse q m I H.V σ B₀) :
    LinearBounds q m I (splitConstant H rate σ B₀) rate := by
  have hη := H.pos
  have hη' := H.le_one
  have hgap := sub_pos.mpr hσ
  have hsolve (x : Field) (N : sources I) : ∃ g : Path I, LinearMild q m x N g ∧
      ∀ t : I, ‖ev t g‖ ≤ splitConstant H rate σ B₀ *
        (weight rate t.val 0 * ‖x‖ + budget rate t N.val) := by
    obtain ⟨w, hw⟩ := hW x N
    have hw' := tail_memlin H hw hl W
    obtain ⟨f, n, hf, hn, ha⟩ := hw
    obtain ⟨z, h, hh, hz, hresp⟩ := hZ w f hf
    refine ⟨w+z, sum_mild R W hf hn ha hh hz, fun t => ?_⟩
    let b := 2 / (H.η / 2) * (weight rate t.val 0 * ‖x‖ + budget rate t N.val)
    have hwB (s : I) (hs : s.val ≤ t.val) : weight rate t.val s.val * ‖ev s w‖ ≤ b := by
      refine (mul_le_mul_of_nonneg_left (hw' s) (weight_pos _ _ _).le).trans ?_
      rw [mul_left_comm, mul_add, ← mul_assoc, weight_chain]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (budget_shift W N hs)) (by positivity)
    have hzu := (hresp t).trans (mul_le_mul_of_nonneg_left (response_integral W t hσ hwB) hB)
    rw [map_add]
    refine (norm_add_le _ _).trans ((add_le_add (hw' t) hzu).trans ?_)
    unfold b splitConstant
    exact le_of_eq (by ring)
  have hA : 1 ≤ splitConstant H rate σ B₀ := by
    apply one_le_mul_of_one_le_of_one_le
    · exact (one_le_div (by positivity : 0 < H.η / 2)).mpr (by linarith)
    · exact le_add_of_nonneg_right (div_nonneg hB hgap.le)
  refine ⟨hA, hl.1, fun x N => ⟨_, (hsolve x N).choose_spec.1⟩, ?_⟩
  intro x N g hg t
  obtain ⟨g', hg', hb⟩ := hsolve x N
  have hd := linear_sub R W hg hg'
  rw [sub_self, sub_self] at hd
  rw [sub_eq_zero.mp (homogeneous_zero W H hd)]
  simpa only [weight, sub_zero, budget] using hb t

/-! ## Constructing the high-velocity solution

First solve free transport with the true loss frequency and a bounded
starred source. We work with measurable representatives throughout.
-/

theorem pack_path {f : FunctionRep} {b : ℝ} (hf : Measurable f) (hb : 0 ≤ b)
    (hn : ∀ t : I, ∀ᵐ z : Point, |f (t.val,z)| * poly q z.2 ≤ b) :
    ∃ g : Path I, StateRep q (fun t => ev t g) f := by
  let k (t : I) (z : Point) := f (t.val,z) * poly q z.2
  have hk (t : I) : MemLp (k t) ∞ (volume : Measure Point) := by
    refine memLp_top_of_bound (Measurable.aestronglyMeasurable ?_) b ?_
    · unfold k
      fun_prop
    filter_upwards [hn t] with z hz
    unfold k
    rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)]
  let u (t : I) := (hk t).toLp _
  have hu (t : I) : ⇑(u t) =ᵐ[volume] k t := (hk t).coeFn_toLp
  have hnorm (t : I) : ‖u t‖ ≤ b := by
    apply Lp.norm_le_of_ae_bound_top hb
    filter_upwards [hn t, hu t] with z hz he
    rw [he]
    unfold k
    rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)]
  have hj : Joint u :=
    ⟨fun a => f a * poly q a.2.2, by fun_prop, fun t => (hu t).symm⟩
  refine ⟨pathOf u hj hnorm, hf, fun t => ?_⟩
  filter_upwards [hu t] with z hz
  change f (t.val,z) = u t z / poly q z.2
  rw [hz]
  unfold k
  rw [mul_div_cancel_right₀ _ (poly_pos _ _).ne']

/-- Scalar free characteristic with integrating factor. -/
def primitive (a x : ℝ) (r : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-a * t) * (x + ∫ s in (0 : ℝ)..t, Real.exp (a * s) * r s)

theorem primitive_spec {r : ℝ → ℝ} {b : ℝ} (a x : ℝ)
    (hi : IntervalIntegrable r volume 0 b) :
    let d := fun s => -(a * primitive a x r s) + r s
    IntervalIntegrable d volume 0 b ∧ primitive a x r b = x + ∫ s in (0 : ℝ)..b, d s := by
  let j := fun s => Real.exp (a * s) * r s
  let y := fun t => x + ∫ s in (0 : ℝ)..t, j s
  let e := fun t => Real.exp (-a * t)
  have hj : IntervalIntegrable j volume 0 b := hi.continuousOn_mul (by fun_prop)
  have hc : AbsolutelyContinuousOnInterval (fun _ => x) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hy : AbsolutelyContinuousOnInterval y 0 b :=
    hc.add (hj.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have he : AbsolutelyContinuousOnInterval e 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold e; fun_prop)
  have hp : AbsolutelyContinuousOnInterval (primitive a x r) 0 b := he.fun_mul hy
  have hd : deriv (primitive a x r) =ᵐ[volume.restrict (uIoc 0 b)]
      fun s => -(a * primitive a x r s) + r s := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [hj.ae_hasDerivAt_integral] with s hs hs'
    have h₁ : HasDerivAt y (j s) s :=
      (hs (uIoc_subset_uIcc hs') 0 (by simp)).const_add x
    have h₂ : HasDerivAt e (e s * -a) s := by
      simpa only [e, mul_one] using (((hasDerivAt_id' s).const_mul (-a)).exp)
    change deriv (e * y) s = -(a * (e s * y s)) + r s
    rw [(h₂.mul h₁).deriv]
    have hx : e s * j s = r s := by
      unfold e j
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hx]
    ring
  refine ⟨hp.intervalIntegrable_deriv.congr_ae hd, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hd, hp.integral_deriv_eq_sub,
    show primitive a x r 0 = x by simp [primitive], add_sub_cancel]

def freeRep (q : ℝ) (m : Maxwell) (x : Field) (n : FunctionRep) (a : ℝ × Point) : ℝ :=
  let z := flow (-a.1) a.2
  let v := nu m a.2.2
  Real.exp (-v * a.1) * (physical q x z +
    ∫ s, (Ioc (0 : ℝ) a.1).indicator (fun s => Real.exp (v * s) * traceAt n z s) s)

theorem freeRep_meas (q : ℝ) (m : Maxwell) (x : Field) {n : FunctionRep} (hn : Measurable n) :
    Measurable (freeRep q m x n) := by
  unfold freeRep
  dsimp only
  apply Measurable.mul (by fun_prop)
  apply Measurable.add (by unfold flow; fun_prop)
  apply integral_meas
  unfold Function.uncurry
  simp only [Set.indicator, mem_Ioc]
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  · unfold traceAt flow
    fun_prop
  · exact measurable_const

theorem freeRep_trace (q : ℝ) (m : Maxwell) (x : Field) (n : FunctionRep) (z : Point)
    {s : ℝ} (hs : 0 ≤ s) :
    traceAt (freeRep q m x n) z s = primitive (nu m z.2) (physical q x z) (traceAt n z) s := by
  have h : flow (-s) (flow s z) = z := by simp [flow, neg_smul]
  simp only [traceAt, freeRep, h, primitive, intervalIntegral.integral_of_le hs,
    integral_indicator measurableSet_Ioc]
  rfl

theorem trace_source_bound {N : sources I} {n : FunctionRep} {D : ℝ} (W : Window I)
    (hn : SourceRep q m N.val n) (hD : ∀ t, ‖N.val t‖ ≤ D) :
    ∀ᵐ z : Point, ∀ᵐ s ∂volume.restrict I,
      |traceAt n z s| * poly q z.2 ≤ nu m z.2 * D := by
  let f : FunctionRep := fun a => |n a| * poly q a.2.2
  let g : FunctionRep := fun a => nu m a.2.2 * D
  have hf : Measurable f := by have h := hn.1; unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hh := trace_ae W (hf.min hg) hf (by
    intro t
    filter_upwards [source_bound hn t] with z hz
    exact min_eq_left (hz.trans (mul_le_mul_of_nonneg_left (hD t) ((frequency m).nu_pos _).le)))
  filter_upwards [hh] with z hz
  filter_upwards [hz] with s hs
  exact min_eq_left_iff.mp hs

include W in
theorem free_exists (q : ℝ) (m : Maxwell) (x : Field) (N : sources I) :
    ∃ (u : Path I) (f n : FunctionRep), StateRep q (fun t => ev t u) f ∧
      SourceRep q m N.val n ∧ Along I q x f (freeLoss m f + n) := by
  obtain ⟨n, hn⟩ := source_rep q m N
  obtain ⟨D, hD⟩ := N.property.2
  have hD0 := (norm_nonneg _).trans (hD ⟨0,W.start⟩)
  let f := freeRep q m x n
  let d := freeLoss m f + n
  have hf : Measurable f := freeRep_meas _ _ _ hn.1
  have htr := trace_source_bound W hn hD
  have ha : Along I q x f d := by
    filter_upwards [htr] with z hz
    intro t
    have hi : IntervalIntegrable (traceAt n z) volume 0 t.val := by
      apply (intervalIntegrable_const (c := nu m z.2 * D / poly q z.2)).mono_fun'
      · have h := hn.1
        apply Measurable.aestronglyMeasurable
        unfold traceAt flow
        fun_prop
      rw [uIoc_of_le (W.nonneg t)]
      apply ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (W.past t))
      filter_upwards [hz] with s hs
      exact (le_div_iff₀ (poly_pos _ _)).mpr hs
    let r := fun s => -(nu m z.2 * primitive (nu m z.2) (physical q x z) (traceAt n z) s) +
      traceAt n z s
    have he : traceAt d z =ᵐ[volume.restrict (uIoc 0 t.val)] r := by
      rw [uIoc_of_le (W.nonneg t)]
      refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro s hs
      change -(nu m z.2 * traceAt f z s) + traceAt n z s = _
      rw [show traceAt f z s = _ from freeRep_trace q m x n z hs.1.le]
    obtain ⟨h₁,h₂⟩ := primitive_spec (nu m z.2) (physical q x z) hi
    refine ⟨h₁.congr_ae he.symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae_restrict he,
      show traceAt f z t.val = _ from freeRep_trace q m x n z (W.nonneg t)]
    exact h₂
  have hb (t : I) : ∀ᵐ z : Point, |traceAt f z t.val| * poly q z.2 ≤ ‖x‖ + D := by
    filter_upwards [ha, htr, field_ae_le x] with z hz hs hx
    have hsub := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (W.past t)) hs
    have hy : ∀ s ∈ uIcc (0 : ℝ) t.val,
        traceAt f z s = physical q x z + ∫ r in (0 : ℝ)..s, traceAt d z r := by
      rw [uIcc_of_le (W.nonneg t)]
      exact fun s hs' => (hz ⟨s, W.past t hs'⟩).2
    have h := damped_scalar (T := 0) (W.nonneg t) ((frequency m).nu_pos z.2).le
      (poly_pos q z.2).le hD0 (hz t).1 hy (by
        filter_upwards [hsub] with s he
        change weight _ _ _ * (|(-(nu m z.2 * traceAt f z s) + traceAt n z s) +
          nu m z.2 * traceAt f z s| * _) ≤ _
        simpa only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul, sub_zero,
          neg_add_eq_sub, sub_add_cancel] using he)
    simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul, physical, abs_div,
      abs_of_pos (poly_pos _ _), div_mul_cancel₀ _ (poly_pos _ _).ne'] at h
    exact h.trans (add_le_add hx le_rfl)
  have he (t : I) : ∀ᵐ z : Point, |f (t.val,z)| * poly q z.2 ≤ ‖x‖ + D := by
    let r (z : Point) := |traceAt f z t.val| * poly q z.2
    have hr : Measurable r := by unfold r traceAt flow; fun_prop
    have hmin : (fun z => min (r z) (‖x‖ + D)) =ᵐ[volume] r := by
      filter_upwards [hb t] with z hz
      exact min_eq_left hz
    filter_upwards [ae_flow (hr.min measurable_const) hr hmin (-t.val)] with z hz
    have hz' : r (flow (-t.val) z) ≤ ‖x‖ + D := min_eq_left_iff.mp hz
    have hs : flow t.val (flow (-t.val) z) = z := by simp [flow, neg_smul]
    unfold r traceAt at hz'
    rw [hs] at hz'
    exact hz'
  obtain ⟨u, hu⟩ := pack_path hf (add_nonneg (norm_nonneg _) hD0) he
  exact ⟨u, f, n, hu, hn, ha⟩

/-- A jointly measurable, uniformly starred-bounded source is admissible. -/
theorem pack_source {n : FunctionRep} {b : ℝ} (hn : Measurable n) (hb : 0 ≤ b)
    (hu : ∀ t : I, ∀ᵐ z : Point, |n (t.val,z)| * poly q z.2 ≤ nu m z.2 * b) :
    ∃ N : sources I, SourceRep q m N.val n := by
  let f (a : ℝ × Point) := n a / nu m a.2.2
  have hf : Measurable f := by unfold f; fun_prop
  have h (t : I) : ∀ᵐ z : Point, |f (t.val,z)| * poly q z.2 ≤ b := by
    filter_upwards [hu t] with z hz
    unfold f
    have hν := (frequency m).nu_pos z.2
    rw [abs_div, abs_of_pos hν, div_mul_eq_mul_div]
    exact (div_le_iff₀' hν).mpr hz
  obtain ⟨g, hg⟩ := pack_path hf hb h
  refine ⟨⟨fun t => ev t g, joint_ev g, ‖g‖, fun t => ev_le t g⟩, hn, fun t => ?_⟩
  filter_upwards [hg.2 t] with z hz
  change n (t.val,z) / nu m z.2 = ev t g z / poly q z.2 at hz
  change n (t.val,z) = ev t g z * nu m z.2 / poly q z.2
  rw [← div_mul_eq_mul_div, ← hz, div_mul_cancel₀ _ ((frequency m).nu_pos _).ne']

def TailStep (q : ℝ) (m : Maxwell) (V : ℝ) (x : Field) (N : sources I)
    (g h : Path I) : Prop :=
  ∃ f u n, StateRep q (fun t => ev t g) f ∧ StateRep q (fun t => ev t h) u ∧
    SourceRep q m N.val n ∧ Along I q x u (freeLoss m u + (tailPart m V f + n))

include W in
theorem step_exists (x : Field) (N : sources I) (g : Path I) :
    ∃ h : Path I, TailStep q m H.V x N g h := by
  obtain ⟨f, hf⟩ := state_rep q g
  obtain ⟨n, hn⟩ := source_rep q m N
  have hη := sub_nonneg.mpr H.le_one
  have ht : ∀ t : I, ∀ᵐ z : Point, |tailPart m H.V f (t.val,z)| * poly q z.2 ≤
      nu m z.2 * ((1-H.η) * ‖g‖) := by
    intro t
    filter_upwards [tail_bound H hf t] with z hz
    refine hz.trans ?_
    rw [mul_comm (1-H.η), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ev_le _ _) hη)
      ((frequency m).nu_pos _).le
  obtain ⟨P, hP⟩ := pack_source (tailPart_meas hf.1) (mul_nonneg hη (norm_nonneg _)) ht
  obtain ⟨u, k, d, hk, hd, ha⟩ := free_exists W q m x (P+N)
  have hs := hP.add hn
  refine ⟨u, f, k, n, hf, hk, hn, ha.congr_rhs W ((freeLoss_meas hk.1).add hd.1)
    ((freeLoss_meas hk.1).add hs.1) ?_⟩
  intro t
  filter_upwards [hd.2 t, hs.2 t] with z hz he
  exact congrArg (freeLoss m k (t.val,z) + ·) (hz.trans he.symm)

theorem StateRep.neg {g : Path I} {f : FunctionRep} (hf : StateRep q (fun t => ev t g) f) :
    StateRep q (fun t => ev t (-g)) (-f) := by
  simpa only [neg_one_smul, map_neg] using! hf.smul (-1)

theorem Along.sub {x y : Field} {f g h k : FunctionRep}
    (ha : Along I q x f h) (hb : Along I q y g k) :
    Along I q (x-y) (f-g) (h-k) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using ha.add (hb.smul (-1))

include R in
theorem tail_diff_bound {g h : Path I} {f k : FunctionRep}
    (hf : StateRep q (fun t => ev t g) f) (hk : StateRep q (fun t => ev t h) k) (t : I) :
    ∀ᵐ z : Point,
      |tailPart m H.V f (t.val,z) - tailPart m H.V k (t.val,z)| * poly q z.2 ≤
        nu m z.2 * ((1-H.η) * ‖g-h‖) := by
  have hd : StateRep q (fun s => ev s (g-h)) (f-k) := by
    simpa only [sub_eq_add_neg, map_add] using! hf.add hk.neg
  filter_upwards [tail_bound H hd t, damped_add_ae R hf hk.neg m t] with z hz ha
  have hneg : damped m (-k) = -damped m k := by
    simpa only [neg_one_smul] using damped_smul m k (-1)
  have hsub : tailPart m H.V f (t.val,z) - tailPart m H.V k (t.val,z) =
      tailPart m H.V (f-k) (t.val,z) := by
    simp only [tailPart, kernelPart, sub_eq_add_neg, ha, hneg, Pi.add_apply, Pi.neg_apply]
    split <;> ring
  rw [hsub]
  refine hz.trans ?_
  rw [mul_comm (1-H.η), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ev_le _ _) (sub_nonneg.mpr H.le_one))
    ((frequency m).nu_pos _).le

include R W in
theorem step_contract {g h u v : Path I} {x : Field} {N : sources I}
    (hu : TailStep q m H.V x N g u) (hv : TailStep q m H.V x N h v) :
    ‖u-v‖ ≤ (1-H.η) * ‖g-h‖ := by
  obtain ⟨f, a, n, hf, ha, hn, h₁⟩ := hu
  obtain ⟨k, b, d, hk, hb, hd, h₂⟩ := hv
  have he := h₁.sub h₂
  rw [sub_self] at he
  have hab : StateRep q (fun t => ev t (u-v)) (a-b) := by
    simpa only [sub_eq_add_neg, map_add] using! ha.add hb.neg
  have hM := mul_nonneg (sub_nonneg.mpr H.le_one) (norm_nonneg (g-h))
  have hm := ((freeLoss_meas (m := m) ha.1).add
    ((tailPart_meas (m := m) (V := H.V) hf.1).add hn.1)).sub
      ((freeLoss_meas (m := m) hb.1).add ((tailPart_meas (m := m) (V := H.V) hk.1).add hd.1))
  apply path_le W
  intro t
  have hr : ∀ v, (0 : ℝ) ≤ nu m v := fun w => ((frequency m).nu_pos w).le
  have hbound := characteristic_bound W (T := 0) hab hm he t hM hr (by
    intro s _
    filter_upwards [tail_diff_bound R H hf hk s, hn.2 s, hd.2 s] with z hz h₃ h₄
    simp only [Pi.sub_apply, Pi.add_apply, freeLoss, h₃, h₄, weight, neg_zero, zero_mul,
      Real.exp_zero, one_mul, sub_zero]
    convert hz using 3
    ring)
  simpa only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul, norm_zero, zero_add] using hbound

include R W in
theorem tail_exists (x : Field) (N : sources I) :
    ∃ w : Path I, TailMild q m H.V x N w := by
  choose T hT using step_exists W H x N
  let k : NNReal := ⟨1-H.η, sub_nonneg.mpr H.le_one⟩
  have hc : ContractingWith k T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change 1 - H.η < 1
      exact sub_lt_self 1 H.pos
    · intro u v
      rw [dist_eq_norm, dist_eq_norm]
      exact step_contract R W H (hT u) (hT v)
  let w := hc.fixedPoint T
  have hw : TailStep q m H.V x N w w := by
    have h := hT w
    rwa [show T w = w from hc.fixedPoint_isFixedPt] at h
  obtain ⟨f, u, n, hf, hu, hn, ha⟩ := hw
  refine ⟨w, u, n, hu, hn, ha.congr_rhs W ((freeLoss_meas hu.1).add
    ((tailPart_meas hf.1).add hn.1)) ((freeLoss_meas hu.1).add
      ((tailPart_meas hu.1).add hn.1)) ?_⟩
  intro t
  filter_upwards [tail_diff_bound R H hf hu t] with z hz
  rw [sub_self, norm_zero, mul_zero, mul_zero] at hz
  have h := sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left hz (poly_pos q _)))
  simp only [tailRhs, Pi.add_apply, h]

/-- The connection to the X-space estimate. All constants are fixed
independently of the chosen time horizon. -/
def Cutoff.decayRate (H : Cutoff q m) (σ : ℝ) :=
  min (H.η / 2 * (frequency m).c) (σ / 2)

theorem Cutoff.rate_ok {σ : ℝ} (H : Cutoff q m) (hσ : 0 < σ) :
    H.admissible (H.decayRate σ) ∧ H.decayRate σ < σ := by
  have := H.pos
  have := (frequency m).pos
  exact ⟨⟨lt_min (by positivity) (by positivity), min_le_left _ _⟩,
    lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

include R W in
theorem linear_bounds_of_core {σ B₀ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B₀)
    (hZ : CoreResponse q m I H.V σ B₀) :
    LinearBounds q m I (splitConstant H (H.decayRate σ) σ B₀) (H.decayRate σ) :=
  bounds_of_split R W H (H.rate_ok hσ).1 (H.rate_ok hσ).2 hB (tail_exists R W H) hZ

def solverOfCore (R : R1 q) (W : Window I) (H : Cutoff q m) {σ B₀ : ℝ}
    (hσ : 0 < σ) (hB : 0 ≤ B₀) (hZ : CoreResponse q m I H.V σ B₀) :
    LinearTheory q m I (splitConstant H (H.decayRate σ) σ B₀) (H.decayRate σ) :=
  linearTheory R W (linear_bounds_of_core R W H hσ hB hZ)

/-! ## Elementary estimates behind the cutoff -/

def momentMajorant (q : ℝ) (w : Velocity) := (1 + ‖w‖ ^ 2) ^ (-(q-2) / 2)

theorem momentMajorant_integrable (hq : 6 < q) : Integrable (momentMajorant q) := by
  have hd : (Module.finrank ℝ Velocity : ℝ) < q - 2 := by simp [Velocity]; linarith
  exact integrable_rpow_neg_one_add_norm_sq hd

theorem moment_bound {g k : Velocity → ℝ} {a D : ℝ} (hg : Weighted q a g) (hq : 6 < q)
    (hD : 0 ≤ D) (hk : ∀ w, |k w| ≤ D * (1 + ‖w‖ ^ 2)) :
    |∫ w, k w * g w| ≤ D * a * ∫ w, momentMajorant q w := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((momentMajorant_integrable hq).const_mul _)
  filter_upwards [hg.2] with w hw
  have hpoly : poly q w * momentMajorant q w = 1 + ‖w‖ ^ 2 := by
    unfold momentMajorant
    rw [poly_eq, ← Real.rpow_add (by positivity), show q / 2 + -(q - 2) / 2 = 1 by ring,
      Real.rpow_one]
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_right (hk w) (abs_nonneg _)).trans ?_
  calc
    _ = D * (|g w| * poly q w) * momentMajorant q w := by
      rw [mul_assoc D, mul_assoc, mul_assoc |g w|, hpoly]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hD)
      (by unfold momentMajorant; positivity)

def velCoeff (m : Maxwell) := 1 + ‖m.mean‖
def enCoeff (m : Maxwell) := (2 + 2 * ‖m.mean‖ ^ 2) / m.temperature + 3

theorem vel_test (m : Maxwell) (i : Fin 3) (v : Velocity) :
    |(v - m.mean) i| ≤ velCoeff m * (1 + ‖v‖ ^ 2) := by
  unfold velCoeff
  refine (PiLp.norm_apply_le (v - m.mean) i).trans ((norm_sub_le v m.mean).trans ?_)
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v,
    mul_nonneg (norm_nonneg m.mean) (sq_nonneg ‖v‖)]

theorem en_test (m : Maxwell) (w : Velocity) :
    |‖w - m.mean‖ ^ 2 / m.temperature - 3| ≤ enCoeff m * (1 + ‖w‖ ^ 2) := by
  have ht := m.temp_pos
  unfold enCoeff
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ ‖w - m.mean‖ ^ 2 / m.temperature),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h : ‖w - m.mean‖ ^ 2 ≤ (2 + 2 * ‖m.mean‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le w m.mean) 2,
      sq_nonneg (‖w - m.mean‖ - ‖m.mean‖), mul_nonneg (sq_nonneg ‖m.mean‖) (sq_nonneg ‖w‖),
      sq_nonneg (‖w‖ - ‖m.mean‖)]
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add (div_le_div_of_nonneg_right h ht.le) (by nlinarith [sq_nonneg ‖w‖])

theorem poly_shift (q : ℝ) (v : Velocity) :
    poly (q+2) v = poly q v * (1 + ‖v‖ ^ 2) := by
  rw [poly_eq, poly_eq, show (q+2)/2 = q/2+1 by ring, Real.rpow_add (by positivity),
    Real.rpow_one]

theorem projection_control (hq : 6 < q) (m : Maxwell) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {a : ℝ} {g : Velocity → ℝ}, 0 ≤ a → Weighted q a g →
      ∀ᵐ v, |localP m g v| * poly q v ≤ P * a := by
  obtain ⟨D, hD⟩ := maxwell_weighted m (q := q+2) (by linarith)
  let J₀ := ∫ w, momentMajorant q w
  let U := velCoeff m
  let E := enCoeff m
  have ht := m.temp_pos
  have hm := m.mass_pos
  have hJ : 0 ≤ J₀ := integral_nonneg fun w => by unfold momentMajorant; positivity
  have hU : 0 ≤ U := by unfold U velCoeff; positivity
  have hE : 0 ≤ E := by unfold E enCoeff; positivity
  let A₀ := (1 + 3 * U ^ 2 / m.temperature + E ^ 2 / 6) * J₀
  have hA : 0 ≤ A₀ := by unfold A₀; positivity
  refine ⟨|D| / m.mass * A₀, by positivity, ?_⟩
  intro a g ha hg
  filter_upwards [hD.2] with v hv
  let Bv := 1 + ‖v‖ ^ 2
  have hb : 1 ≤ Bv := le_add_of_nonneg_right (sq_nonneg _)
  have hb' : 0 ≤ Bv := zero_le_one.trans hb
  have h₀ : |∫ w, g w| ≤ a * J₀ := by
    simpa only [one_mul] using moment_bound (k := fun _ => 1) hg hq zero_le_one
      (by intro w; simp)
  have h₁ : |∑ i : Fin 3, (v - m.mean) i * (∫ w, (w - m.mean) i * g w)| ≤
      3 * (U * Bv * (U * a * J₀)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum (g := fun _ => U * Bv * (U * a * J₀)) ?_).trans_eq ?_
    · intro i _
      rw [abs_mul]
      exact mul_le_mul (vel_test m i v)
        (moment_bound hg hq hU (vel_test m i)) (abs_nonneg _) (mul_nonneg hU hb')
    · simp
  have h₂ := moment_bound hg hq hE (en_test m)
  have h₃ : |(∫ w, g w) + (∑ i : Fin 3, (v - m.mean) i *
      (∫ w, (w - m.mean) i * g w)) / m.temperature +
      (‖v - m.mean‖ ^ 2 / m.temperature - 3) / 6 *
      (∫ w, (‖w - m.mean‖ ^ 2 / m.temperature - 3) * g w)| ≤ Bv * A₀ * a := by
    refine (abs_add_le _ _).trans ?_
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_div, abs_of_pos ht, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    refine (add_le_add (add_le_add (h₀.trans (le_mul_of_one_le_left (mul_nonneg ha hJ) hb))
      (div_le_div_of_nonneg_right h₁ ht.le)) (mul_le_mul
      (div_le_div_of_nonneg_right (en_test m v) (by norm_num : (0 : ℝ) ≤ 6)) h₂
      (abs_nonneg _) (by change 0 ≤ E * Bv / 6; positivity))).trans ?_
    unfold A₀ J₀ U E Bv
    exact le_of_eq (by ring)
  unfold localP
  rw [abs_mul, abs_div, abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
    (div_nonneg (abs_nonneg _) hm.le)) (poly_pos q v).le).trans ?_
  calc
    _ = (|m.value v| * poly (q+2) v) / m.mass * A₀ * a := by
      rw [poly_shift]; unfold Bv; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hv.trans (le_abs_self _)) hm.le) hA) ha

theorem nu_compact (m : Maxwell) (V : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v, ‖v‖ ≤ V → nu m v ≤ D := by
  obtain ⟨a, hm⟩ := maxwell_weighted m (q := 7) (by norm_num)
  have h0 := hm.loss (by norm_num) 0
  simp only [zero_sub, norm_neg] at h0
  let k := fun w => V * m.value w + ‖w‖ * m.value w
  have hk : Integrable k := ((hm.mass (by norm_num)).const_mul V).add h0
  refine ⟨|∫ w, k w|, abs_nonneg _, fun v hv => ?_⟩
  refine le_trans (integral_mono (hm.loss (by norm_num) v) hk ?_) (le_abs_self _)
  intro w
  unfold k
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hv le_rfl))
    (m.value_pos w).le

include R in
theorem K₁_compact (m : Maxwell) (V : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {g : Velocity → ℝ} {a}, 0 ≤ a → Weighted q a g →
      ∀ᵐ v, ‖v‖ ≤ V → |K₁ m g v| * poly q v ≤ D * a := by
  obtain ⟨P, hp, hP⟩ := projection_control R.exponent m
  obtain ⟨b, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  obtain ⟨D, hd, hν⟩ := nu_compact m V
  have hr := R.pos
  refine ⟨2 * R.C * |b| * (1 + |V|) + P + D, by positivity, ?_⟩
  intro g a ha hg
  filter_upwards [hP ha hg, R.bound hm hg, hg.2] with v hv hc hw hV
  have hbr : bracket v ≤ 1 + |V| :=
    (sqrt_one_add_norm_sq_le v).trans (add_le_add le_rfl (hV.trans (le_abs_self _)))
  have hn := (frequency m).nu_pos v
  unfold K₁
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos _ _).le).trans ?_
  rw [add_mul, add_mul (_ + P) D]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (poly_pos _ _).le).trans ?_
    rw [add_mul, add_mul _ P, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
    apply add_le_add _ hv
    refine (mul_le_mul_of_nonneg_left hc.2 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    have hb := mul_le_mul_of_nonneg_right (le_abs_self b) ha
    calc
      _ = 2 * R.C * (b * a) * bracket v := by ring
      _ ≤ 2 * R.C * (|b| * a) * (1 + |V|) := mul_le_mul
        (mul_le_mul_of_nonneg_left hb (by positivity)) hbr (bracket_pos v).le (by positivity)
      _ = _ := by ring
  · rw [abs_mul, abs_of_pos hn, mul_assoc]
    exact mul_le_mul (hν v hV) hw (mul_nonneg (abs_nonneg _) (poly_pos _ _).le) hd

theorem gain_abs {g : Velocity → ℝ} {v : Velocity}
    (hc : Converges m.value (fun w => |g w|) v) :
    |gain m.value g v| ≤ gain m.value (fun w => |g w|) v := by
  change |1 / 2 * (∫ w, angular m.value g v w)| ≤
    1 / 2 * (∫ w, angular m.value (fun w => |g w|) v w)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hc.outer
  filter_upwards [hc.inner] with w hw
  apply norm_integral_le_of_norm_le hw
  filter_upwards with σ
  simp only [kernel, Real.norm_eq_abs, abs_mul, abs_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_pos (m.value_pos _), le_refl]

theorem loss_abs {g : Velocity → ℝ} {v : Velocity}
    (hc : Integrable (fun w => ‖v - w‖ * |g w|)) :
    |collisionRate g v| ≤ collisionRate (fun w => |g w|) v := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hc
  filter_upwards with w
  simp only [Real.norm_eq_abs, abs_mul, abs_norm, le_refl]

include R in
theorem cutoff_exists (G₀ : GainLarge q m) : Nonempty (Cutoff q m) := by
  obtain ⟨P, hp, hP⟩ := projection_control R.exponent m
  obtain ⟨b, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  let V := max G₀.V (P / (G₀.η * (frequency m).c))
  obtain ⟨D, hd, hD⟩ := K₁_compact R m V
  have hη := G₀.pos
  have hc := (frequency m).pos
  refine ⟨V, G₀.η, D, hη, by linarith [G₀.le_half], hd, ?_, hD⟩
  intro g a ha hg
  have habs : Weighted q a (fun w => |g w|) := by
    refine ⟨hg.1.abs, ?_⟩
    simpa only [abs_abs] using hg.2
  filter_upwards [G₀.high ha habs (fun _ => abs_nonneg _), hP ha hg, R.bound hm habs]
    with v hl hv hb hV
  have hv₁ : P / (G₀.η * (frequency m).c) < ‖v‖ := (le_max_right _ _).trans_lt hV
  have hv₂ : G₀.V < ‖v‖ := (le_max_left _ _).trans_lt hV
  have hbr : ‖v‖ ≤ bracket v := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hPν : P ≤ G₀.η * nu m v := by
    refine ((div_lt_iff₀' (mul_pos hη hc)).mp hv₁).le.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hbr hc.le).trans
      ((frequency m).lower v)) hη.le
  have he : K₁ m g v = 2 * gain m.value g v - m.value v * collisionRate g v - localP m g v := by
    unfold K₁ collision nu
    ring
  rw [he]
  have hu := gain_abs hb.1
  have hw := loss_abs (habs.loss R.exponent v)
  have hk : |2 * gain m.value g v - m.value v * collisionRate g v| ≤
      2 * gain m.value (fun w => |g w|) v + m.value v * collisionRate (fun w => |g w|) v := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (m.value_pos _), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num))
      (mul_le_mul_of_nonneg_left hw (m.value_pos _).le)
  refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hk le_rfl))
    (poly_pos q v).le).trans ?_
  rw [add_mul]
  refine (add_le_add (hl hv₂) (hv.trans (mul_le_mul_of_nonneg_right hPν ha))).trans ?_
  exact le_of_eq (by ring)

def cutoff (R : R1 q) (G₀ : GainLarge q m) : Cutoff q m := (cutoff_exists R G₀).some

/-! ## Connection to the linear estimate in the Gaussian X norm -/

theorem normAt_nonneg (w : Path I) (s : ℝ) : 0 ≤ normAt w s := by
  unfold normAt
  split
  · exact norm_nonneg _
  · exact le_rfl

theorem normAt_eval (w : Path I) (s : I) : normAt w s.val = ‖ev s w‖ := by
  rw [normAt, dite_eq_left s.property]

include W in
/-- Slice norms are measurable even though strong measurability as a map
to L∞ need not hold. Use the measure of each superlevel section. -/
theorem normAt_measurable (w : Path I) : Measurable (normAt w) := by
  obtain ⟨f, hm, hf⟩ := joint_ev w
  apply measurable_of_Iic
  intro b
  by_cases hb : 0 ≤ b
  · let E := {a : ℝ × Point | ¬ ‖f a‖ ≤ b}
    have hE : MeasurableSet E := (measurableSet_le hm.norm measurable_const).compl
    have he : normAt w ⁻¹' Iic b =
        Iᶜ ∪ {s : ℝ | (volume : Measure Point) (Prod.mk s ⁻¹' E) = 0} := by
      ext s
      change normAt w s ≤ b ↔ s ∉ I ∨ (volume : Measure Point) (Prod.mk s ⁻¹' E) = 0
      by_cases hs : s ∈ I
      · simp only [hs, not_true_eq_false, false_or]
        let t : I := ⟨s,hs⟩
        rw [show normAt w s = ‖ev t w‖ from normAt_eval w t]
        change ‖ev t w‖ ≤ b ↔ volume {z : Point | ¬ ‖f (s,z)‖ ≤ b} = 0
        rw [← ae_iff]
        constructor
        · intro h
          filter_upwards [hf t, field_ae_le (ev t w)] with z hz hu
          exact (congrArg Norm.norm hz).trans_le (hu.trans h)
        · intro h
          apply Lp.norm_le_of_ae_bound_top hb
          filter_upwards [hf t, h] with z hz hu
          exact (congrArg Norm.norm hz.symm).trans_le hu
      · simp [normAt, hs, hb]
    rw [he]
    exact W.measurable.compl.union
      (measurableSet_eq_fun (measurable_measure_prodMk_left hE) measurable_const)
  · have h : normAt w ⁻¹' Iic b = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun s hs => hb ((normAt_nonneg w s).trans hs)
    rw [h]
    exact MeasurableSet.empty

/-- The paper's Gaussian weight ⟨v⟩² / √M. -/
def Xweight (m : Maxwell) (v : Velocity) := (1 + ‖v‖ ^ 2) / Real.sqrt (m.value v)

theorem Xweight_pos (m : Maxwell) (v : Velocity) : 0 < Xweight m v :=
  div_pos (by positivity) (Real.sqrt_pos.mpr (m.value_pos v))

theorem Xweight_compact (m : Maxwell) (V : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖v‖ ≤ V → Xweight m v ≤ K := by
  have hm : Continuous m.value := by unfold Maxwell.value; fun_prop
  have hc : Continuous (Xweight m) := by
    unfold Xweight
    exact (by fun_prop : Continuous (fun v : Velocity => 1 + ‖v‖ ^ 2)).div hm.sqrt
      (fun v => (Real.sqrt_pos.mpr (m.value_pos v)).ne')
  obtain ⟨C₀, hC⟩ := (isCompact_closedBall (0 : Velocity) V).bddAbove_image hc.continuousOn
  refine ⟨|C₀|, abs_nonneg _, fun v hv => ?_⟩
  exact (hC ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hv, rfl⟩).trans
    (le_abs_self _)

theorem X_embedding (hq : 6 < q) (m : Maxwell) :
    ∃ L : ℝ, 0 < L ∧ ∀ᵐ z : Point, poly q z.2 ≤ L * Xweight m z.2 := by
  obtain ⟨D, hD⟩ := maxwell_weighted m (q := q+q) (by linarith)
  refine ⟨Real.sqrt (|D|+1), by positivity, ?_⟩
  have he : ∀ᵐ v : Velocity, poly q v ≤ Real.sqrt (|D|+1) * Xweight m v := by
    filter_upwards [hD.2] with v hv
    have hsq : poly (q+q) v = poly q v ^ 2 := by
      unfold poly
      rw [Real.rpow_add (bracket_pos _), sq]
    rw [hsq, abs_of_pos (m.value_pos v)] at hv
    have h : poly q v * Real.sqrt (m.value v) ≤ Real.sqrt (|D|+1) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (m.value_pos v).le, mul_comm]
      linarith [le_abs_self D]
    rw [Xweight, ← mul_div_assoc]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (m.value_pos v))).mpr
      (h.trans (le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg ‖v‖])))
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Velocity))).ae he

include R in
theorem core_X_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {I : Set ℝ} (w : Path I) (f : FunctionRep), StateRep q (fun t => ev t w) f →
      ∀ t : I, ∀ᵐ z : Point, |corePart m H.V f (t.val,z)| * Xweight m z.2 ≤ K * ‖ev t w‖ := by
  obtain ⟨K,hK,hu⟩ := Xweight_compact m H.V
  refine ⟨K * H.D, mul_nonneg hK H.D_nonneg, ?_⟩
  intro I w f hf t
  filter_upwards [core_bound H hf t] with z hz
  by_cases hv : H.V < ‖z.2‖
  · have h0 : corePart m H.V f (t.val,z) = 0 := by
      simp only [corePart, Pi.sub_apply, tailPart, ite_eq_left hv, sub_self]
    rw [h0, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hK H.D_nonneg) (norm_nonneg _)
  have hq : 0 ≤ q := by linarith [R.exponent]
  have hp : 1 ≤ poly q z.2 := Real.one_le_rpow
    (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖z.2‖])) hq
  rw [mul_comm _ (Xweight _ _), mul_assoc K]
  exact mul_le_mul (hu _ (not_lt.mp hv))
    ((le_mul_of_one_le_right (abs_nonneg _) hp).trans hz) (abs_nonneg _) hK

/-- The sole linear evolution input after the two velocity-only companion
facts. A jointly measurable source with a bounded measurable X envelope
has a zero-datum linear response satisfying the Gaussian convolution bound.
The quantifier over the phase-space exceptional set precedes the time one. -/
def GaussianResponse (m : Maxwell) (I : Set ℝ) (σ B₀ : ℝ) : Prop :=
  ∀ (n : FunctionRep) (b : ℝ → ℝ), Measurable n → Measurable b →
    (∃ D : ℝ, ∀ t : I, 0 ≤ b t.val ∧ b t.val ≤ D) →
    (∀ t : I, ∀ᵐ z : Point, |n (t.val,z)| * Xweight m z.2 ≤ b t.val) →
    ∃ h : FunctionRep, Measurable h ∧
      (∀ᵐ z : Point, ∀ t : I,
        IntervalIntegrable (traceAt (damped m h + n) z) volume 0 t.val ∧
        traceAt h z t.val = ∫ s in (0 : ℝ)..t.val, traceAt (damped m h + n) z s) ∧
      ∀ t : I, ∀ᵐ z : Point, |h (t.val,z)| * Xweight m z.2 ≤
        B₀ * ∫ s in (0 : ℝ)..t.val, weight σ t.val s * b s

include R in
theorem core_of_gaussian {σ B₀ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B₀) (H : Cutoff q m) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ {I : Set ℝ}, Window I → GaussianResponse m I σ B₀ →
      CoreResponse q m I H.V σ B₁ := by
  obtain ⟨L₀, hL, hL'⟩ := X_embedding R.exponent m
  obtain ⟨K, hK, hK'⟩ := core_X_bound R H
  let B₁ := L₀ * B₀ * K
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  refine ⟨B₁, hB₁, ?_⟩
  intro I W hX w f hf
  let b := fun s => K * normAt w s
  let n := corePart m H.V f
  have hn : Measurable n := corePart_meas hf.1
  have hb : Measurable b := measurable_const.mul (normAt_measurable W w)
  have hbw (t : I) : 0 ≤ b t.val ∧ b t.val ≤ K * ‖w‖ := by
    unfold b
    rw [normAt_eval]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left (ev_le t w) hK⟩
  obtain ⟨h, hh, ha, hest⟩ := hX n b hn hb ⟨_, hbw⟩ (fun t => by
    unfold b
    rw [normAt_eval]
    exact hK' w f hf t)
  let Jt (t : I) := ∫ s in (0 : ℝ)..t.val, weight σ t.val s * normAt w s
  have hpoly (t : I) : ∀ᵐ z : Point, |h (t.val,z)| * poly q z.2 ≤ B₁ * Jt t := by
    filter_upwards [hest t, hL'] with z hz hle
    refine (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hz hL.le).trans ?_
    unfold b Jt B₁
    simp only [mul_left_comm (weight σ t.val _) K, intervalIntegral.integral_const_mul]
    exact le_of_eq (by ring)
  have hJ (t : I) : Jt t ≤ ‖w‖ / σ := by
    simpa only [sub_zero] using response_integral W (w := w) (B₁ := ‖w‖) t hσ (by
      intro s _
      simpa only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] using ev_le s w)
  have hpack (t : I) : ∀ᵐ z : Point, |h (t.val,z)| * poly q z.2 ≤ B₁ * (‖w‖ / σ) := by
    filter_upwards [hpoly t] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_left (hJ t) hB₁)
  obtain ⟨u, hu⟩ := pack_path hh (by positivity : 0 ≤ B₁ * (‖w‖ / σ)) hpack
  refine ⟨u, h, hu, ?_, fun t => ?_⟩
  · filter_upwards [ha, (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Point)))]
      with z hz h0
    intro t
    refine ⟨(hz t).1, ?_⟩
    simp only [physical, h0, Pi.zero_apply, zero_div, zero_add]
    exact (hz t).2
  · have hnn : 0 ≤ Jt t := by
      apply intervalIntegral.integral_nonneg (W.nonneg t)
      intro s _
      exact mul_nonneg (weight_pos _ _ _).le (normAt_nonneg _ _)
    apply Lp.norm_le_of_ae_bound_top (mul_nonneg hB₁ hnn)
    filter_upwards [hpoly t, hu.2 t] with z hz he
    rw [he, physical, abs_div, abs_of_pos (poly_pos q _), div_mul_cancel₀ _ (poly_pos _ _).ne'] at hz
    exact hz

include R in
/-- Uniform in the window. This is the bridge from the inhomogeneous
X-space estimate to existence and (memlin) in the polynomial space. -/
theorem linear_of_gaussian (G₀ : GainLarge q m) {σ B₀ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B₀) :
    ∃ (A l : ℝ), 1 ≤ A ∧ 0 < l ∧ ∀ {I : Set ℝ}, Window I → GaussianResponse m I σ B₀ →
      LinearBounds q m I A l := by
  let H := cutoff R G₀
  obtain ⟨B₁, hb, hcore⟩ := core_of_gaussian R hσ hB H
  let l := H.decayRate σ
  have hl : 0 < l := (H.rate_ok hσ).1.1
  have hgap : 0 < σ - l := sub_pos.mpr (H.rate_ok hσ).2
  have hη := H.pos
  have hη' := H.le_one
  have hA : 1 ≤ splitConstant H l σ B₁ := by
    apply one_le_mul_of_one_le_of_one_le
    · exact (one_le_div (by positivity : 0 < H.η / 2)).mpr (by linarith)
    · exact le_add_of_nonneg_right (div_nonneg hb hgap.le)
  exact ⟨_, l, hA, hl, fun {I} W hX => linear_bounds_of_core R W H hσ hb (hcore W hX)⟩

/-! ## Proposition 3.1 -/

theorem fading_of_solver :
    FadingMemory q m I W (epsilon R F A) (C F A) rate (G R F W L) where
  existence := fun hp hx => G_spec R F W L hp hx
  unique := by
    intro p x hp hx g he hg
    obtain ⟨hu,hb⟩ := (system R F W L).G_spec hp hx
    exact (system R F W L).unique ((forced_iff R F W L).mp he) hu (path_le W g _ hg) hb
  forget := fun hp hx hy => forget R F W L hp hx hy
  history := by
    intro p h x hp hh hx s t hst agree
    exact history R F W L hp hh hx hst agree
  reconstruction := by
    intro g he hg hp
    obtain ⟨p, hP, hb, hx, hEq, hB⟩ := reconstruction R F he hg hp W L
    exact ⟨p, hP, hb, hx, (system R F W L).zero_small, hEq, hB⟩

include R in
/-- Proposition 3.1 for the whole-space hard-sphere equation.
The constants precede the time window. Only the Gaussian response on
the chosen window is needed to use the functional there. -/
theorem proposition31 (G₀ : GainLarge q m) {σ B₀ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B₀) :
    ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧ ∀ {I : Set ℝ} (W : Window I),
      GaussianResponse m I σ B₀ → ∃ fn : Functional I ε, FadingMemory q m I W ε C l fn := by
  obtain ⟨A, l, hA, hl, hlin⟩ := linear_of_gaussian R G₀ hσ hB
  let F := frequency m
  have hc : 1 ≤ C F A := by
    unfold C
    exact one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨_, _, l, epsilon_pos R F A hA, hc, hl, ?_⟩
  intro I W hX
  let L := linearTheory R W (hlin W hX)
  exact ⟨G R F W L, fading_of_solver R F W L⟩

/-! ## From homogeneous Gaussian decay to the inhomogeneous input -/

/-- Representatives of the damped homogeneous flow S₁ at elapsed time τ. -/
abbrev Propagator := ℝ → (Point → ℝ) → Point → ℝ

/-- The X estimate for initial data. No time-dependent source appears here. -/
def GaussianDecay (m : Maxwell) (S : Propagator) (σ B₀ : ℝ) : Prop :=
  ∀ (τ : ℝ), 0 ≤ τ → ∀ (g : Point → ℝ) (D : ℝ), Measurable g → 0 ≤ D →
    (∀ᵐ z : Point, |g z| * Xweight m z.2 ≤ D) →
      ∀ᵐ z : Point, |S τ g z| * Xweight m z.2 ≤ B₀ * Real.exp (-σ * τ) * D

def propagated (S : Propagator) (n : FunctionRep) (t : ℝ) (a : ℝ × Point) :=
  if a.1 ∈ Ioc (0 : ℝ) t then S (t-a.1) (fun z => n (a.1,z)) a.2 else 0

/-- Linear Duhamel representation and measurability. The estimates are
separate. Values of S at negative times are immaterial and may be set to zero. -/
def DuhamelLaw (m : Maxwell) (I : Set ℝ) (S : Propagator) : Prop :=
  ∀ (n : FunctionRep), Measurable n →
    (∃ D : ℝ, ∀ t : I, ∀ᵐ z : Point, |n (t.val,z)| * Xweight m z.2 ≤ D) →
    ∃ h : FunctionRep, Measurable h ∧
      (∀ᵐ z : Point, ∀ t : I,
        IntervalIntegrable (traceAt (damped m h + n) z) volume 0 t.val ∧
        traceAt h z t.val = ∫ s in (0 : ℝ)..t.val, traceAt (damped m h + n) z s) ∧
      ∀ t : I, Measurable (propagated S n t.val) ∧
        ∀ᵐ z : Point, h (t.val,z) =
          ∫ s in (0 : ℝ)..t.val, propagated S n t.val (s,z)

@[fun_prop] theorem Xweight_meas (m : Maxwell) : Measurable (Xweight m) := by
  unfold Xweight
  fun_prop

include W in
/-- Fubini in (s,x,v) and scalar integration give the response estimate.
No Bochner measurability of the source in L∞ is required. -/
theorem gaussianResponse_of_duhamel {σ B₀ : ℝ} {S : Propagator}
    (hdec : GaussianDecay m S σ B₀) (hd : DuhamelLaw m I S) :
    GaussianResponse m I σ B₀ := by
  intro n b hn hb hbd hsrc
  obtain ⟨D, hbD⟩ := hbd
  have hN (t : I) : ∀ᵐ z : Point, |n (t.val,z)| * Xweight m z.2 ≤ D := by
    filter_upwards [hsrc t] with z hz
    exact hz.trans (hbD t).2
  obtain ⟨h, hh, ha, hint⟩ := hd n hn ⟨D,hN⟩
  refine ⟨h, hh, ha, fun t => ?_⟩
  have h₀ := W.nonneg t
  let u := propagated S n t.val
  let a := fun s => B₀ * (weight σ t.val s * b s)
  have hu : Measurable u := (hint t).1
  have hm : Measurable a := by unfold a weight; fun_prop
  have hs : ∀ᵐ z : Point, ∀ᵐ s ∂volume.restrict (Ioc 0 t.val),
      ‖u (s,z) * Xweight m z.2‖ ≤ a s := by
    have hm' : Measurable (fun x : ℝ × Point => ‖u x * Xweight m x.2.2‖) := by fun_prop
    apply (Measure.ae_ae_comm (p := fun s z => ‖u (s,z) * Xweight m z.2‖ ≤ a s)
      (measurableSet_le hm' (hm.comp measurable_fst))).mp
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro s hs'
    let r : I := ⟨s, W.past t (Ioc_subset_Icc_self hs')⟩
    have hpt := hdec (t.val-s) (sub_nonneg.mpr hs'.2) (fun z => n (s,z)) (b s)
      (meas_slice_time hn s) (hbD r).1 (hsrc r)
    filter_upwards [hpt] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Xweight_pos _ _)]
    rw [mul_assoc] at hz
    unfold u propagated
    rw [ite_eq_left hs']
    exact hz
  have hbi : IntervalIntegrable b volume 0 t.val := by
    apply (intervalIntegrable_const (c := D)).mono_fun' hb.aestronglyMeasurable
    rw [uIoc_of_le h₀]
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro s hs'
    have hh' := hbD ⟨s, W.past t (Ioc_subset_Icc_self hs')⟩
    change 0 ≤ b s ∧ b s ≤ D at hh'
    change ‖b s‖ ≤ D
    rw [Real.norm_eq_abs, abs_of_nonneg hh'.1]
    exact hh'.2
  have hai : IntervalIntegrable a volume 0 t.val :=
    (hbi.continuousOn_mul (g := weight σ t.val) (by unfold weight; fun_prop)).const_mul _
  filter_upwards [hs, (hint t).2] with z hz he
  have hle := intervalIntegral.norm_integral_le_of_norm_le h₀ (ae_imp_of_ae_restrict hz) hai
  unfold a at hle
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Xweight_pos _ _)] at hle
  rw [he]
  exact hle

include R in
theorem proposition31_of_duhamel (G₀ : GainLarge q m) {σ B₀ : ℝ} {S : Propagator}
    (hσ : 0 < σ) (hB : 0 ≤ B₀) (hdec : GaussianDecay m S σ B₀) :
    ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧ ∀ {I : Set ℝ} (W : Window I),
      DuhamelLaw m I S → ∃ fn : Functional I ε, FadingMemory q m I W ε C l fn := by
  obtain ⟨ε, C₀, l, he, hc, hl, hf⟩ := proposition31 R G₀ hσ hB
  exact ⟨ε, C₀, l, he, hc, hl, fun {I} W hd => hf W (gaussianResponse_of_duhamel W hdec hd)⟩

namespace FadingMemory

variable {W : Window I} {ε C l : ℝ} {fn : Functional I ε}

/-- Any jointly measurable physical forcing with the polynomial bound
defines an admissible history and has exactly one small solution. -/
theorem existsUnique_of_representative (h : FadingMemory q m I W ε C l fn)
    (hε : 0 < ε) {p : FunctionRep} (hp : Measurable p)
    (hb : ∀ t : I, ∀ᵐ z : Point, |p (t.val,z)| * poly q z.2 ≤ ε)
    {x : Field} (hx : ‖x‖ ≤ ε) :
    ∃ u : Path I, StateRep q (fun t => ev t u) p ∧ ‖u‖ ≤ ε ∧
      ∃! g : Path I, Forced q m u x g ∧ ∀ t, ‖ev t g‖ ≤ C * ε := by
  obtain ⟨u,hu⟩ := pack_path hp hε.le hb
  have hsmall : ‖u‖ ≤ ε := by
    apply path_le W
    intro t
    apply Lp.norm_le_of_ae_bound_top hε.le
    filter_upwards [hb t, hu.2 t] with z hz he
    rw [he, physical, abs_div, abs_of_pos (poly_pos q _), div_mul_cancel₀ _ (poly_pos _ _).ne'] at hz
    exact hz
  have hg := h.existence hsmall hx
  exact ⟨u, hu, hsmall, fn u x hsmall hx, ⟨hg.1, hg.2.2⟩,
    fun _ hh => h.unique hsmall hx hh.1 hh.2⟩

/-- Values beyond the observation time cannot affect the state there. -/
theorem causal (h : FadingMemory q m I W ε C l fn) (hc : 1 ≤ C)
    {p u : Path I} {x : Field} (hp : ‖p‖ ≤ ε) (hu : ‖u‖ ≤ ε) (hx : ‖x‖ ≤ ε)
    (t : I) (he : ∀ s : I, s.val ≤ t.val → ev s p = ev s u) :
    ev t (fn p x hp hx) = ev t (fn u x hu hx) := by
  have hb := h.history hp hu hx (s := t) (t := t) le_rfl (fun r _ hr => he r hr)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine hb.trans (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (zero_le_one.trans hc) (Real.exp_pos _).le) ?_)
  apply pastSup_le
  intro r hr
  rw [he r hr, sub_self, norm_zero]

end FadingMemory

include R in
/-- Uniform formulation, with all analytical inputs supplied up front. -/
theorem proposition31_uniform (G₀ : GainLarge q m) {σ B₀ : ℝ} {S : Propagator}
    (hσ : 0 < σ) (hB : 0 ≤ B₀) (hdec : GaussianDecay m S σ B₀)
    (hd : ∀ {I : Set ℝ}, Window I → DuhamelLaw m I S) :
    ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧ ∀ {I : Set ℝ} (W : Window I),
      ∃ fn : Functional I ε, FadingMemory q m I W ε C l fn := by
  obtain ⟨ε, C₀, l, he, hc, hl, hf⟩ := proposition31_of_duhamel R G₀ hσ hB hdec
  exact ⟨ε, C₀, l, he, hc, hl, fun {I} W => hf W (hd W)⟩

end
end ExactFluid.MemoryPDE
