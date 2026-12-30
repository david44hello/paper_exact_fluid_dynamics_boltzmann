-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Conservation

@[expose] public section

noncomputable section
namespace ExactFluid.ModeEnergy
open MeasureTheory MeasureTheory.Measure Set Filter Topology Fluid
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate

/-! # Slow Fourier modes in Proposition 2.7

* `fourier_unique` applies the torus Hilbert basis on almost every velocity
  slice. `Represents.moments_iff` identifies the five fields with the
  projection onto the span of the Maxwellian collision invariants.
* `Mode` records a finite-dimensional invariant subspace of the normalized
  generator at k / ρ, its spectral cutoff and the conjugated coefficient.
  `Mode.reversed` derives the energy inequalities and the growth bound.
* `slowEstimates` accepts the separate spectral estimate directly.
  `Grad.dissipation` passes from frequency-weighted dissipation to a fixed gap.
* `linearCollision_iff_kinetic` identifies the relative density graph with
  the real and imaginary parts of 2Q(M, ·). The graph has an explicit
  integrability condition, proved automatically for L² data.
* `determination` chooses all constants before the physical mass. Take m to
  be the fixed unit-mass centered Maxwellian in the proof of the paper.
-/

variable {q ρ γ : ℝ} {g : Gas} {k : Wave}

/-- The torus Haar normalization used by the multivariate Fourier basis. -/
def haar : Measure Box :=
  Measure.pi fun _ : Fin 3 => @AddCircle.haarAddCircle 1 (by infer_instance)

theorem volume_eq_haar : (volume : Measure Box) = haar := by
  change Measure.pi (fun _ : Fin 3 => (volume : Measure (AddCircle (1 : ℝ)))) = _
  simp only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rfl

theorem character_eq (k : Wave) (x : Box) :
    character k x = UnitAddTorus.mFourier (-k) x := by
  simp only [character, UnitAddTorus.mFourier, Fin.sum_univ_three, Fin.prod_univ_three,
    AddCircle.toCircle_add, Circle.coe_mul, ContinuousMap.coe_mk, Pi.neg_apply,
    AddCircle.fourier_apply]

theorem torus_unique (f : Box → ℂ) (hf : MemLp f 2)
    (hz : ∀ k : Wave, (∫ x, character k x * f x) = 0) :
    ∀ᵐ x, f x = 0 := by
  rw [volume_eq_haar] at hf hz ⊢
  let F := hf.toLp f
  have hF (k : Wave) : UnitAddTorus.mFourierCoeff F k = 0 := by
    refine Eq.trans ?_ (hz k)
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change UnitAddTorus.mFourier (-k) x * hf.toLp f x = _
    rw [hx, character_eq]
  have hs := UnitAddTorus.hasSum_mFourier_series_L2 F
  have he : F = 0 := hs.unique (hasSum_zero.congr_fun fun k =>
    (congrArg (fun c : ℂ => c • UnitAddTorus.mFourierLp 2 k) (hF k)).trans (zero_smul _ _))
  have hc : F =ᵐ[haar] f := hf.coeFn_toLp
  rw [he] at hc
  exact hc.symm.trans (Lp.coeFn_zero ℂ 2 haar)

theorem measurable_density (q : ℝ) (g : Gas) : Measurable (density q g) := by
  have := (Lp.stronglyMeasurable g).measurable
  unfold density bracket
  fun_prop

theorem density_slices (q : ℝ) (g : Gas) :
    ∀ᵐ v : Velocity, MemLp (fun x : Box => (density q g (x,v) : ℂ)) 2 := by
  have hb : ∀ᵐ v : Velocity, ∀ᵐ x : Box, |density q g (x,v)| * bracket v ^ q ≤ ‖g‖ :=
    ae_ae_of_ae_prod (μ := (volume : Measure Velocity)) (ν := (volume : Measure Box))
      (p := fun z => |density q g z.swap| * bracket z.1 ^ q ≤ ‖g‖)
      (measurePreserving_swap.quasiMeasurePreserving.ae (Conservation.density_bound q g))
  filter_upwards [hb] with v hv
  have hm := (measurable_density q g).comp (measurable_prodMk_right (y := v))
  apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    (‖g‖ / bracket v ^ q)
  filter_upwards [hv] with x hx
  simp only [Function.comp_apply]
  rw [Complex.norm_real, le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos v) q)]
  exact hx

/-- Completeness on the spatial torus, with a single exceptional set in velocity
for the countable set of frequencies. No regularity of the slow space is used. -/
theorem fourier_unique (hz : ∀ k, ¬ active q g k) : g = 0 := by
  have ha : ∀ᵐ v, ∀ k, coefficient q g k v = 0 :=
    ae_all_iff.mpr fun k => not_not.mp (hz k)
  have he : ∀ᵐ v : Velocity, ∀ᵐ x : Box, g (x,v) = 0 := by
    filter_upwards [ha, density_slices q g] with v hv hi
    filter_upwards [torus_unique _ hi hv] with x hx
    have hp := (Real.rpow_pos_of_pos (bracket_pos v) q).ne'
    simpa [density, div_eq_zero_iff, hp] using hx
  have hm := (Lp.stronglyMeasurable g).measurable
  have hs : MeasurableSet {z : Phase | g z = 0} := measurableSet_eq_fun hm measurable_const
  have ht := (ae_ae_comm (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
    (p := fun x v => g (x,v) = 0) hs).mpr he
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ ∞ volume).symm
  exact (ae_prod_iff_ae_ae (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
    (p := fun z => g z = 0) hs).mpr ht

/-- Fubini for signed slow data, with the velocity weight still in the density. -/
theorem moment_integrable (hq : 6 < q) (g : Gas) (k : Wave) (j : Fin 5) :
    Integrable (fun z : Phase =>
      character k z.1 * (invariantTest z.2 j * density q g z : ℝ)) := by
  have hw : Conservation.Weighted q ‖g‖ (fun z => |density q g z|) := by
    filter_upwards [Conservation.density_bound q g] with z hz
    exact ⟨abs_nonneg _, by simpa only [abs_abs]⟩
  apply (Conservation.integrable_major hq ‖g‖).mono'
  · have := measurable_density q g
    have := Fluid.char_measurable k
    have := Fluid.measurable_test j
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hw.test_bound (norm_nonneg _) k j] with z hz
    simpa only [Conservation.test, norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_abs, Fluid.char_norm, one_mul, mul_one, abs_mul, mul_comm] using hz

theorem moment_eq_integral (hq : 6 < q) (g : Gas) (k : Wave) (j : Fin 5) :
    momentAt q g k j = ∫ v, (invariantTest v j : ℂ) * coefficient q g k v := by
  refine (integral_prod_symm _ (moment_integrable hq g k j)).trans ?_
  apply integral_congr_ae
  filter_upwards with v
  rw [coefficient, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  push_cast
  ring

/-! ## Velocity space conjugated by the square root of the Maxwellian -/

theorem row_ae (m : Maxwell) (j : Fin 5) : row m j =ᵐ[volume] rowFun m j :=
  (row_L2 m j).coeFn_toLp

/-- The actual coefficient, in Lebesgue L² after division by √M. -/
def Represents (m : Maxwell) (q : ℝ) (g : Gas) (k : Wave) (u : H) : Prop :=
  ∀ᵐ v, coefficient q g k v = ↑(Real.sqrt (m.value v)) * u v

variable {m : Maxwell} {u : H}

theorem Represents.ne_zero (hr : Represents m q g k u) (ha : active q g k) : u ≠ 0 := by
  rintro rfl
  apply ha
  filter_upwards [hr, Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv h0
  rw [hv, h0]
  simp

theorem Represents.moment (hr : Represents m q g k u) (hq : 6 < q) (j : Fin 5) :
    momentAt q g k j = inner ℂ (row m j) u := by
  rw [moment_eq_integral hq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr, row_ae m j] with v hv hj
  rw [hv, hj, RCLike.inner_apply, rowFun, Complex.conj_ofReal]
  push_cast
  ring

theorem project_eq_zero_iff (m : Maxwell) (u : H) :
    project m u = 0 ↔ ∀ j, inner ℂ (row m j) u = 0 := by
  rw [project, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  constructor
  · exact fun h j => h _ (Submodule.subset_span (mem_range_self j))
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact h j
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

theorem Represents.moments_iff (hr : Represents m q g k u) (hq : 6 < q) :
    (∀ j, momentAt q g k j = 0) ↔ project m u = 0 := by
  simp_rw [hr.moment hq, project_eq_zero_iff]

/-! ## Multiplication by velocity on the five-dimensional span -/

theorem velocity_mem (x : H) (hx : x ∈ macroSpace m) :
    MemLp (fun v : Velocity => (‖v‖ : ℂ) * x v) 2 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    apply (row_memLp m j 1).ae_eq
    filter_upwards [row_ae m j] with v hv
    rw [hv, pow_one]
  | zero =>
    apply (MemLp.zero (α := Velocity) (ε := ℂ) (p := 2) (μ := volume)).ae_eq
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv
    simp only [hv, Pi.zero_apply, mul_zero]
  | add x y _ _ hx hy =>
    apply (hx.add hy).ae_eq
    filter_upwards [Lp.coeFn_add x y] with v hv
    simp only [hv, Pi.add_apply, mul_add]
  | smul a x _ hx =>
    apply (hx.const_mul a).ae_eq
    filter_upwards [Lp.coeFn_smul a x] with v hv
    simp only [hv, Pi.smul_apply, smul_eq_mul]
    ring

def velocityMul (m : Maxwell) (x : macroSpace m) : H :=
  (velocity_mem x.val x.property).toLp _

theorem velocityMul_ae (x : macroSpace m) :
    velocityMul m x =ᵐ[volume] (fun v : Velocity => (‖v‖ : ℂ) * x.val v) :=
  (velocity_mem x.val x.property).coeFn_toLp

def velocityMap (m : Maxwell) : macroSpace m →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := velocityMul m
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [velocityMul_ae (x+y), velocityMul_ae x, velocityMul_ae y,
          Lp.coeFn_add x.val y.val, Lp.coeFn_add (velocityMul m x) (velocityMul m y)]
          with v hxy hx hy h1 h2
        simp only [hxy, h2, Submodule.coe_add, h1, Pi.add_apply, hx, hy, mul_add]
      map_smul' := by
        intro a x
        apply Lp.ext
        filter_upwards [velocityMul_ae (a • x), velocityMul_ae x, Lp.coeFn_smul a x.val,
          Lp.coeFn_smul a (velocityMul m x)] with v hax hx h1 h2
        simp only [RingHom.id_apply, hax, h2, Submodule.coe_smul_of_tower, h1, Pi.smul_apply,
          hx, smul_eq_mul]
        ring }

/-- Graph of multiplication by i ℓ·v. Its domain need not be all of L². -/
def Transport (ℓ : Velocity) (x y : H) : Prop :=
  ∀ᵐ v : Velocity, y v = Complex.I * ↑(inner ℝ ℓ v) * x v

variable {ℓ : Velocity} {x y : H}

theorem Transport.skew {a b : H} (hx : Transport ℓ x y) (ha : Transport ℓ a b) :
    inner ℝ a y = -inner ℝ b x := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hx, ha] with v hv hw
  rw [hv, hw, real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ,
    RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [show x v * (-Complex.I * ↑(inner ℝ ℓ v) * conj (a v)) =
      -(Complex.I * ↑(inner ℝ ℓ v) * x v * conj (a v)) by ring]
  simp

theorem Transport.self (hx : Transport ℓ x y) : inner ℝ x y = 0 := by
  have h := hx.skew hx
  rw [real_inner_comm x y] at h
  linarith

theorem transport_macro (ℓ : Velocity) (a : macroSpace m) :
    ∃ b : H, Transport ℓ a.val b ∧ ‖b‖ ≤ ‖velocityMap m‖ * ‖ℓ‖ * ‖a.val‖ := by
  let F := fun v => Complex.I * ↑(inner ℝ ℓ v) * a.val v
  have hm : AEStronglyMeasurable F volume := by
    have := (Lp.stronglyMeasurable a.val).measurable
    unfold F
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have he : ∀ᵐ v, ‖F v‖ ≤ ‖ℓ‖ * ‖velocityMul m a v‖ := by
    filter_upwards [velocityMul_ae a] with v hv
    simp only [F, hv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg v), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  have hF := (Lp.memLp (velocityMul m a)).of_le_mul hm he
  refine ⟨hF.toLp F, hF.coeFn_toLp, ?_⟩
  calc
    _ ≤ ‖ℓ‖ * ‖velocityMul m a‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hF.coeFn_toLp, he] with v hv h
      rw [hv]
      exact h
    _ ≤ ‖ℓ‖ * (‖velocityMap m‖ * ‖a‖) :=
      mul_le_mul_of_nonneg_left ((velocityMap m).le_opNorm a) (norm_nonneg _)
    _ = _ := by rw [← mul_assoc, mul_comm ‖ℓ‖]; rfl

theorem project_mem (m : Maxwell) (x : H) : project m x ∈ macroSpace m :=
  (macroSpace m).starProjection_apply_mem x

theorem Transport.coupling (hx : Transport ℓ x y) (m : Maxwell) :
    |inner ℝ (project m x) y| ≤ ‖velocityMap m‖ * ‖ℓ‖ * ‖project m x‖ * ‖x - project m x‖ := by
  obtain ⟨b,hb,hle⟩ := transport_macro ℓ (⟨project m x,project_mem m x⟩ : macroSpace m)
  have hz : inner ℝ b (project m x) = 0 := (real_inner_comm _ _).trans hb.self
  have he : inner ℝ (project m x) y = -inner ℝ b (x - project m x) := by
    rw [inner_sub_right, hz, sub_zero]
    exact hx.skew hb
  rw [he, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem real_pairing (x y : H) : inner ℝ x y = RCLike.re (inner ℂ x y) := by
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) x y)]
  apply integral_congr_ae
  filter_upwards with v
  exact real_inner_eq_re_inner ℂ _ _

/-- The real derivative of the projected squared norm pairs the projection
with the full derivative. -/
theorem project_deriv {u : ℝ → H} {t : ℝ} {d : H} (m : Maxwell) (hd : HasDerivAt u d t) :
    HasDerivAt (fun s => ‖project m (u s)‖ ^ 2) (2 * inner ℝ (project m (u t)) d) t := by
  have he : inner ℝ (project m (u t)) (project m d) = inner ℝ (project m (u t)) d := by
    rw [real_pairing, real_pairing]
    have hp : project m (project m (u t)) = project m (u t) :=
      Submodule.starProjection_eq_self_iff.mpr (project_mem _ _)
    have hs := (macroSpace m).inner_starProjection_left_eq_right (project m (u t)) d
    change inner ℂ (project m (project m (u t))) d =
      inner ℂ (project m (u t)) (project m d) at hs
    rw [hp] at hs
    rw [hs]
  rw [← he]
  exact (((project m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd).norm_sq

theorem energy_split (m : Maxwell) (x : H) :
    ‖x‖ ^ 2 = ‖project m x‖ ^ 2 + ‖x - project m x‖ ^ 2 := by
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection x (macroSpace m)
  rw [Submodule.starProjection_orthogonal_val] at he
  exact he

theorem micro_deriv {u : ℝ → H} {t : ℝ} {d : H} (m : Maxwell) (hd : HasDerivAt u d t) :
    HasDerivAt (fun s => ‖u s - project m (u s)‖ ^ 2)
      (2 * inner ℝ (u t) d - 2 * inner ℝ (project m (u t)) d) t := by
  have he : (fun s => ‖u s - project m (u s)‖ ^ 2) =
      (fun s => ‖u s‖ ^ 2 - ‖project m (u s)‖ ^ 2) := by
    funext s
    rw [energy_split m (u s), add_sub_cancel_left]
  rw [he]
  exact hd.norm_sq.sub (project_deriv m hd)

theorem frequency_norm (k : Wave) : ‖frequencyVector k‖ = FiniteModes.size k := by
  rw [EuclideanSpace.norm_eq, FiniteModes.size, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi),
    ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [frequencyVector, mul_pow]

def wave (k : Wave) (ρ : ℝ) : Velocity := ρ⁻¹ • frequencyVector k

theorem wave_norm (k : Wave) (hρ : 0 < ρ) : ‖wave k ρ‖ = FiniteModes.size k / ρ := by
  rw [wave, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹), frequency_norm,
    div_eq_mul_inv, mul_comm]

/-! ## Linearized hard-sphere collisions -/

def center (v w : Velocity) : Velocity := (1 / 2 : ℝ) • (v + w)

def offset (v w : Velocity) (σ : Direction) : Velocity := (‖v - w‖ / 2) • σ.val

theorem relative_energy (v w a : Velocity) (σ : Direction) :
    ‖center v w + offset v w σ - a‖ ^ 2 + ‖center v w - offset v w σ - a‖ ^ 2 =
      ‖v - a‖ ^ 2 + ‖w - a‖ ^ 2 := by
  have hσ : ‖σ.val‖ = 1 := by simp
  have h₁ : center v w - a = (1 / 2 : ℝ) • ((v - a) + (w - a)) := by unfold center; module
  have h₂ : v - w = (v - a) - (w - a) := by abel
  rw [show center v w + offset v w σ - a = (center v w - a) + offset v w σ by abel,
    show center v w - offset v w σ - a = (center v w - a) - offset v w σ by abel,
    norm_add_sq_real (center v w - a) (offset v w σ),
    norm_sub_sq_real (center v w - a) (offset v w σ), h₁]
  have he : ‖offset v w σ‖ = ‖(v - a) - (w - a)‖ / 2 := by
    rw [offset, norm_smul, hσ, mul_one, Real.norm_of_nonneg (by positivity), h₂]
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    mul_pow, div_pow ‖(v - a) - (w - a)‖, norm_add_sq_real (v - a) (w - a),
    norm_sub_sq_real (v - a) (w - a)]
  ring

theorem detailed_balance (m : Maxwell) (v w : Velocity) (σ : Direction) :
    m.value (center v w + offset v w σ) * m.value (center v w - offset v w σ) =
      m.value v * m.value w := by
  unfold Maxwell.value
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _),
    ← Real.exp_add, ← add_div, ← add_div, ← neg_add, ← neg_add, relative_energy]

def IsInvariant (φ : Velocity → ℂ) : Prop :=
  ∀ (v w : Velocity) (σ : Direction),
    φ (center v w + offset v w σ) + φ (center v w - offset v w σ) = φ v + φ w

theorem test_invariant (j : Fin 5) :
    IsInvariant (fun v => (invariantTest v j : ℂ)) := by
  intro v w σ
  have hv (i : Fin 3) :
      (center v w + offset v w σ) i + (center v w - offset v w σ) i = v i + w i := by
    simp [center]
    ring
  have he : ‖center v w + offset v w σ‖ ^ 2 + ‖center v w - offset v w σ‖ ^ 2 =
      ‖v‖ ^ 2 + ‖w‖ ^ 2 := by simpa using relative_energy v w 0 σ
  rw [← Complex.ofReal_add, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  exact Conservation.test_sum hv he j

theorem Relative.add {φ ψ : Velocity → ℂ} (hx : Relative m x φ) (hy : Relative m y ψ) :
    Relative m (x+y) (φ+ψ) := by
  refine ⟨hx.1.add hy.1, ?_⟩
  filter_upwards [hx.2, hy.2, Lp.coeFn_add x y] with v h₁ h₂ h
  simp only [h, Pi.add_apply, h₁, h₂, mul_add]

theorem macro_relative (x : H) (hx : x ∈ macroSpace m) :
    ∃ φ, Relative m x φ ∧ IsInvariant φ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    refine ⟨fun v => ↑(invariantTest v j), ⟨Complex.continuous_ofReal.measurable.comp
      (Fluid.measurable_test j), ?_⟩, test_invariant j⟩
    filter_upwards [row_ae m j] with v hv
    rw [hv, rowFun, Complex.ofReal_mul]
  | zero =>
    refine ⟨0, ⟨measurable_const, ?_⟩, fun _ _ _ => rfl⟩
    filter_upwards with v
    simp
  | add x y _ _ hx hy =>
    obtain ⟨φ,hx,hφ⟩ := hx
    obtain ⟨ψ,hy,hψ⟩ := hy
    refine ⟨_, hx.add hy, fun v w σ => ?_⟩
    simp only [Pi.add_apply]
    rw [add_add_add_comm, hφ v w σ, hψ v w σ, add_add_add_comm]
  | smul c x _ hx =>
    obtain ⟨φ,hx,hφ⟩ := hx
    refine ⟨c • φ, ⟨measurable_const.smul hx.1, ?_⟩, fun v w σ => ?_⟩
    · filter_upwards [hx.2, Lp.coeFn_smul c x] with v hv hv'
      simp only [hv', Pi.smul_apply, hv, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, ← smul_add, hφ v w σ]

/-- In relative density coordinates the linearization uses the change in
the sum at the two velocities, by detailed balance. -/
def kernel (m : Maxwell) (φ : Velocity → ℂ) (v : Velocity) (p : Velocity × Direction) : ℂ :=
  let w := p.1
  let d := offset v w p.2
  ↑(‖v - w‖ * m.value w) *
    (φ (center v w + d) + φ (center v w - d) - (φ v + φ w))

def LinearCollision (m : Maxwell) (x y : H) : Prop :=
  ∃ φ, Relative m x φ ∧ ∀ᵐ v,
    Integrable (kernel m φ v) (volume.prod uniformSphere) ∧
    y v = ↑(Real.sqrt (m.value v)) *
      ∫ p, kernel m φ v p ∂(volume.prod uniformSphere)

theorem LinearCollision.add_macro (h : LinearCollision m x y) {z : H} (hz : z ∈ macroSpace m) :
    LinearCollision m (x+z) y := by
  obtain ⟨φ,hx,hK⟩ := h
  obtain ⟨ψ,hz,hψ⟩ := macro_relative z hz
  refine ⟨φ+ψ, hx.add hz, ?_⟩
  have he : kernel m (φ + ψ) = kernel m φ := by
    funext v p
    simp only [kernel, Pi.add_apply]
    rw [add_add_add_comm _ (ψ _) _ (ψ _), hψ v p.1 p.2]
    ring
  rw [he]
  exact hK

/-- The real inner product takes the real part of the complex pairing. -/
def Dissipation (m : Maxwell) (c : ℝ) : Prop :=
  ∀ x y : H, LinearCollision m x y → c * ‖x - project m x‖ ^ 2 ≤ -inner ℝ x y

theorem LinearCollision.macro_orthogonal {c : ℝ} (h : LinearCollision m x y)
    (hc : 0 < c) (hd : Dissipation m c) {z : H} (hz : z ∈ macroSpace m) :
    inner ℝ z y = 0 := by
  have hn (r : ℝ) : inner ℝ x y + r * inner ℝ z y ≤ 0 := by
    have he := hd _ _ (h.add_macro ((macroSpace m).smul_of_tower_mem r hz))
    have hh := (mul_nonneg hc.le (sq_nonneg _)).trans he
    rw [inner_add_left, real_inner_smul_left] at hh
    linarith
  by_contra hne
  have he := hn ((1 - inner ℝ x y) / inner ℝ z y)
  rw [div_mul_cancel₀ _ hne] at he
  linarith

/-! ## Reversed time -/

/-- Reversal changes the sign of the collision term and of free transport.
Time is measured in units of the collision scale, so ℓ = k / ρ. -/
def ReverseOrbit (m : Maxwell) (ℓ : Velocity) (U : ℝ → H) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ L T : H, LinearCollision m (U t) L ∧ Transport ℓ (U t) T ∧
    HasDerivAt U (T - L) t

def SlowGrowth (cutoff : ℝ) (U : ℝ → H) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖U t‖ ≤ M * Real.exp (cutoff * t)

def coupling (m : Maxwell) (ℓ : Velocity) : ℝ := ‖velocityMap m‖ * ‖ℓ‖

theorem coupling_nonneg (m : Maxwell) (ℓ : Velocity) : 0 ≤ coupling m ℓ :=
  mul_nonneg (norm_nonneg (velocityMap m)) (norm_nonneg ℓ)

variable {c cutoff : ℝ} {U : ℝ → H}

theorem ReverseOrbit.derivative (h : ReverseOrbit m ℓ U) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt U (deriv U t) t := by
  obtain ⟨L,T,_,_,hd⟩ := h t ht
  exact hd.differentiableAt.hasDerivAt

theorem ReverseOrbit.energy (h : ReverseOrbit m ℓ U) (hc : 0 < c) (hd : Dissipation m c)
    (t : ℝ) (ht : 0 ≤ t) :
    c * ‖U t - project m (U t)‖ ^ 2 ≤ inner ℝ (U t) (deriv U t) ∧
    |inner ℝ (project m (U t)) (deriv U t)| ≤
      coupling m ℓ * ‖project m (U t)‖ * ‖U t - project m (U t)‖ := by
  obtain ⟨L,T,hL,hT,hu⟩ := h t ht
  rw [hu.deriv, inner_sub_right, hT.self, zero_sub, inner_sub_right,
    hL.macro_orthogonal hc hd (project_mem m (U t)), sub_zero]
  exact ⟨hd _ _ hL, hT.coupling m⟩

def macroSq (m : Maxwell) (U : ℝ → H) (t : ℝ) := ‖project m (U t)‖ ^ 2
def microSq (m : Maxwell) (U : ℝ → H) (t : ℝ) := ‖U t - project m (U t)‖ ^ 2

theorem ReverseOrbit.inequalities (h : ReverseOrbit m ℓ U) (hc : 0 < c)
    (hd : Dissipation m c) (t : ℝ) (ht : 0 ≤ t) :
    2 * c * microSq m U t -
      2 * coupling m ℓ * Real.sqrt (macroSq m U t * microSq m U t) ≤ deriv (microSq m U) t ∧
    |deriv (macroSq m U) t| ≤ 2 * coupling m ℓ * Real.sqrt (macroSq m U t * microSq m U t) := by
  obtain ⟨he,ha⟩ := h.energy hc hd t ht
  have hu := h.derivative t ht
  unfold macroSq microSq
  rw [(micro_deriv m hu).deriv, (project_deriv m hu).deriv, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · linarith [(le_abs_self _).trans ha]
  · linarith

theorem SlowGrowth.bound (hg : SlowGrowth cutoff U) (hle : cutoff ≤ c / 4) (m : Maxwell) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      microSq m U t - macroSq m U t ≤ C * Real.exp (c / 2 * t) := by
  obtain ⟨M,hM⟩ := hg
  refine ⟨M^2,fun t ht => ?_⟩
  calc
    _ ≤ ‖U t‖ ^ 2 := by
      unfold microSq macroSq
      rw [energy_split m (U t)]
      linarith [sq_nonneg ‖project m (U t)‖]
    _ ≤ (M * Real.exp (cutoff * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2
    _ ≤ _ := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hle ht])

theorem backward_estimate (hq : 6 < q) (hc : 0 < c) (hd : Dissipation m c)
    (ha : active q g k) (hr : Represents m q g k (U 0)) (h : ReverseOrbit m ℓ U)
    (hs : 4 * coupling m ℓ ≤ c) (hg : SlowGrowth cutoff U) (hle : cutoff ≤ c / 4) :
    backwardEstimate c (∀ j, momentAt q g k j = 0) := by
  obtain ⟨C,hC⟩ := hg.bound hle m
  refine ⟨macroSq m U, microSq m U, deriv (macroSq m U), deriv (microSq m U),
    coupling m ℓ, C, coupling_nonneg _ _, hs, fun _ _ => sq_nonneg _, fun _ _ => sq_nonneg _,
    fun t ht => (project_deriv m (h.derivative t ht)).differentiableAt.hasDerivAt,
    fun t ht => (micro_deriv m (h.derivative t ht)).differentiableAt.hasDerivAt, ?_, ?_,
    fun t ht => (h.inequalities hc hd t ht).1, fun t ht => (h.inequalities hc hd t ht).2, hC⟩
  · intro hz
    rw [macroSq, (hr.moments_iff hq).mp hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · unfold microSq macroSq
    rw [add_comm, ← energy_split]
    exact pow_pos (norm_pos_iff.mpr (hr.ne_zero ha)) 2

/-! ## From a finite-dimensional slow generator to backward orbits -/

section SpectralGrowth

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A bound on an actual trajectory, in the norm of the finite-dimensional space. -/
def Controlled (s : ℝ) (f : ℝ → V) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ M * Real.exp (s * t)

theorem Controlled.primitive {s : ℝ} {f : ℝ → V} (hf : Controlled (s/2) f)
    (hs : 0 < s) (x : V) :
    Controlled s (fun t => x - ∫ r in (0 : ℝ)..t, f r) := by
  obtain ⟨M,hM,hf⟩ := hf
  refine ⟨‖x‖ + M / (s/2), by positivity, fun t ht => ?_⟩
  have hi : ‖∫ r in (0 : ℝ)..t, f r‖ ≤ M * Real.exp (s/2*t) * t := by
    have hb (r : ℝ) (hr : r ∈ uIoc 0 t) : ‖f r‖ ≤ M * Real.exp (s/2*t) := by
      rw [uIoc_of_le ht] at hr
      exact (hf r hr.1.le).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 (by positivity))) hM)
    simpa [abs_of_nonneg ht] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (by positivity))) (hi.trans ?_)
  have he := Real.add_one_le_exp (s/2*t)
  have ht' : t ≤ Real.exp (s/2*t) / (s/2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ M * Real.exp (s/2*t))).trans_eq ?_
  rw [show s*t = s/2*t + s/2*t by ring, Real.exp_add]
  ring

variable [FiniteDimensional ℂ V]

/-- Integrate up a generalized eigenvector chain. At every step one can
absorb the primitive into an arbitrarily small exponential allowance. -/
theorem chain_solution (B : Module.End ℂ V) (n : ℕ) (x : V) (hx : (B ^ n) x = 0)
    (s : ℝ) (hs : 0 < s) :
    ∃ f : ℝ → V, f 0 = x ∧ (∀ t, HasDerivAt f (-B (f t)) t) ∧ Controlled s f := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  induction n generalizing x s with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hx
    subst x
    refine ⟨fun _ => 0, rfl, fun t => ?_, 0, le_rfl, fun t _ => by simp⟩
    simpa using hasDerivAt_const t (0 : V)
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hx
    obtain ⟨g,h0,hd,hg⟩ := ih (B x) hx (s/2) (by positivity)
    let f := fun t => x - ∫ r in (0 : ℝ)..t, g r
    have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    let L := (LinearMap.toContinuousLinearMap B).restrictScalars ℝ
    have he (t : ℝ) : B (f t) = g t := by
      have hdiff : (∫ r in (0 : ℝ)..t, -L (g r)) = g t - g 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
          ((L.continuous.comp hc).neg.intervalIntegrable 0 t)
      rw [intervalIntegral.integral_neg, L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
        h0] at hdiff
      unfold f
      rw [map_sub]
      change B x - L (∫ r in (0 : ℝ)..t, g r) = g t
      rw [sub_eq_add_neg, hdiff]
      abel
    refine ⟨f, by simp [f], fun t => ?_, hg.primitive hs x⟩
    rw [he]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub x

/-- A solution for the reversed generator, with a strict spectral cutoff. -/
def HasSlowOrbit (A : Module.End ℂ V) (s : ℝ) (x : V) : Prop :=
  ∃ f : ℝ → V, f 0 = x ∧ (∀ t, HasDerivAt f (-A (f t)) t) ∧ Controlled s f

theorem gen_solution (A : Module.End ℂ V) (z : ℂ) (s : ℝ) (hz : -z.re < s)
    (x : V) (hx : x ∈ A.maxGenEigenspace z) : HasSlowOrbit A s x := by
  obtain ⟨n,hn⟩ := (A.mem_maxGenEigenspace z x).mp hx
  obtain ⟨g,h0,hd,M,hM,hg⟩ := chain_solution (A - z • 1) n x hn (s + z.re) (by linarith)
  let a := fun t : ℝ => Complex.exp (↑t * (-z))
  refine ⟨a • g, by simp [a,h0], fun t => ?_, M, hM, fun t ht => ?_⟩
  · have ha : HasDerivAt a (a t * (-z)) t := by
      simpa [a] using ((hasDerivAt_id' t).ofReal_comp.mul_const (-z)).cexp
    have he := ha.smul (hd t)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at he
    change HasDerivAt (a • g) (-A (a t • g t)) t
    rw [map_smul]
    convert he using 1
    module
  · change ‖a t • g t‖ ≤ M * Real.exp (s * t)
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (hg t ht) (norm_nonneg (a t))).trans_eq ?_
    simp only [a, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, zero_mul, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf

theorem slow_solution (A : Module.End ℂ V) (s : ℝ)
    (hs : ∀ z : ℂ, A.HasEigenvalue z → -z.re < s) (x : V) : HasSlowOrbit A s x := by
  have h0 : HasSlowOrbit A s 0 := by
    refine ⟨fun _ => 0, rfl, fun t => ?_, 0, le_rfl, fun t _ => by simp⟩
    simpa using hasDerivAt_const t (0 : V)
  have hx : x ∈ ⨆ z : ℂ, A.maxGenEigenspace z := by
    rw [A.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (motive := HasSlowOrbit A s) _ hx ?_ h0 ?_
  · intro z y hy
    by_cases h : y = 0
    · rwa [h]
    obtain ⟨n,hn⟩ := (A.mem_maxGenEigenspace z y).mp hy
    have he : A.HasEigenvalue z := by
      apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := n)
      intro hb
      have hmem : y ∈ A.genEigenspace z n := Module.End.mem_genEigenspace_nat.mpr hn
      rw [hb] at hmem
      exact h hmem
    exact gen_solution A z s (hs z he) y hy
  · rintro x y ⟨f,hx,hf,C,hC,hfc⟩ ⟨g,hy,hg,D,hD,hgd⟩
    refine ⟨f+g, by simp [hx,hy], fun t => ?_, C+D, add_nonneg hC hD, fun t ht => ?_⟩
    · simpa only [Pi.add_apply, map_add, neg_add] using (hf t).add (hg t)
    · rw [Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hfc t ht) (hgd t ht))

end SpectralGrowth

/-- A slow Fourier space in conjugated variables. Its generator is the
restriction of the kinetic operator and its eigenvalues obey the cutoff.
The initial vector is the actual Fourier coefficient after conjugation. -/
structure Mode (m : Maxwell) (q ρ γ : ℝ) (g : Gas) (k : Wave) where
  space : Submodule ℂ H
  finite : FiniteDimensional ℂ space
  A : Module.End ℂ space
  graph : ∀ x : space, ∃ L T : H, LinearCollision m x.val L ∧ Transport (wave k ρ) x.val T ∧
    (A x).val = L - T
  slow : ∀ z : ℂ, A.HasEigenvalue z → -z.re < γ / ρ
  initial : space
  represents : Represents m q g k initial.val

theorem Mode.orbit (D : Mode m q ρ γ g k) :
    ∃ U : ℝ → H, Represents m q g k (U 0) ∧ ReverseOrbit m (wave k ρ) U ∧
      SlowGrowth (γ / ρ) U := by
  let : FiniteDimensional ℂ D.space := D.finite
  obtain ⟨f,hf,hd,C,_,hC⟩ := slow_solution D.A _ D.slow D.initial
  refine ⟨fun t => (f t).val, ?_, ?_, C, hC⟩
  · change Represents m q g k (f 0).val
    rw [hf]
    exact D.represents
  · intro t _
    obtain ⟨L,T,hL,hT,he⟩ := D.graph (f t)
    refine ⟨L,T,hL,hT,?_⟩
    have h := (D.space.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    change HasDerivAt (fun r => (f r).val) (-D.A (f t)).val t at h
    rw [Submodule.coe_neg, he, neg_sub] at h
    exact h

theorem Mode.eigenvector (D : Mode m q ρ γ g k) (ha : active q g k) :
    ∃ (z : ℂ) (u L T : H), ‖u‖ = 1 ∧ LinearCollision m u L ∧ Transport (wave k ρ) u T ∧
      L - T = z • u ∧ -z.re < γ / ρ := by
  let : FiniteDimensional ℂ D.space := D.finite
  have hn : D.initial ≠ 0 := fun h => D.represents.ne_zero ha (congrArg Subtype.val h)
  let : Nontrivial D.space := ⟨D.initial, 0, hn⟩
  obtain ⟨z,hz⟩ := D.A.exists_eigenvalue
  obtain ⟨a,ha'⟩ := hz.exists_hasEigenvector
  let b := (‖a‖⁻¹ : ℂ) • a
  have he : D.A b = z • b := by unfold b; rw [map_smul, ha'.apply_eq_smul, smul_comm]
  obtain ⟨L,T,hL,hT,hb⟩ := D.graph b
  have hb1 : ‖b‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (x := a) ha'.2
  refine ⟨z,b.val,L,T,hb1,hL,hT,?_,D.slow _ hz⟩
  rw [← hb, he]
  rfl

/-- Small-wave threshold obtained from the norm of the velocity multiplier
on the Gaussian polynomial subspace. -/
def radius (m : Maxwell) (c : ℝ) := c / (4 * (1 + ‖velocityMap m‖))

theorem radius_pos (m : Maxwell) (hc : 0 < c) : 0 < radius m c := by
  have hn := norm_nonneg (velocityMap m)
  exact div_pos hc (by positivity)

theorem small_coupling (hρ : 0 < ρ) (hk : FiniteModes.size k / ρ < radius m c) :
    4 * coupling m (wave k ρ) ≤ c := by
  have hn := norm_nonneg (velocityMap m)
  unfold radius at hk
  have he := (lt_div_iff₀ (by positivity : 0 < 4 * (1 + ‖velocityMap m‖))).mp hk
  rw [← wave_norm k hρ] at he
  unfold coupling
  linarith [norm_nonneg (wave k ρ)]

theorem Mode.reversed {p : Constants} (D : Mode m q ρ γ g k)
    (hq : 6 < q) (hρ : 0 < ρ) (hd : Dissipation m p.gap)
    (hr : p.d ≤ radius m p.gap) (ha : active q g k) (hk : FiniteModes.size k / ρ < p.d)
    (hγ : γ / ρ ≤ p.gap / 4) :
    backwardEstimate p.gap (∀ j, momentAt q g k j = 0) := by
  obtain ⟨U,hU,hu,hg⟩ := D.orbit
  exact backward_estimate hq p.gap_pos hd ha hU hu (small_coupling hρ (hk.trans_le hr)) hg hγ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E →L[ℝ] Gas}

theorem unique (hi : Function.Injective i) (x : E) (hz : ∀ k, ¬ active q (i x) k) : x = 0 :=
  hi ((fourier_unique hz).trans (map_zero i).symm)

theorem slowEstimates {p : Constants} (hq : 6 < q) (hρ : 0 < ρ)
    (hi : Function.Injective i) (hd : Dissipation m p.gap) (hr : p.d ≤ radius m p.gap)
    (modes : ∀ x k, active q (i x) k → FiniteModes.size k / ρ < p.d →
      γ / ρ ≤ p.gap / 4 → Nonempty (Mode m q ρ γ (i x) k))
    (spectrum : ∀ x k, active q (i x) k →
      spectralEstimate p (FiniteModes.size k / ρ) (γ / ρ)) :
    SlowEstimates p q ρ γ i := by
  refine ⟨unique hi, spectrum, ?_⟩
  intro x k ha hk hγ
  obtain ⟨D⟩ := modes x k ha hk hγ
  exact D.reversed hq hρ hd hr ha hk hγ

/-- The remaining weighted lower bound is needed only on individual
normalized kinetic eigenvectors. The witness e is the weighted microscopic norm. -/
def EigenBounds (p : Constants) (m : Maxwell) : Prop :=
  ∀ (ℓ : Velocity) (z : ℂ) (u L T : H), ‖u‖ = 1 →
    LinearCollision m u L → Transport ℓ u T → L - T = z • u →
    ∃ e : ℝ, 0 ≤ e ∧ ‖u - project m u‖ ≤ p.C * e ∧
      (‖z‖ + ‖ℓ‖) * ‖project m u‖ ≤ p.C * (1 + (‖z‖ + ‖ℓ‖)) * e ∧
      p.c * e^2 ≤ -inner ℝ u L

theorem eigen_rate {z : ℂ} {u L T : H} (hu : ‖u‖ = 1) (ht : Transport ℓ u T)
    (he : L - T = z • u) : inner ℝ u L = z.re := by
  have h : inner ℝ u L = inner ℝ u (z • u) := by
    rw [← he, inner_sub_right, ht.self, sub_zero]
  rw [h, real_pairing, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp

theorem Mode.spectrum {p : Constants} (D : Mode m q ρ γ g k) (hρ : 0 < ρ)
    (ha : active q g k) (hb : EigenBounds p m) :
    spectralEstimate p (FiniteModes.size k / ρ) (γ / ρ) := by
  obtain ⟨z,u,L,T,hu,hL,hT,he,hz⟩ := D.eigenvector ha
  obtain ⟨e,he₀,hm,hr,hc⟩ := hb _ z u L T hu hL hT he
  rw [eigen_rate hu hT he] at hc
  rw [← wave_norm k hρ]
  refine ⟨‖project m u‖,e,‖z‖ + ‖wave k ρ‖,-z.re,norm_nonneg _,he₀,
    le_add_of_nonneg_left (norm_nonneg _),?_,hr,hc,hz⟩
  have h := norm_add_le (project m u) (u - project m u)
  rw [add_sub_cancel, hu] at h
  exact h.trans (add_le_add le_rfl hm)

/-- An alternative to supplying a spectral estimate for every active
coefficient. Each nonzero slow space supplies its own normalized eigenvector. -/
theorem slowEstimates_of_modes {p : Constants} (hq : 6 < q) (hρ : 0 < ρ)
    (hi : Function.Injective i) (hd : Dissipation m p.gap) (hr : p.d ≤ radius m p.gap)
    (modes : ∀ x k, active q (i x) k → Nonempty (Mode m q ρ γ (i x) k))
    (hb : EigenBounds p m) : SlowEstimates p q ρ γ i := by
  refine slowEstimates hq hρ hi hd hr (fun x k ha _ _ => modes x k ha) ?_
  intro x k ha
  obtain ⟨D⟩ := modes x k ha
  exact D.spectrum hρ ha hb

/-! ## Comparison with the bilinear operator in Kinetic -/

theorem sphere_probability : IsProbabilityMeasure uniformSphere := by
  let μ := (volume : Measure Velocity).toSphere
  have hμ : μ univ ≠ 0 := by
    rw [Ne, measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero volume
  constructor
  change (μ univ)⁻¹ • μ univ = (1 : ℝ≥0∞)
  exact ENNReal.inv_mul_cancel hμ (measure_ne_top μ univ)

private theorem rate_maxwell (m : Maxwell) (v : Velocity) :
    Integrable (fun w : Velocity => ‖v - w‖ * m.value w) := by
  have hi := ((integrable_maxwell m 0).const_mul ‖v‖).add (integrable_maxwell m 1)
  have := measurable_maxwell m
  refine hi.mono' (by fun_prop) ?_
  filter_upwards with w
  simp only [Pi.add_apply, pow_zero, one_mul, pow_one, ← add_mul]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (m.value_pos w).le)]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (m.value_pos _).le

private theorem rate_weight_L2 (m : Maxwell) (v : Velocity) :
    MemLp (fun w : Velocity => (↑(‖v - w‖ * Real.sqrt (m.value w)) : ℂ)) 2 := by
  have := measurable_maxwell m
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have hi := (((integrable_maxwell m 0).const_mul (‖v‖ ^ 2)).add
    (integrable_maxwell m 2)).const_mul 2
  refine hi.mono' (by fun_prop) ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (m.value_pos w).le]
  have hs : ‖v-w‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2, sq_nonneg (‖v‖-‖w‖)]
  refine (mul_le_mul_of_nonneg_right hs (m.value_pos w).le).trans_eq ?_
  simp only [Pi.add_apply]
  ring

theorem Relative.rate_integrable {φ : Velocity → ℂ} (hx : Relative m x φ)
    (R : ℂ →L[ℝ] ℝ) (v : Velocity) :
    Integrable (fun w => ‖v - w‖ * perturbation m φ R w) := by
  apply (R.integrable_comp ((rate_weight_L2 m v).integrable_mul (Lp.memLp x))).congr
  filter_upwards [hx.2] with w hw
  simp only [Pi.mul_apply, hw, ← Complex.real_smul, map_smul, smul_eq_mul, perturbation]
  linear_combination ‖v-w‖ * R (φ w) * (Real.sq_sqrt (m.value_pos w).le)

private def gainTerm (m : Maxwell) (f : Velocity → ℝ) (v : Velocity)
    (p : Velocity × Direction) :=
  let a := center v p.1 + offset v p.1 p.2
  let b := center v p.1 - offset v p.1 p.2
  ‖v - p.1‖ * (m.value a * f b + f a * m.value b)

private theorem gainTerm_eq (m : Maxwell) (φ : Velocity → ℂ) (R : ℂ →L[ℝ] ℝ) (v : Velocity)
    (p : Velocity × Direction) :
    gainTerm m (perturbation m φ R) v p =
      m.value v * R (kernel m φ v p) +
        (m.value v * (‖v-p.1‖ * perturbation m φ R p.1) +
          perturbation m φ R v * (‖v-p.1‖ * m.value p.1)) := by
  simp only [gainTerm, perturbation, kernel, ← Complex.real_smul, map_smul, map_add, map_sub,
    smul_eq_mul]
  linear_combination ‖v-p.1‖ * (R (φ (center v p.1 + offset v p.1 p.2)) +
    R (φ (center v p.1 - offset v p.1 p.2))) * detailed_balance m v p.1 p.2

theorem Relative.linearized {φ : Velocity → ℂ} (hx : Relative m x φ)
    (R : ℂ →L[ℝ] ℝ) (v : Velocity) (hi : Integrable (kernel m φ v) (volume.prod uniformSphere)) :
    2 * collision m.value (perturbation m φ R) v =
      m.value v * R (∫ p, kernel m φ v p ∂(volume.prod uniformSphere)) := by
  let : IsProbabilityMeasure uniformSphere := sphere_probability
  let f := perturbation m φ R
  let F := gainTerm m f v
  let loss := fun w => m.value v * (‖v-w‖ * f w) + f v * (‖v-w‖ * m.value w)
  have h₁ := (hx.rate_integrable R v).const_mul (m.value v)
  have h₂ := (rate_maxwell m v).const_mul (f v)
  have hl : Integrable loss := h₁.add h₂
  have hL : (∫ p, loss p.1 ∂(volume.prod uniformSphere)) =
      m.value v * collisionRate f v + f v * collisionRate m.value v := by
    rw [integral_fun_fst, probReal_univ, one_smul]
    unfold loss
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    rfl
  have hK := (R.integrable_comp hi).const_mul (m.value v)
  have he : F = fun p => m.value v * R (kernel m φ v p) + loss p.1 :=
    funext (gainTerm_eq m φ R v)
  have hF : Integrable F (volume.prod uniformSphere) := by
    rw [he]
    exact hK.add (hl.comp_fst uniformSphere)
  have hG : gain m.value f v = 1/2 * ∫ p, F p ∂(volume.prod uniformSphere) := by
    rw [integral_prod _ hF]
    rfl
  change 2 * collision m.value f v = _
  rw [collision, hG, he, integral_add hK (hl.comp_fst uniformSphere), hL,
    integral_const_mul, R.integral_comp_comm hi]
  ring

/-- For every real linear component (in particular real and imaginary),
the graph agrees with the literal twice-bilinear collision in Kinetic. -/
theorem LinearCollision.kinetic (h : LinearCollision m x y) :
    ∃ φ, Relative m x φ ∧ ∀ᵐ v, ∀ R : ℂ →L[ℝ] ℝ,
      Real.sqrt (m.value v) * R (y v) = 2 * collision m.value (perturbation m φ R) v := by
  obtain ⟨φ,hx,hφ⟩ := h
  refine ⟨φ,hx,?_⟩
  filter_upwards [hφ] with v hv
  intro R
  rw [hx.linearized R v hv.1, hv.2, ← Complex.real_smul, map_smul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (m.value_pos v).le]

/-! ## Absolute integrability of the linearization

Use the relative velocity d = w − v. For each fixed d and σ, either
outgoing velocity is a translate of v. The square of the conjugated
density therefore has the same integral at that velocity. -/

private def peak (m : Maxwell) := m.mass / (2 * Real.pi * m.temperature) ^ (3 / 2 : ℝ)
private def decay (m : Maxwell) := 1 / (8 * m.temperature)

private theorem peak_pos (m : Maxwell) : 0 < peak m := by
  have := m.mass_pos
  have := m.temp_pos
  unfold peak
  positivity

private theorem decay_pos (m : Maxwell) : 0 < decay m := by
  have := m.temp_pos
  unfold decay
  positivity

private theorem maxwell_le_peak (m : Maxwell) (v : Velocity) : m.value v ≤ peak m := by
  have := m.temp_pos
  apply mul_le_of_le_one_right (peak_pos m).le
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private theorem pair_decay (m : Maxwell) (v w : Velocity) :
    Real.sqrt (m.value v * m.value w) ≤
      peak m * Real.exp (-decay m * ‖v - w‖ ^ 2) := by
  have ht := m.temp_pos
  have hp := peak_pos m
  have ha : ‖v - w‖ ≤ ‖v - m.mean‖ + ‖w - m.mean‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (v - m.mean) (w - m.mean)
  have hs : ‖v - w‖ ^ 2 ≤ 2 * (‖v - m.mean‖ ^ 2 + ‖w - m.mean‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2,
      sq_nonneg (‖v - m.mean‖ - ‖w - m.mean‖)]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  change (peak m * Real.exp _) * (peak m * Real.exp _) ≤ _
  rw [mul_mul_mul_comm, mul_pow, sq (peak m), sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  unfold decay
  field_simp
  linarith

private theorem term_bound (m : Maxwell) (v d a b : Velocity)
    (he : m.value a * m.value b = m.value v * m.value (v+d)) (z : ℂ) :
    ‖(↑(‖d‖ * m.value (v+d)) : ℂ) * z‖ ≤
      peak m * Real.sqrt (peak m) / m.value v *
        ((‖d‖ * Real.exp (-decay m * ‖d‖ ^ 2)) +
          (‖d‖ * Real.exp (-decay m * ‖d‖ ^ 2)) * ‖(↑(Real.sqrt (m.value a)) : ℂ) * z‖ ^ 2) := by
  have hp := peak_pos m
  have hv := m.value_pos v
  have hw := m.value_pos (v+d)
  have ha := m.value_pos a
  have hdec := pair_decay m v (v+d)
  rw [show v - (v+d) = -d by abel, norm_neg] at hdec
  have hx : m.value v * m.value (v+d) = Real.sqrt (m.value v * m.value (v+d)) *
      Real.sqrt (m.value b) * Real.sqrt (m.value a) := by
    rw [mul_assoc, mul_comm (Real.sqrt (m.value b)), ← Real.sqrt_mul ha.le, he,
      Real.mul_self_sqrt (by positivity)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let r := Real.sqrt (m.value a) * ‖z‖
  have hr : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r-1/2)]
  calc
    _ = ‖d‖ * (m.value v * m.value (v+d)) * ‖z‖ := by ring
    _ = ‖d‖ * (Real.sqrt (m.value v * m.value (v+d)) * Real.sqrt (m.value b)) * r := by
      conv_lhs => rw [hx]
      unfold r
      ring
    _ ≤ ‖d‖ * ((peak m * Real.exp (-decay m * ‖d‖ ^ 2)) * Real.sqrt (peak m)) *
        (1 + r ^ 2) := by
      have hr₀ : 0 ≤ r := by unfold r; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hdec (Real.sqrt_le_sqrt (maxwell_le_peak m b))
          (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _)) hr hr₀ (by positivity)
    _ = _ := by unfold r; ring

private theorem shift_integrable (m : Maxwell) (F : Velocity → ℝ) (hF : Integrable F)
    (b : Velocity × Direction → Velocity) (hb : Continuous b) :
    ∀ᵐ v : Velocity, Integrable (fun p : Velocity × Direction =>
      ‖p.1‖ * Real.exp (-decay m * ‖p.1‖ ^ 2) * F (v + b p)) (volume.prod uniformSphere) := by
  let : IsProbabilityMeasure uniformSphere := sphere_probability
  let μ := (volume : Measure Velocity).prod uniformSphere
  have hW : Integrable (fun p : Velocity × Direction =>
      ‖p.1‖ * Real.exp (-decay m * ‖p.1‖ ^ 2)) μ := by
    simpa only [pow_one] using (integrable_gaussian 1 (decay_pos m)).comp_fst uniformSphere
  have hmp : MeasurePreserving (fun z : (Velocity × Direction) × Velocity =>
      (z.1,z.2 + b z.1)) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun p v => v + b p)
      (measurable_snd.add (hb.measurable.comp measurable_fst))
      (Eventually.of_forall fun p => (measurePreserving_add_right volume (b p)).map_eq)
  have hI := hW.mul_prod hF
  exact ((hmp.integrable_comp hI.aestronglyMeasurable).mpr hI).prod_left_ae

private theorem term_integrable {φ : Velocity → ℂ} (hx : Relative m x φ)
    (b : Velocity × Direction → Velocity) (hb : Continuous b)
    (he : ∀ (v : Velocity) (p : Velocity × Direction), ∃ w : Velocity,
      m.value (v + b p) * m.value w = m.value v * m.value (v+p.1)) :
    ∀ᵐ v : Velocity, Integrable (fun p : Velocity × Direction =>
      (↑(‖p.1‖ * m.value (v+p.1)) : ℂ) * φ (v + b p)) (volume.prod uniformSphere) := by
  let : IsProbabilityMeasure uniformSphere := sphere_probability
  let F := fun a : Velocity => ‖(↑(Real.sqrt (m.value a)) : ℂ) * φ a‖ ^ 2
  have hF : Integrable F := by
    apply ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)).congr
    filter_upwards [hx.2] with a ha
    rw [ha]
  have hW : Integrable (fun p : Velocity × Direction =>
      ‖p.1‖ * Real.exp (-decay m * ‖p.1‖ ^ 2)) (volume.prod uniformSphere) := by
    simpa only [pow_one] using (integrable_gaussian 1 (decay_pos m)).comp_fst uniformSphere
  filter_upwards [shift_integrable m F hF b hb] with v hv
  apply ((hW.add hv).const_mul (peak m * Real.sqrt (peak m) / m.value v)).mono'
  · have := hx.1
    have := measurable_maxwell m
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with p
    obtain ⟨w,hw⟩ := he v p
    exact term_bound m v p.1 _ w hw (φ (v + b p))

/-- No absolute-integrability hypothesis for the collision integral
needs to be imposed on an L² coefficient. -/
theorem Relative.kernel_integrable {φ : Velocity → ℂ} (hx : Relative m x φ) :
    ∀ᵐ v, Integrable (kernel m φ v) (volume.prod uniformSphere) := by
  let : IsProbabilityMeasure uniformSphere := sphere_probability
  let a := fun p : Velocity × Direction => (1/2 : ℝ) • p.1 + offset 0 p.1 p.2
  let b := fun p : Velocity × Direction => (1/2 : ℝ) • p.1 - offset 0 p.1 p.2
  have hc (v d : Velocity) : v + (1/2 : ℝ) • d = center v (v+d) := by unfold center; module
  have hd (v d : Velocity) (σ : Direction) : offset 0 d σ = offset v (v+d) σ := by
    unfold offset
    rw [zero_sub, show v - (v+d) = -d by abel]
  have ha (v : Velocity) (p : Velocity × Direction) :
      v + a p = center v (v+p.1) + offset v (v+p.1) p.2 := by
    unfold a
    rw [← add_assoc, hc, hd v]
  have hb (v : Velocity) (p : Velocity × Direction) :
      v + b p = center v (v+p.1) - offset v (v+p.1) p.2 := by
    unfold b
    rw [← add_sub_assoc, hc, hd v]
  have he (v : Velocity) (p : Velocity × Direction) :
      m.value (v + a p) * m.value (v + b p) = m.value v * m.value (v+p.1) := by
    rw [ha, hb, detailed_balance]
  have h₁ := term_integrable hx a (by unfold a offset; fun_prop)
    (fun v p => ⟨v + b p,he v p⟩)
  have h₂ := term_integrable hx b (by unfold b offset; fun_prop)
    (fun v p => ⟨v + a p,(mul_comm _ _).trans (he v p)⟩)
  have h₃ := term_integrable hx (fun _ => 0) continuous_const
    (fun v p => ⟨v + p.1,by rw [add_zero]⟩)
  have h₄ := term_integrable hx Prod.fst continuous_fst (fun v p => ⟨v,mul_comm _ _⟩)
  filter_upwards [h₁,h₂,h₃,h₄] with v h₁ h₂ h₃ h₄
  have hm : Measurable (kernel m φ v) := by
    have := hx.1
    have := measurable_maxwell m
    unfold kernel center offset
    fun_prop
  have hmp := (measurePreserving_add_left (volume : Measure Velocity) v).prod
    (MeasurePreserving.id uniformSphere)
  apply (hmp.integrable_comp hm.aestronglyMeasurable).mp
  apply ((h₁.add h₂).sub (h₃.add h₄)).congr
  filter_upwards with p
  have hmap : Prod.map (fun w : Velocity => v + w) id p = (v+p.1,p.2) := rfl
  simp only [Function.comp_apply, hmap, Pi.add_apply, Pi.sub_apply, kernel,
    add_zero, ha, hb, show v - (v+p.1) = -p.1 by abel, norm_neg]
  ring

theorem linearCollision_iff_kinetic : LinearCollision m x y ↔ KineticEquation m x y := by
  constructor
  · intro h
    obtain ⟨φ,hx,hφ⟩ := h.kinetic
    refine ⟨φ,hx,?_⟩
    filter_upwards [hφ] with v hv
    exact ⟨hv Complex.reCLM, hv Complex.imCLM⟩
  rintro ⟨φ,hx,hφ⟩
  refine ⟨φ,hx,?_⟩
  filter_upwards [hx.kernel_integrable, hφ] with v hi hv
  refine ⟨hi,?_⟩
  have he (R : ℂ →L[ℝ] ℝ)
      (hR : Real.sqrt (m.value v) * R (y v) = 2 * collision m.value (perturbation m φ R) v) :
      R (y v) = R (↑(Real.sqrt (m.value v)) *
        ∫ p, kernel m φ v p ∂(volume.prod uniformSphere)) := by
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (m.value_pos v)).ne'
    rw [hR, hx.linearized R v hi, ← Complex.real_smul, map_smul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt (m.value_pos v).le]
  exact Complex.ext (he Complex.reCLM hv.1) (he Complex.imCLM hv.2)

theorem dissipation_iff_kinetic : Dissipation m c ↔
    ∀ x y : H, KineticEquation m x y → c * ‖x - project m x‖ ^ 2 ≤ -inner ℝ x y := by
  simp only [Dissipation, linearCollision_iff_kinetic]

/-! ## From the frequency-weighted Grad estimate -/

theorem minRate_pos (m : Maxwell) : 0 < minRate m := by
  obtain ⟨w,hw⟩ := exists_ne m.mean
  have hM : Continuous m.value := by unfold Maxwell.value; fun_prop
  exact integral_pos_of_integrable_nonneg_ne_zero (x := w)
    ((continuous_const.sub continuous_id).norm.mul hM) (rate_maxwell m m.mean)
    (fun v => mul_nonneg (norm_nonneg _) (m.value_pos v).le)
    (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)) (m.value_pos w)).ne'

/-- Reflection through the mean and the triangle inequality locate the
minimum of the Maxwellian collision frequency. -/
theorem minRate_le (m : Maxwell) (v : Velocity) : minRate m ≤ collisionRate m.value v := by
  let R := m.mean + m.mean
  let F := fun a w : Velocity => ‖a-w‖ * m.value w
  have hi (a) : Integrable (F a) := rate_maxwell m a
  have he (w : Velocity) : m.value (R - w) = m.value w := by
    have h : R - w - m.mean = -(w - m.mean) := by unfold R; abel
    simp only [Maxwell.value, h, norm_neg]
  have h (w : Velocity) : F m.mean w + F m.mean w ≤ F v w + F v (R-w) := by
    unfold F
    rw [he, ← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (m.value_pos w).le
    have htri := norm_sub_le (v-w) (v-(R-w))
    rw [show v-w-(v-(R-w)) = (2:ℝ) • (m.mean-w) by unfold R; module, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), two_mul] at htri
    exact htri
  have hh : (∫ w, F m.mean w + F m.mean w) ≤ (∫ w, F v w + F v (R-w)) :=
    integral_mono ((hi _).add (hi _)) ((hi _).add ((hi _).comp_sub_left R)) h
  rw [integral_add (hi _) (hi _), integral_add (hi _) ((hi _).comp_sub_left R),
    integral_sub_left_eq_self (F v) volume R] at hh
  change (∫ w, F m.mean w) ≤ ∫ w, F v w
  linarith

def weightedNorm (m : Maxwell) (u : H) := Real.sqrt (∫ v, energyDensity m u v)

theorem energyDensity_nonneg (m : Maxwell) (u : H) (v : Velocity) :
    0 ≤ energyDensity m u v :=
  mul_nonneg ((minRate_pos m).le.trans (minRate_le m v)) (sq_nonneg _)

theorem weightedNorm_sq (m : Maxwell) (u : H) :
    weightedNorm m u ^ 2 = ∫ v, energyDensity m u v :=
  Real.sq_sqrt (integral_nonneg (energyDensity_nonneg m u))

theorem weighted_lower (hi : Integrable (energyDensity m u)) :
    minRate m * ‖u‖ ^ 2 ≤ weightedNorm m u ^ 2 := by
  have hn : ‖u‖ ^ 2 = ∫ v, ‖u v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [weightedNorm_sq, hn, ← integral_const_mul]
  apply integral_mono _ hi
  · exact fun v => mul_le_mul_of_nonneg_right (minRate_le m v) (sq_nonneg _)
  · exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp
      (Lp.memLp u)).const_mul _

theorem Grad.dissipation (hg : Grad m c) (hc : 0 ≤ c) {gap : ℝ}
    (hgap : gap ≤ c * minRate m) : Dissipation m gap := by
  intro u L hL
  obtain ⟨hi,he⟩ := hg u L (linearCollision_iff_kinetic.mp hL)
  rw [← weightedNorm_sq] at he
  refine (mul_le_mul_of_nonneg_right hgap (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (weighted_lower hi) hc).trans he

end ExactFluid.ModeEnergy
end
