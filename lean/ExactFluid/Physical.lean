-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.NoClosure

@[expose] public section

noncomputable section
namespace ExactFluid.Physical
open MeasureTheory Filter HighFrequency KernelGeometry ExactFluid.Semigroup
open scoped ENNReal RealInnerProductSpace

/-! # Theorem 4.1 in physical velocities

Both copies of Y₀ use Lebesgue measure after conjugation by the inverse
square root of the Maxwellian.

* `kernel` and `graph` are given in physical variables. The integral kernel
  includes the inverse volume scaling appropriate to integration in dw.
* `coordinate_change` gives the unitary identification with `modeGraph`,
  and `no_closure` transfers high-frequency exclusion.
* `kernel_operator` and `domain_iff_existsUnique` establish boundedness of
  the integral part and the exact domain of the unbounded graph.
* `exists_exact_generator_of_mode` transports a semigroup realization.
* `no_closure_of_gradFormula` starts from `collision`, assuming the classical
  real Grad identity `GradFormula`. No change of coordinates is assumed.
-/

theorem speed_pos (m : Maxwell) : 0 < speed m := Real.sqrt_pos.mpr m.temp_pos

theorem speed_sq (m : Maxwell) : speed m ^ 2 = m.temperature := Real.sq_sqrt m.temp_pos.le

/-- Physical graph with its multiplication domain. No choice of axes occurs here. -/
def graph (m : Maxwell) (k : Velocity) (A B : ℝ) (u y : Y₀) : Prop :=
  domain m u ∧ ∀ᵐ v : Velocity, y v =
    (∫ w, kernel m A B v w * u w) -
      (↑(collisionRate m.value v) + ↑(inner ℝ k v) * Complex.I) * u v

abbrev Orthogonal := Velocity ≃ₗᵢ[ℝ] Velocity

/-- A proper rotation suffices. If the axes already agree, including at
zero wave number, use the identity. Otherwise compose two reflections. -/
theorem exists_aligned (k : Velocity) :
    ∃ R : Orthogonal, LinearMap.det R.toLinearMap = 1 ∧
      ∀ v, inner ℝ k (R v) = ‖k‖ * v 0 := by
  let a : Velocity := EuclideanSpace.single 0 ‖k‖
  have ha : ‖a‖ = ‖k‖ := by simp [a]
  have rot : ∃ R : Orthogonal, LinearMap.det R.toLinearMap = 1 ∧ R a = k := by
    by_cases he : a = k
    · exact ⟨LinearIsometryEquiv.refl ℝ Velocity, LinearMap.det_id, he⟩
    let b : Velocity := EuclideanSpace.single 1 1
    have hb : b ≠ 0 := norm_pos_iff.mp (by simp [b])
    let P : Orthogonal := (ℝ ∙ b)ᗮ.reflection
    let Q : Orthogonal := (ℝ ∙ (a - k))ᗮ.reflection
    have hp : P a = a := by
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [a, b, EuclideanSpace.inner_single_left]
    have hq : Q a = k := Submodule.reflection_sub ha
    refine ⟨P.trans Q, ?_, (congrArg Q hp).trans hq⟩
    change LinearMap.det (Q.toLinearMap.comp P.toLinearMap) = 1
    rw [LinearMap.det_comp]
    unfold P Q
    rw [Submodule.det_reflection, Submodule.det_reflection,
      Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal,
      finrank_span_singleton hb, finrank_span_singleton (sub_ne_zero.mpr he)]
    norm_num
  obtain ⟨R, hd, hR⟩ := rot
  refine ⟨R, hd, fun v => ?_⟩
  calc
    inner ℝ k (R v) = inner ℝ a v := by rw [← hR, R.inner_map_map]
    _ = _ := by simp [a, EuclideanSpace.inner_single_left]

variable (m : Maxwell) (R : Orthogonal)

/-- From normalized to physical velocity. -/
def coord : Velocity ≃ₜ Velocity :=
  (R.toHomeomorph.trans
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr (speed_pos m).ne').unit)).trans
    (Homeomorph.addLeft m.mean)

theorem coord_apply (v : Velocity) : coord m R v = m.mean + speed m • R v := rfl

theorem coord_center (v : Velocity) : coord m R v - m.mean = speed m • R v := by
  rw [coord_apply, add_sub_cancel_left]

theorem coord_norm (v : Velocity) : ‖coord m R v - m.mean‖ = speed m * ‖v‖ := by
  rw [coord_center, norm_smul, Real.norm_of_nonneg (speed_pos m).le, R.norm_map]

theorem coord_sep (v w : Velocity) :
    sep (coord m R v) (coord m R w) = speed m * sep v w := by
  unfold sep
  rw [coord_apply, coord_apply, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
    norm_smul, Real.norm_of_nonneg (speed_pos m).le, R.norm_map]

theorem coord_axial (v w : Velocity) :
    axial (coord m R v - m.mean) (coord m R w - m.mean) = speed m * axial v w := by
  have hs := speed_pos m
  have he : sep (coord m R v - m.mean) (coord m R w - m.mean) = speed m * sep v w := by
    rw [← coord_sep m R]
    unfold sep
    rw [sub_sub_sub_cancel_right]
  unfold axial
  rw [coord_norm, coord_norm, he]
  by_cases hz : sep v w = 0
  · simp [hz]
  field_simp

theorem coord_transport (k : Velocity) (hR : ∀ v, inner ℝ k (R v) = ‖k‖ * v 0)
    (v : Velocity) :
    inner ℝ k (coord m R v) =
      inner ℝ k m.mean + scale m * (‖k‖ / m.mass * v 0) := by
  have hρ := m.mass_pos
  rw [coord_apply, inner_add_right, real_inner_smul_right, hR]
  change _ = _ + m.mass * speed m * _
  field_simp

theorem coord_embedding : MeasurableEmbedding (coord m R) :=
  (coord m R).toMeasurableEquiv.measurableEmbedding

/-- The absolute determinant in the change of variables is (√T)³. -/
theorem coord_map :
    Measure.map (coord m R) volume =
      ENNReal.ofReal ((speed m ^ 3)⁻¹) • (volume : Measure Velocity) := by
  have hs := speed_pos m
  have ht := measurePreserving_add_left (volume : Measure Velocity) m.mean
  change Measure.map ((fun v => m.mean + v) ∘ ((fun v => speed m • v) ∘ R)) volume = _
  rw [← Measure.map_map ht.measurable (by fun_prop),
    ← Measure.map_map (by fun_prop) R.continuous.measurable, R.measurePreserving.map_eq,
    Measure.map_addHaar_smul _ hs.ne', Measure.map_smul _ ht.measurable.aemeasurable, ht.map_eq]
  simp [Velocity, abs_of_pos (show 0 < (speed m ^ 3)⁻¹ by positivity)]

theorem ae_coord (p : Velocity → Prop) :
    (∀ᵐ v, p v) ↔ ∀ᵐ v, p (coord m R v) := by
  have hs := speed_pos m
  rw [← (coord_embedding m R).ae_map_iff, coord_map,
    Measure.ae_ennreal_smul_measure_iff (by positivity)]

theorem memLp_coord {E : Type} [NormedAddCommGroup E] (f : Velocity → E) (p : ℝ≥0∞) :
    MemLp f p ↔ MemLp (f ∘ coord m R) p := by
  have hs := speed_pos m
  rw [← (coord_embedding m R).memLp_map_measure_iff, coord_map]
  refine ⟨fun h => h.smul_measure ENNReal.ofReal_ne_top, fun h => ?_⟩
  have hh := h.smul_measure (ENNReal.ofReal_ne_top (r := speed m ^ 3))
  rwa [smul_smul, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul] at hh

theorem integral_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Velocity → E) :
    (∫ v, f v) = (speed m ^ 3) • ∫ v, f (coord m R v) := by
  have hs := speed_pos m
  rw [← (coord_embedding m R).integral_map, coord_map, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem maxwell_coord (v : Velocity) :
    m.value (coord m R v) =
      m.mass / speed m ^ 3 * ExactFluid.Frequency.unitMaxwell.value v := by
  have hs := speed_pos m
  have hpow : m.temperature ^ (3 / 2 : ℝ) = speed m ^ 3 := by
    unfold speed
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul m.temp_pos.le]
    norm_num
  have hexp : -(speed m * ‖v‖) ^ 2 / (2 * m.temperature) = -‖v‖ ^ 2 / 2 := by
    rw [← speed_sq m]
    field_simp
  unfold Maxwell.value
  rw [coord_norm, hexp, Real.mul_rpow (by positivity) m.temp_pos.le, hpow]
  simp only [ExactFluid.Frequency.unitMaxwell, mul_one, sub_zero]
  ring

/-- The collision rate here is the actual Maxwellian convolution in Kinetic. -/
theorem rate_coord (v : Velocity) :
    collisionRate m.value (coord m R v) = scale m * UnitGas.ν ‖v‖ := by
  have hs := speed_pos m
  rw [← UnitGas.rate]
  unfold collisionRate
  rw [integral_coord m R, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  change speed m ^ 3 * (sep (coord m R v) (coord m R w) * m.value (coord m R w)) =
    m.mass * speed m * (sep v w * ExactFluid.Frequency.unitMaxwell.value w)
  rw [coord_sep, maxwell_coord]
  field_simp

/-- Density of the conjugated kernel times the volume Jacobian. The formula
also holds at the diagonal with Lean's value for division by zero. -/
theorem kernel_coord (A B : ℝ) (v w : Velocity) :
    (↑(speed m ^ 3) : ℂ) * kernel m A B (coord m R v) (coord m R w) =
      ↑(scale m) * gradKernel A B v w := by
  have hs := speed_pos m
  have e₁ : -(speed m * sep v w) ^ 2 / (8 * m.temperature) =
      -(sep v w ^ 2) / 8 := by rw [← speed_sq m]; field_simp
  have e₂ : (speed m * axial v w) ^ 2 / (2 * m.temperature) =
      axial v w ^ 2 / 2 := by rw [← speed_sq m]; field_simp
  have e₃ : -((speed m * ‖v‖) ^ 2 + (speed m * ‖w‖) ^ 2) / (4 * m.temperature) =
      -(‖v‖ ^ 2 + ‖w‖ ^ 2) / 4 := by rw [← speed_sq m]; field_simp
  unfold kernel gradKernel
  rw [coord_sep, coord_axial, coord_norm, coord_norm, e₁, e₂, e₃,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [show scale m = m.mass * speed m from rfl]
  by_cases hz : sep v w = 0
  · simp [hz]
  field_simp

/-- Square root of the Jacobian, for the L² normalization. -/
def amplitude : ℂ := ↑(Real.sqrt (speed m ^ 3))

theorem amplitude_ne : amplitude m ≠ 0 := by
  have hs := speed_pos m
  unfold amplitude
  positivity

theorem amplitude_sq : star (amplitude m) * amplitude m = ↑(speed m ^ 3) := by
  have hs := speed_pos m
  unfold amplitude
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]

def pull (u : Y₀) : Y₀ :=
  (((memLp_coord m R u 2).mp (Lp.memLp u)).const_mul (amplitude m)).toLp _

theorem pull_ae (u : Y₀) :
    ⇑(pull m R u) =ᵐ[volume] fun v => amplitude m * u (coord m R v) :=
  MemLp.coeFn_toLp _

theorem comp_ae {f g : Velocity → ℂ} (h : f =ᵐ[volume] g) :
    ∀ᵐ v, f (coord m R v) = g (coord m R v) :=
  (ae_coord m R (fun v => f v = g v)).mp h

def pullLinear : Y₀ →ₗ[ℂ] Y₀ where
  toFun := pull m R
  map_add' u y := by
    apply Lp.ext
    filter_upwards [pull_ae m R (u+y), pull_ae m R u, pull_ae m R y,
      comp_ae m R (Lp.coeFn_add u y), Lp.coeFn_add (pull m R u) (pull m R y)]
      with v huv hu hy ha hb
    simp only [huv, ha, hb, Pi.add_apply, hu, hy, mul_add]
  map_smul' z u := by
    change pull m R (z • u) = z • pull m R u
    apply Lp.ext
    filter_upwards [pull_ae m R (z • u), pull_ae m R u, comp_ae m R (Lp.coeFn_smul z u),
      Lp.coeFn_smul z (pull m R u)] with v hzu hu ha hb
    simp only [hzu, ha, hb, Pi.smul_apply, hu, smul_eq_mul]
    ring

theorem pull_inner (u y : Y₀) :
    inner ℂ (pullLinear m R u) (pullLinear m R y) = inner ℂ u y := by
  change inner ℂ (pull m R u) (pull m R y) = _
  rw [L2.inner_def, L2.inner_def, integral_coord m R (fun v => inner ℂ (u v) (y v)),
    Complex.real_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pull_ae m R u, pull_ae m R y] with v hu hy
  rw [hu, hy, ← smul_eq_mul, ← smul_eq_mul (amplitude m), inner_smul_left,
    inner_smul_right, ← mul_assoc, ← amplitude_sq, Complex.star_def]

theorem pull_surjective : Function.Surjective (pullLinear m R) := by
  intro y
  let f : Velocity → ℂ := fun v => (amplitude m)⁻¹ * y ((coord m R).symm v)
  have hf : MemLp f 2 := by
    apply (memLp_coord m R f 2).mpr
    simpa [Function.comp_def, f] using (Lp.memLp y).const_mul (amplitude m)⁻¹
  refine ⟨hf.toLp f, ?_⟩
  change pull m R (hf.toLp f) = y
  apply Lp.ext
  filter_upwards [pull_ae m R (hf.toLp f), comp_ae m R hf.coeFn_toLp] with v hu hv
  rw [hu, hv]
  simp [f, amplitude_ne m]

/-- The unitary change from physical, conjugated Lebesgue L² to mode coordinates. -/
def transform : Y₀ ≃ₗᵢ[ℂ] Y₀ :=
  LinearIsometryEquiv.ofSurjective
    ((pullLinear m R).isometryOfInner (pull_inner m R)) (pull_surjective m R)

theorem transform_ae (u : Y₀) :
    ⇑(transform m R u) =ᵐ[volume] fun v => amplitude m * u (coord m R v) :=
  pull_ae m R u

theorem integral_kernel_coord (A B : ℝ) (u : Y₀) (v : Velocity) :
    amplitude m * (∫ w, kernel m A B (coord m R v) w * u w) =
      ↑(scale m) * ∫ w, gradKernel A B v w * transform m R u w := by
  rw [integral_coord m R, Complex.real_smul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [transform_ae m R u] with w hw
  rw [hw, ← mul_assoc (↑(speed m ^ 3) : ℂ), kernel_coord]
  ring

theorem domain_iff (u : Y₀) :
    domain m u ↔ MemLp (fun v => (UnitGas.ν ‖v‖ : ℂ) * transform m R u v) 2 := by
  let f := (fun v => (collisionRate m.value v : ℂ) * u v) ∘ coord m R
  let g := fun v => (UnitGas.ν ‖v‖ : ℂ) * transform m R u v
  have he : ∀ᵐ v, amplitude m * f v = (scale m : ℂ) * g v := by
    filter_upwards [transform_ae m R u] with v hv
    simp only [f, g, Function.comp_apply, rate_coord, Complex.ofReal_mul, hv]
    ring
  unfold domain
  rw [memLp_coord m R]
  change MemLp f 2 ↔ MemLp g 2
  have hs : (scale m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos m).ne'
  constructor
  · intro hf
    apply ((hf.const_mul (amplitude m)).const_mul (scale m : ℂ)⁻¹).ae_eq
    filter_upwards [he] with v hv
    rw [hv, inv_mul_cancel_left₀ hs]
  · intro hg
    apply ((hg.const_mul (scale m : ℂ)).const_mul (amplitude m)⁻¹).ae_eq
    filter_upwards [he] with v hv
    rw [← hv, inv_mul_cancel_left₀ (amplitude_ne m)]

/-- Intertwining in both directions, with the full collision multiplier domain.
The drift remains outside the factor ρ√T. -/
theorem graph_iff (k : Velocity) (hR : ∀ v, inner ℝ k (R v) = ‖k‖ * v 0)
    (A B : ℝ) (u y : Y₀) :
    graph m k A B u y ↔
      modeGraph m k A B UnitGas.ν (transform m R u) (transform m R y) := by
  unfold graph modeGraph
  rw [domain_iff m R, ae_coord m R]
  refine and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards [transform_ae m R u, transform_ae m R y] with v hu hy
  rw [hy, hu, ← mul_right_inj' (amplitude_ne m), mul_sub, integral_kernel_coord,
    rate_coord, coord_transport m R k hR, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_mul]
  unfold drift
  ring_nf

/-- One unitary per wave vector works for all coefficients and graph pairs. -/
theorem coordinate_change (k : Velocity) :
    ∃ U : Y₀ ≃ₗᵢ[ℂ] Y₀,
      (∀ u, domain m u ↔ MemLp (fun v => (UnitGas.ν ‖v‖ : ℂ) * U u v) 2) ∧
      ∀ A B u y, graph m k A B u y ↔ modeGraph m k A B UnitGas.ν (U u) (U y) := by
  obtain ⟨R, _, hR⟩ := exists_aligned k
  exact ⟨transform m R, domain_iff m R, graph_iff m R k hR⟩

/-- The physical generator agrees with the explicit Grad expression on
its domain. The spectral exclusion only needs this direction of inclusion. -/
def generates (k : Velocity) (A B : ℝ) (T : ℝ → Module.End ℂ Y₀) : Prop :=
  IsContinuousSemigroup T ∧ ∀ x : (generator T).domain, graph m k A B x (generator T x)

/-- Theorem 4.1 for the physical conjugated Grad kernel. Eigenvalue exclusion is
unconditional, and applies to all semigroups with this generator action. -/
theorem no_closure (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0:ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      (∀ z : ℂ, ∀ u : Y₀, graph m k A B u (z • u) → u = 0) ∧
      ∀ T : ℝ → Module.End ℂ Y₀, generates m k A B T →
        (∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥) ∧
        ¬ ∃ V : Submodule ℂ Y₀, Module.finrank ℂ V = 5 ∧
          ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V := by
  obtain ⟨k₀, h₀, h⟩ := HighFrequency.no_closure A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro m k hk
  obtain ⟨U, _, hU⟩ := coordinate_change m k
  have hex (z : ℂ) (u : Y₀) (hu : graph m k A B u (z • u)) : u = 0 := by
    have he := (hU A B _ _).mp hu
    rw [map_smul] at he
    exact U.injective (((h m k hk).1 z (U u) he).trans (map_zero U).symm)
  refine ⟨hex, ?_⟩
  intro T hT
  have he (z : ℂ) (x : (generator T).domain)
      (hx : generator T x = z • (x : Y₀)) : (x : Y₀) = 0 :=
    hex z x (hx ▸ hT.2 x)
  refine ⟨?_, hT.1.no_five_dimensional_invariant he⟩
  intro V hV hiV
  exact (hT.1.on_invariant hiV).eq_bot_of_no_eigenvalue he

/-! ## Integrability and the domain of the graph -/

theorem rate_integrable (v : Velocity) :
    Integrable (fun w => ‖v - w‖ * m.value w) := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  obtain ⟨x, rfl⟩ := (coord m R).surjective v
  rw [← memLp_one_iff_integrable, memLp_coord m R, memLp_one_iff_integrable]
  have h := ExactFluid.Frequency.integrable_collision x
  rw [ExactFluid.Frequency.M_eq] at h
  apply (h.const_mul (speed m * (m.mass / speed m ^ 3))).congr
  filter_upwards with w
  have he := coord_sep m R x w
  unfold sep at he
  rw [Function.comp_apply, maxwell_coord, he]
  ring

theorem grad_row {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (v : Velocity) :
    MemLp (gradKernel A B v) 2 := by
  obtain ⟨P, hP, h⟩ := spherical (1/20) 2 (by norm_num) (by norm_num) (by norm_num)
  refine (l2_of_angular hA hB hP.le v ⟨?_, h v⟩).1
  unfold angularFactor axial sep
  fun_prop

/-- Every physical integral defining the kernel action is absolutely convergent. -/
theorem kernel_integrable {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (v : Velocity) (u : Y₀) :
    Integrable (fun w => kernel m A B v w * u w) := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  obtain ⟨x, rfl⟩ := (coord m R).surjective v
  suffices h : MemLp (kernel m A B (coord m R x)) 2 from h.integrable_mul (Lp.memLp u)
  rw [memLp_coord m R]
  apply (((grad_row hA hB x).const_mul (scale m : ℂ)).const_mul
    (↑(speed m ^ 3) : ℂ)⁻¹).ae_eq
  filter_upwards with w
  have hs := speed_pos m
  rw [← kernel_coord m R, inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem grad_symm (A B : ℝ) (v w : Velocity) :
    gradKernel A B v w = gradKernel A B w v := by
  have he : sep v w = sep w v := norm_sub_rev _ _
  have hz : axial v w = -axial w v := by unfold axial; rw [he, ← neg_div, neg_sub]
  unfold gradKernel
  rw [he, hz, neg_sq, add_comm (‖v‖ ^ 2)]

theorem grad_rows {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ v : Velocity, Integrable (fun w => ‖gradKernel A B v w‖) ∧
      (∫ w, ‖gradKernel A B v w‖) ≤ C := by
  obtain ⟨P, hP, h⟩ := spherical (1/20) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(B+16*A)*P, by positivity, ?_⟩
  intro v
  have hi : Integrable (fun w => ‖angularFactor (1/20) v w‖) := by simpa using (h v).1
  have hb : (∫ w, ‖angularFactor (1/20) v w‖) ≤ P / bracket v := by simpa using (h v).2
  have hle : ∀ᵐ w, ‖gradKernel A B v w‖ ≤ (B+16*A) * ‖angularFactor (1/20) v w‖ := by
    filter_upwards [volume.ae_ne v] with w hw
    refine (kernel_bound hA.le hB.le v w hw.symm).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (angularFactor (1/20) v w))
      (by positivity : 0 ≤ B + 16*A))
    unfold angularFactor
    rw [show -(sep v w ^ 2 + axial v w ^ 2) / 20 =
      -(1/20:ℝ) * (sep v w ^ 2 + axial v w ^ 2) by ring]
    exact le_of_eq (by ring)
  have hk := (grad_row hA.le hB.le v).aestronglyMeasurable
  have hin := (hi.const_mul (B+16*A)).mono' hk hle
  refine ⟨hin.norm, (integral_mono_ae hin.norm (hi.const_mul _) hle).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hb.trans (div_le_self hP.le (by unfold bracket; exact Real.one_le_sqrt.mpr (by nlinarith)))

/-- Weighted Cauchy-Schwarz for a single row, by completing a square. -/
theorem row_square {K u : Velocity → ℂ} {C : ℝ} (hC : 0 < C)
    (hK : Integrable (fun w => ‖K w‖)) (hb : (∫ w, ‖K w‖) ≤ C)
    (hi : Integrable (fun w => ‖K w‖ * ‖u w‖ ^ 2)) :
    ‖∫ w, K w * u w‖ ^ 2 ≤ C * ∫ w, ‖K w‖ * ‖u w‖ ^ 2 := by
  let t := ‖∫ w, K w * u w‖
  have ht : 0 ≤ t := norm_nonneg _
  have h : ‖∫ w, (2*C*t) • (K w * u w)‖ ≤
      ∫ w, t^2 * ‖K w‖ + C^2 * (‖K w‖ * ‖u w‖^2) := by
    apply norm_integral_le_of_norm_le ((hK.const_mul (t^2)).add (hi.const_mul (C^2)))
    filter_upwards with w
    simp only [Pi.add_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*C*t), norm_mul]
    linarith only [mul_nonneg (norm_nonneg (K w)) (sq_nonneg (t-C*‖u w‖))]
  rw [integral_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*C*t),
    integral_add (hK.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul] at h
  change 2*C*t*t ≤ _ at h
  change t^2 ≤ _
  apply le_of_mul_le_mul_left _ hC
  linarith only [h, mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

/-- Schur's test for a symmetric measurable kernel. -/
theorem schur {K : Velocity → Velocity → ℂ} {C : ℝ} (hC : 0 < C)
    (hm : Measurable (Function.uncurry K)) (hs : ∀ v w, K v w = K w v)
    (hK : ∀ v, Integrable (fun w => ‖K v w‖) ∧ (∫ w, ‖K v w‖) ≤ C)
    (u : Y₀) : MemLp (fun v => ∫ w, K v w * u w) 2 ∧
      (∫ v, ‖∫ w, K v w * u w‖^2) ≤ C^2 * ∫ w, ‖u w‖^2 := by
  let W : Velocity × Velocity → ℝ := fun z => ‖K z.1 z.2‖ * ‖u z.2‖^2
  have hu := (Lp.memLp u).aestronglyMeasurable
  have hu₂ := (memLp_two_iff_integrable_sq_norm hu).mp (Lp.memLp u)
  have hw : AEStronglyMeasurable W (volume.prod volume) :=
    hm.norm.aestronglyMeasurable.mul hu₂.aestronglyMeasurable.comp_snd
  have hcol (w : Velocity) : (∫ v, W (v,w)) ≤ C * ‖u w‖^2 := by
    have he (v : Velocity) : W (v,w) = ‖K w v‖ * ‖u w‖^2 := by unfold W; rw [hs v w]
    simp_rw [he]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hK w).2 (sq_nonneg _)
  have hi : Integrable W (volume.prod volume) := by
    apply (integrable_prod_iff' hw).mpr
    constructor
    · filter_upwards with w
      apply ((hK w).1.mul_const (‖u w‖^2)).congr
      filter_upwards with v
      unfold W
      rw [hs w v]
    · apply (hu₂.const_mul C).mono' hw.norm.prod_swap.integral_prod_right'
      filter_upwards with w
      have hn (v : Velocity) : 0 ≤ W (v,w) := by unfold W; positivity
      change ‖∫ v, ‖W (v,w)‖‖ ≤ C * ‖u w‖^2
      simp_rw [Real.norm_of_nonneg (hn _)]
      rw [Real.norm_of_nonneg (integral_nonneg hn)]
      exact hcol w
  have hmeas : AEStronglyMeasurable (fun z : Velocity × Velocity => K z.1 z.2 * u z.2)
      (volume.prod volume) := hm.aestronglyMeasurable.mul hu.comp_snd
  have hsq : ∀ᵐ v, ‖∫ w, K v w * u w‖^2 ≤ C * ∫ w, W (v,w) := by
    filter_upwards [hi.prod_right_ae] with v hv
    exact row_square hC (hK v).1 (hK v).2 hv
  have hi₂ : Integrable (fun v => ‖∫ w, K v w * u w‖^2) := by
    apply (hi.integral_prod_left.const_mul C).mono' (hmeas.integral_prod_right'.norm.pow 2)
    filter_upwards [hsq] with v hv
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
    exact hv
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas.integral_prod_right').mpr hi₂,
    (integral_mono_ae hi₂ (hi.integral_prod_left.const_mul C) hsq).trans ?_⟩
  rw [integral_const_mul, integral_integral_swap (f := fun v w => W (v,w)) hi,
    sq, mul_assoc, ← integral_const_mul C (fun w => ‖u w‖^2)]
  exact mul_le_mul_of_nonneg_left (integral_mono hi.integral_prod_right (hu₂.const_mul C) hcol) hC.le

theorem grad_bound {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C > (0:ℝ), ∀ u : Y₀, MemLp (fun v => ∫ w, gradKernel A B v w * u w) 2 ∧
      (∫ v, ‖∫ w, gradKernel A B v w * u w‖^2) ≤ C^2 * ∫ w, ‖u w‖^2 := by
  obtain ⟨C, hC, hk⟩ := grad_rows hA hB
  refine ⟨C, hC, fun u => schur hC ?_ (grad_symm A B) hk u⟩
  unfold Function.uncurry gradKernel axial sep
  fun_prop

theorem grad_memLp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (u : Y₀) :
    MemLp (fun v => ∫ w, gradKernel A B v w * u w) 2 :=
  ((grad_bound hA hB).choose_spec.2 u).1

theorem kernel_memLp {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (u : Y₀) :
    MemLp (fun v => ∫ w, kernel m A B v w * u w) 2 := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  rw [memLp_coord m R]
  apply (((grad_memLp hA hB (transform m R u)).const_mul (scale m : ℂ)).const_mul
    (amplitude m)⁻¹).ae_eq
  filter_upwards with v
  rw [← integral_kernel_coord, inv_mul_cancel_left₀ (amplitude_ne m)]
  rfl

theorem norm_sq_integral (u : Y₀) : ‖u‖^2 = ∫ v, ‖u v‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)]
  apply integral_congr_ae
  filter_upwards with v
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u v)).symm

/-- The normalized integral is represented by a bounded complex linear map. -/
theorem grad_operator {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ G : Y₀ →L[ℂ] Y₀, ∀ u : Y₀, ∀ᵐ v, G u v = ∫ w, gradKernel A B v w * u w := by
  obtain ⟨C, hC, h⟩ := grad_bound hA hB
  let g (u : Y₀) : Y₀ := (h u).1.toLp _
  have hg (u : Y₀) : ∀ᵐ v, g u v = ∫ w, gradKernel A B v w * u w := (h u).1.coeFn_toLp
  have hi (v : Velocity) (u : Y₀) : Integrable (fun w => gradKernel A B v w * u w) :=
    (grad_row hA.le hB.le v).integrable_mul (Lp.memLp u)
  let G : Y₀ →ₗ[ℂ] Y₀ :=
    { toFun := g
      map_add' := by
        intro u y
        apply Lp.ext
        filter_upwards [hg (u+y), hg u, hg y, Lp.coeFn_add (g u) (g y)] with v h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, ← integral_add (hi v u) (hi v y)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u y] with w hw
        rw [hw, Pi.add_apply, mul_add]
      map_smul' := by
        intro z u
        change g (z • u) = z • g u
        apply Lp.ext
        filter_upwards [hg (z • u), hg u, Lp.coeFn_smul z (g u)] with v h₁ h₂ h₃
        rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₂, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z u] with w hw
        rw [hw, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hb (u : Y₀) : ‖G u‖ ≤ C * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖g u‖^2 ≤ _
    rw [mul_pow, norm_sq_integral, norm_sq_integral]
    refine le_trans (le_of_eq ?_) (h u).2
    apply integral_congr_ae
    filter_upwards [hg u] with v hv
    rw [hv]
  exact ⟨G.mkContinuous C hb, hg⟩

/-- Conjugating a bounded normalized Grad operator gives a bounded operator
whose action is the physical integral. -/
theorem kernel_operator {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ K : Y₀ →L[ℂ] Y₀, ∀ u : Y₀, ∀ᵐ v, K u v = ∫ w, kernel m A B v w * u w := by
  obtain ⟨G, hG⟩ := grad_operator hA hB
  let R := LinearIsometryEquiv.refl ℝ Velocity
  let V := transform m R
  let K : Y₀ →L[ℂ] Y₀ := V.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((scale m : ℂ) • G).comp V.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨K, fun u => ?_⟩
  have he : transform m R (K u) = (scale m : ℂ) • G (transform m R u) :=
    V.apply_symm_apply _
  have ha := transform_ae m R (K u)
  rw [he] at ha
  rw [ae_coord m R]
  filter_upwards [ha, Lp.coeFn_smul (scale m : ℂ) (G (V u)), hG (V u)] with v hv hs hg
  apply mul_left_cancel₀ (amplitude_ne m)
  rw [integral_kernel_coord, ← hv]
  change ((scale m : ℂ) • G (V u) : Y₀) v = (scale m : ℂ) * _
  rw [hs, Pi.smul_apply, smul_eq_mul, hg]

/-- The collision multiplier controls streaming, including near the origin. -/
theorem axis_memLp {u : Y₀}
    (hν : MemLp (fun v => (UnitGas.ν ‖v‖ : ℂ) * u v) 2) :
    MemLp (fun v => (v 0 : ℂ) * u v) 2 := by
  let c := ExactFluid.Frequency.lo
  have hc : 0 < c := ExactFluid.Frequency.lo_pos
  have hb (v : Velocity) : c * ‖v 0‖ ≤ ‖UnitGas.ν ‖v‖‖ + (‖UnitGas.ν 0‖ + c) := by
    have h := (ExactFluid.Frequency.ordered_bounds le_rfl (norm_nonneg v)).1
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one] at h
    have hx : ‖v 0‖ ≤ Real.sqrt (1 + ‖v‖^2) := by
      apply (PiLp.norm_apply_le v 0).trans
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
    rw [Real.norm_eq_abs (UnitGas.ν ‖v‖), Real.norm_eq_abs (UnitGas.ν 0)]
    unfold UnitGas.ν
    change c * _ ≤ _ at h
    linarith only [h, mul_le_mul_of_nonneg_left hx hc.le,
      le_abs_self (ExactFluid.Frequency.ν ‖v‖), neg_le_abs (ExactFluid.Frequency.ν 0)]
  have hm : Measurable (fun v : Velocity => (v 0 : ℂ)) := by fun_prop
  apply ((hν.norm.add ((Lp.memLp u).norm.const_mul (‖UnitGas.ν 0‖ + c))).const_mul
    c⁻¹).mono' (hm.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
  filter_upwards with v
  simp only [Pi.add_apply, Pi.mul_apply, norm_mul, Complex.norm_real]
  rw [le_inv_mul_iff₀ hc, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (hb v) (norm_nonneg _)

theorem modeGraph_exists (k : Velocity) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (u : Y₀)
    (hν : MemLp (fun v => (UnitGas.ν ‖v‖ : ℂ) * u v) 2) :
    ∃ y, modeGraph m k A B UnitGas.ν u y := by
  have ha := (axis_memLp hν).const_mul ((↑(‖k‖ / m.mass) : ℂ) * Complex.I)
  have hg := (((grad_memLp hA hB u).sub (hν.add ha)).const_mul (scale m : ℂ)).sub
    ((Lp.memLp u).const_mul (drift m k))
  refine ⟨hg.toLp _, hν, ?_⟩
  filter_upwards [hg.coeFn_toLp] with v hv
  rw [hv]
  simp only [Pi.sub_apply, Pi.add_apply, Complex.ofReal_mul]
  ring

/-- Exact physical graph domain, without any semigroup assumption. -/
theorem domain_iff_existsUnique (k : Velocity) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (u : Y₀) : domain m u ↔ ∃! y, graph m k A B u y := by
  obtain ⟨U, hU, hG⟩ := coordinate_change m k
  constructor
  · intro hu
    obtain ⟨y, hy⟩ := modeGraph_exists m k hA hB (U u) ((hU u).mp hu)
    have hx : graph m k A B u (U.symm y) := (hG A B _ _).mpr (by simpa using hy)
    refine ⟨_, hx, fun z hz => ?_⟩
    apply Lp.ext
    filter_upwards [hz.2, hx.2] with v hv hw
    exact hv.trans hw.symm
  · rintro ⟨y, hy, _⟩
    exact hy.1

/-! ## Transport of a semigroup realization

A construction of the semigroup for modeGraph suffices. The same conjugation
preserves either generator inclusion or equality of the two graphs. -/

variable (U : Y₀ ≃ₗᵢ[ℂ] Y₀) (T : ℝ → Module.End ℂ Y₀)

def transported (t : ℝ) : Module.End ℂ Y₀ := U.symm.toLinearEquiv.conj (T t)

theorem transported_apply (t : ℝ) (x : Y₀) :
    transported U T t x = U.symm (T t (U x)) := rfl

theorem transported_semigroup (hT : IsContinuousSemigroup T) :
    IsContinuousSemigroup (transported U T) where
  zero x := by rw [transported_apply, hT.zero, U.symm_apply_apply]
  add s t hs ht x := by
    rw [transported_apply, hT.add s t hs ht, transported_apply, transported_apply,
      U.apply_symm_apply]
  continuous x := U.symm.continuous.comp_continuousOn' (hT.continuous (U x))

theorem map_deriv {f : ℝ → Y₀} {y : Y₀}
    (h : HasDerivWithinAt f y (Set.Ici 0) 0) :
    HasDerivWithinAt (fun t => U (f t)) (U y) (Set.Ici 0) 0 := by
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivWithinAt 0 h

theorem transported_deriv (x y : Y₀) :
    HasDerivWithinAt (fun t => transported U T t x) y (Set.Ici 0) 0 ↔
      HasDerivWithinAt (fun t => T t (U x)) (U y) (Set.Ici 0) 0 := by
  constructor
  · intro h
    simpa only [transported_apply, U.apply_symm_apply] using map_deriv U h
  · intro h
    simpa only [transported_apply, U.symm_apply_apply] using map_deriv U.symm h

theorem exists_generates_of_mode (k : Velocity) (A B : ℝ)
    (hT : HighFrequency.generates m k A B UnitGas.ν T) :
    ∃ S, generates m k A B S := by
  obtain ⟨V, _, hV⟩ := coordinate_change m k
  refine ⟨transported V T, transported_semigroup V T hT.1, ?_⟩
  intro x
  apply (hV A B _ _).mpr
  have hd := (transported_deriv V T x (generator (transported V T) x)).mp
    (hasDerivWithinAt_iff_generator.mpr ⟨x.property, rfl⟩)
  obtain ⟨hx, he⟩ := hasDerivWithinAt_iff_generator.mp hd
  rw [← he]
  exact hT.2 ⟨_, hx⟩

/-- In particular, a proof of exact generation in mode coordinates supplies
exact generation for the physical operator with no extra analytic hypotheses. -/
theorem exists_exact_generator_of_mode (k : Velocity) (A B : ℝ)
    (hT : IsContinuousSemigroup T)
    (hG : ∀ x y, modeGraph m k A B UnitGas.ν x y ↔
      HasDerivWithinAt (fun t => T t x) y (Set.Ici 0) 0) :
    ∃ S : ℝ → Module.End ℂ Y₀, IsContinuousSemigroup S ∧
      ∀ x y, graph m k A B x y ↔ HasDerivWithinAt (fun t => S t x) y (Set.Ici 0) 0 := by
  obtain ⟨V, _, hV⟩ := coordinate_change m k
  refine ⟨transported V T, transported_semigroup V T hT, fun x y => ?_⟩
  rw [hV A B, hG, transported_deriv]

/-! ## Interface to the original collision integral

Here the only kernel identification supplied by the caller is Grad's formula
on real data. The loss decomposition and the passage to complex modes follow
from it. The preceding graph results use the explicit formula directly. -/

theorem linearized_eq (f : Velocity → ℝ) (v : Velocity) :
    linearized m f v = compactPart m f v - collisionRate m.value v * f v := by
  have hp := Real.sqrt_pos.mpr (m.value_pos v)
  unfold linearized compactPart collision
  rw [show unweight m f v = Real.sqrt (m.value v) * f v from rfl]
  field_simp
  ring

theorem complex_linearized {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hG : GradFormula m A B) (u : Y₀) :
    ∀ᵐ v, complexify (linearized m) u v =
      (∫ w, kernel m A B v w * u w) - (collisionRate m.value v : ℂ) * u v := by
  filter_upwards [hG (fun w => (u w).re) (Lp.memLp u).re,
    hG (fun w => (u w).im) (Lp.memLp u).im] with v hr hi
  have hint := kernel_integrable m hA.le hB.le v u
  have hre : (∫ w, kernel m A B v w * u w).re = ∫ w, (kernel m A B v w).re * (u w).re := by
    refine (integral_re hint).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with w
    change (kernel m A B v w * u w).re = _
    rw [Complex.mul_re, show (kernel m A B v w).im = 0 from rfl, zero_mul, sub_zero]
  have him : (∫ w, kernel m A B v w * u w).im = ∫ w, (kernel m A B v w).re * (u w).im := by
    refine (integral_im hint).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with w
    change (kernel m A B v w * u w).im = _
    rw [Complex.mul_im, show (kernel m A B v w).im = 0 from rfl, zero_mul, add_zero]
  unfold complexify
  rw [linearized_eq, linearized_eq, hr, hi, ← hre, ← him]
  apply Complex.ext <;> simp

theorem boltzmannGraph_eq {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hG : GradFormula m A B)
    (k : Velocity) : boltzmannGraph m k = graph m k A B := by
  funext u y
  apply propext
  unfold boltzmannGraph graph
  refine and_congr_right fun _ => eventually_congr ?_
  filter_upwards [complex_linearized m hA hB hG u] with v hv
  rw [hv, add_mul, sub_add_eq_sub_sub]

theorem no_closure_of_gradFormula (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hG : ∀ m, GradFormula m A B) :
    ∃ k₀ > (0:ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      (∀ z : ℂ, ∀ u : Y₀, boltzmannGraph m k u (z • u) → u = 0) ∧
      ∀ T : ℝ → Module.End ℂ Y₀, IsContinuousSemigroup T ∧
        (∀ x : (generator T).domain, boltzmannGraph m k x (generator T x)) →
        (∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥) ∧
        ¬ ∃ V : Submodule ℂ Y₀, Module.finrank ℂ V = 5 ∧
          ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V := by
  simp only [fun m k => boltzmannGraph_eq m hA hB (hG m) k]
  exact no_closure A B hA hB

end ExactFluid.Physical
end
