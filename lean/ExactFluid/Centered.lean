-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.ModeRecovery
public import ExactFluid.LocalMoments

@[expose] public section

noncomputable section
namespace ExactFluid.Centered

/-! # Change of rest frame in Proposition 2.7

The centered density at velocity v is the laboratory density at v + a.
Translation acts on physical densities, so the operator on Gas includes
the ratio of the two polynomial weights.

* velocity, coefficient_velocity and active_velocity transport the Gas
  state and its Fourier coefficients.
* realFive and five are the corresponding triangular equivalences for
  localFields and momentAt. The same formula works at every wave.
* identify, injective_of_centered and graph_injective_iff transfer the
  slow coordinates and graph injectivity. injective_of_centered_graph
  uses the centered graph's Lipschitz inverse and its tangent at zero.
* recover_centered_modes takes modes in the centered unit frame.
  recover_modes takes physical modes, using normalizeMode to perform
  the conjugation inside each invariant space. -/

open MeasureTheory Set Filter Fluid Topology
open scoped ENNReal RealInnerProductSpace

variable {q ρ γ : ℝ} {m : Maxwell} {g : Gas} {k : Wave}

def move (a : Velocity) : Phase ≃ᵐ Phase :=
  (MeasurableEquiv.refl Box).prodCongr (MeasurableEquiv.addRight a)

theorem move_preserves (a : Velocity) : MeasurePreserving (move a) volume volume :=
  (MeasurePreserving.id (volume : Measure Box)).prod (measurePreserving_add_right volume a)

@[simp] theorem move_apply (a : Velocity) (z : Phase) : move a z = (z.1,z.2 + a) := rfl

theorem bracket_le (v a : Velocity) : bracket v ≤ (2 + ‖a‖) * bracket (v+a) := by
  have h : 1 ≤ bracket (v+a) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v+a‖])
  have h' : ‖v+a‖ ≤ bracket (v+a) := Real.le_sqrt_of_sq_le (by linarith)
  calc
    _ ≤ 1 + ‖v‖ := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg v]⟩
    _ ≤ 1 + (‖v+a‖ + ‖a‖) := by
      have hh := norm_sub_le (v+a) a
      rw [add_sub_cancel_right] at hh
      exact add_le_add_right hh _
    _ ≤ _ := by linarith only [h, h', mul_le_mul_of_nonneg_left h (norm_nonneg a)]

theorem weight_le (v a : Velocity) (q : ℝ) :
    bracket v ^ q ≤ (2 + ‖a‖) ^ |q| * bracket (v+a) ^ q := by
  have hv := bracket_pos v
  have hw := bracket_pos (v+a)
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h, ← Real.mul_rpow (by positivity) hw.le]
    exact Real.rpow_le_rpow hv.le (bracket_le v a) h
  · have h' := bracket_le (v+a) (-a)
    rw [add_neg_cancel_right, norm_neg] at h'
    have hb := Real.rpow_le_rpow hw.le h' (neg_nonneg.mpr h)
    rw [Real.mul_rpow (by positivity) hv.le] at hb
    rw [abs_of_nonpos h, show bracket v ^ q = (bracket v ^ (-q))⁻¹ by
      rw [← Real.rpow_neg hv.le, neg_neg], show bracket (v+a) ^ q = (bracket (v+a) ^ (-q))⁻¹ by
      rw [← Real.rpow_neg hw.le, neg_neg], ← div_eq_mul_inv, inv_eq_one_div]
    exact (div_le_div_iff₀ (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hw _)).mpr
      (by rw [one_mul]; exact hb)

def weighted (q : ℝ) (a : Velocity) (g : Gas) (z : Phase) :=
  density q g (move a z) * bracket z.2 ^ q

theorem weighted_meas (q : ℝ) (a : Velocity) (g : Gas) : Measurable (weighted q a g) := by
  exact ((ModeEnergy.measurable_density q g).comp (move a).measurable).mul
    (by unfold bracket; fun_prop)

theorem weighted_bound (q : ℝ) (a : Velocity) (g : Gas) :
    ∀ᵐ z : Phase, ‖weighted q a g z‖ ≤ (2 + ‖a‖) ^ |q| * ‖g‖ := by
  filter_upwards [(move_preserves a).quasiMeasurePreserving.ae
    (Conservation.density_bound q g)] with z hz
  unfold weighted
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (bracket_pos _) _)]
  calc
    _ ≤ |density q g (move a z)| * ((2 + ‖a‖) ^ |q| * bracket (z.2+a) ^ q) :=
      mul_le_mul_of_nonneg_left (weight_le _ _ _) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hz (by positivity)

def shiftGas (q : ℝ) (a : Velocity) (g : Gas) : Gas :=
  (memLp_top_of_bound (weighted_meas q a g).aestronglyMeasurable _
    (weighted_bound q a g)).toLp _

theorem shiftGas_ae (q : ℝ) (a : Velocity) (g : Gas) :
    ⇑(shiftGas q a g) =ᵐ[volume] weighted q a g := MemLp.coeFn_toLp _

theorem shiftGas_bound (q : ℝ) (a : Velocity) (g : Gas) :
    ‖shiftGas q a g‖ ≤ (2 + ‖a‖) ^ |q| * ‖g‖ := by
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [shiftGas_ae q a g, weighted_bound q a g] with z hz hb
  rwa [hz]

theorem shift_density (q : ℝ) (a : Velocity) (g : Gas) :
    ∀ᵐ z : Phase, density q (shiftGas q a g) z = density q g (move a z) := by
  filter_upwards [shiftGas_ae q a g] with z hz
  rw [density, hz, weighted, mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne']

theorem density_ext (q : ℝ) {g h : Gas} (he : density q g =ᵐ[volume] density q h) : g = h := by
  apply Lp.ext
  filter_upwards [he] with z hz
  exact (div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp hz

theorem shift_inverse (q : ℝ) (a : Velocity) (g : Gas) :
    shiftGas q (-a) (shiftGas q a g) = g := by
  apply density_ext q
  filter_upwards [shift_density q (-a) (shiftGas q a g),
    (move_preserves (-a)).quasiMeasurePreserving.ae (shift_density q a g)] with z hz he
  rw [hz, he]
  simp

def shiftLinear (q : ℝ) (a : Velocity) : Gas →ₗ[ℝ] Gas where
  toFun := shiftGas q a
  map_add' g h := by
    apply Lp.ext
    filter_upwards [shiftGas_ae q a (g+h), shiftGas_ae q a g, shiftGas_ae q a h,
      (move_preserves a).quasiMeasurePreserving.ae (Lp.coeFn_add g h),
      Lp.coeFn_add (shiftGas q a g) (shiftGas q a h)] with z ha hg hh he ht
    simp only [ht, Pi.add_apply, ha, hg, hh, weighted, density, he, add_div, add_mul]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [shiftGas_ae q a (c • g), shiftGas_ae q a g,
      (move_preserves a).quasiMeasurePreserving.ae (Lp.coeFn_smul c g),
      Lp.coeFn_smul c (shiftGas q a g)] with z ha hg he ht
    simp only [ht, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ha, hg, weighted, density,
      he, mul_div_assoc, mul_assoc]

/-- Bounded invertible translation for every real weight exponent. -/
def velocity (q : ℝ) (a : Velocity) : Gas ≃L[ℝ] Gas where
  toLinearMap := shiftLinear q a
  invFun := shiftGas q (-a)
  left_inv := shift_inverse q a
  right_inv g := by
    change shiftGas q a (shiftGas q (-a) g) = g
    simpa only [neg_neg] using shift_inverse q (-a) g
  continuous_toFun := ((shiftLinear q a).mkContinuous _ (shiftGas_bound q a)).continuous
  continuous_invFun := ((shiftLinear q (-a)).mkContinuous _ (shiftGas_bound q (-a))).continuous

theorem velocity_density (q : ℝ) (a : Velocity) (g : Gas) :
    ∀ᵐ z : Phase, density q (velocity q a g) z = density q g (z.1,z.2+a) :=
  shift_density q a g

theorem coefficient_velocity (q : ℝ) (a : Velocity) (g : Gas) (k : Wave) :
    ∀ᵐ v : Velocity, coefficient q (velocity q a g) k v = coefficient q g k (v+a) := by
  have he : ∀ᵐ v : Velocity, ∀ᵐ x : Box,
      density q (velocity q a g) (x,v) = density q g (x,v+a) :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure Velocity)) (ν := (volume : Measure Box))
      (p := fun z => density q (velocity q a g) z.swap = density q g (z.2,z.1+a))
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (velocity_density q a g))
  filter_upwards [he] with v hv
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]

theorem active_velocity (q : ℝ) (a : Velocity) (g : Gas) (k : Wave) :
    active q (velocity q a g) k ↔ active q g k := by
  unfold active
  apply not_congr
  constructor
  · intro h
    have hh : ∀ᵐ v : Velocity, coefficient q g k (v+a) = 0 := by
      filter_upwards [coefficient_velocity q a g k, h] with v he hz
      exact he.symm.trans hz
    filter_upwards [(measurePreserving_add_right (volume : Measure Velocity) (-a)).quasiMeasurePreserving.ae hh]
      with v hv
    simpa using hv
  · intro h
    filter_upwards [coefficient_velocity q a g k,
      (measurePreserving_add_right (volume : Measure Velocity) a).quasiMeasurePreserving.ae h]
      with v he hz
    exact he.trans hz

/-! ## The five fields in each Fourier mode -/

abbrev Five := Fin 5 → ℂ

/-- In the order mass, three momenta and energy, the change of frame is
unit lower triangular. -/
def triangle (a : Velocity) (u : Five) : Five :=
  ![u 0, u 1 - a 0 * u 0, u 2 - a 1 * u 0, u 3 - a 2 * u 0,
    u 4 - 2 * (a 0 * u 1 + a 1 * u 2 + a 2 * u 3) + (‖a‖ : ℂ)^2 * u 0]

theorem triangle_inverse (a : Velocity) (u : Five) : triangle (-a) (triangle a u) = u := by
  have he : (‖a‖ : ℂ)^2 = (a 0 : ℂ)^2 + (a 1 : ℂ)^2 + (a 2 : ℂ)^2 := by
    have hr : ‖a‖^2 = (a 0)^2 + (a 1)^2 + (a 2)^2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [sq]
    exact_mod_cast hr
  funext j
  fin_cases j <;> simp [triangle, he]
  ring

def five (a : Velocity) : Five ≃ₗ[ℂ] Five where
  toFun := triangle a
  invFun := triangle (-a)
  left_inv := triangle_inverse a
  right_inv u := by simpa using triangle_inverse (-a) u
  map_add' u w := by
    funext j
    fin_cases j <;> simp [triangle] <;> ring
  map_smul' c u := by
    funext j
    fin_cases j <;> simp [triangle] <;> ring

def fields (a : Velocity) (K : Finset Wave) : Fields K ≃ₗ[ℂ] Fields K :=
  LinearEquiv.piCongrRight fun _ => five a

def tests (v : Velocity) : Five := fun j => ↑(invariantTest v j)

theorem five_tests (a v : Velocity) : five a (tests v) = tests (v-a) := by
  change triangle a (tests v) = _
  funext j
  fin_cases j <;> simp [triangle, tests, invariantTest, norm_sub_sq_real,
    PiLp.inner_apply, Fin.sum_univ_three]

def sample (q : ℝ) (g : Gas) (k : Wave) (z : Phase) : Five :=
  (character k z.1 * (density q g z : ℂ)) • tests z.2

theorem sample_apply (q : ℝ) (g : Gas) (k : Wave) (z : Phase) (j : Fin 5) :
    sample q g k z j = character k z.1 * (invariantTest z.2 j * density q g z : ℝ) := by
  simp [sample, tests]
  ring

theorem sample_integrable (hq : 6 < q) (g : Gas) (k : Wave) :
    Integrable (sample q g k) := by
  apply Integrable.of_eval
  intro j
  simp only [sample_apply]
  exact ModeEnergy.moment_integrable hq g k j

theorem moment_vector (hq : 6 < q) (g : Gas) (k : Wave) :
    momentAt q g k = ∫ z, sample q g k z := by
  funext j
  rw [eval_integral (fun l => (sample_integrable hq g k).eval l)]
  simp only [sample_apply, momentAt]

theorem moment_velocity (hq : 6 < q) (a : Velocity) (g : Gas) (k : Wave) :
    momentAt q (velocity q a g) k = five a (momentAt q g k) := by
  rw [moment_vector hq, moment_vector hq]
  let T : Five →L[ℂ] Five := (five a).toLinearMap.toContinuousLinearMap
  change _ = T (∫ z, sample q g k z)
  rw [← T.integral_comp_comm (sample_integrable hq g k)]
  conv_rhs => rw [← (move_preserves a).integral_comp (move a).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [velocity_density q a g] with z hz
  change sample q (velocity q a g) k z = five a (sample q g k (move a z))
  rw [sample, sample, map_smul, five_tests, move_apply, hz]
  simp

theorem moments_velocity (hq : 6 < q) (a : Velocity) (K : Finset Wave) (g : Gas) :
    moments q K (velocity q a g) = fields a K (moments q K g) := by
  funext k
  exact moment_velocity hq a g k.val

/-! ## Local real fields and their spatial Fourier transform -/

def realTriangle (a : Velocity) (u : Primitive.Vector) : Primitive.Vector :=
  ![u 0, u 1 - a 0 * u 0, u 2 - a 1 * u 0, u 3 - a 2 * u 0,
    u 4 - 2 * (a 0 * u 1 + a 1 * u 2 + a 2 * u 3) + ‖a‖^2 * u 0]

def complexify (u : Primitive.Vector) : Five := fun j => ↑(u j)

theorem complexify_injective : Function.Injective complexify :=
  fun _ _ h => funext fun j => Complex.ofReal_injective (congrFun h j)

theorem complexify_triangle (a : Velocity) (u : Primitive.Vector) :
    complexify (realTriangle a u) = five a (complexify u) := by
  change _ = triangle a _
  funext j
  fin_cases j <;> simp [complexify, realTriangle, triangle]

theorem realTriangle_inverse (a : Velocity) (u : Primitive.Vector) :
    realTriangle (-a) (realTriangle a u) = u := by
  apply complexify_injective
  rw [complexify_triangle, complexify_triangle]
  exact triangle_inverse a (complexify u)

def realFive (a : Velocity) : Primitive.Vector ≃ₗ[ℝ] Primitive.Vector where
  toFun := realTriangle a
  invFun := realTriangle (-a)
  left_inv := realTriangle_inverse a
  right_inv u := by simpa using realTriangle_inverse (-a) u
  map_add' u w := by
    funext j
    fin_cases j <;> simp [realTriangle] <;> ring
  map_smul' c u := by
    funext j
    fin_cases j <;> simp [realTriangle] <;> ring

theorem realFive_tests (a v : Velocity) :
    realFive a (invariantTest v) = invariantTest (v-a) := by
  apply complexify_injective
  exact (complexify_triangle a (invariantTest v)).trans (five_tests a v)

def localSample (q : ℝ) (g : Gas) (x : Box) (v : Velocity) : Primitive.Vector :=
  density q g (x,v) • invariantTest v

theorem local_integral (hq : 6 < q) (g : Gas) :
    ∀ᵐ x : Box, Integrable (localSample q g x) ∧
      Primitive.localFields q g x = ∫ v, localSample q g x v := by
  filter_upwards [Primitive.sliced q g] with x hx
  have hi (j : Fin 5) : Integrable (fun v => localSample q g x v j) := by
    simp only [localSample, Pi.smul_apply, smul_eq_mul, mul_comm (density _ _ _)]
    exact hx.integrable_mul hq (measurable_test j) zero_le_one
      (fun v => by simpa using bound_test v j)
  refine ⟨Integrable.of_eval hi, ?_⟩
  funext j
  rw [eval_integral hi]
  simp only [Primitive.localFields, localSample, Pi.smul_apply, smul_eq_mul,
    mul_comm (density _ _ _)]

theorem localFields_velocity (hq : 6 < q) (a : Velocity) (g : Gas) :
    ∀ᵐ x, Primitive.localFields q (velocity q a g) x =
      realFive a (Primitive.localFields q g x) := by
  have hs : ∀ᵐ x : Box, ∀ᵐ v : Velocity,
      density q (velocity q a g) (x,v) = density q g (x,v+a) :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
      (p := fun z => density q (velocity q a g) z = density q g (z.1,z.2+a))
      (velocity_density q a g)
  filter_upwards [local_integral hq g, local_integral hq (velocity q a g), hs] with x hx hy he
  rw [hy.2, hx.2]
  let T : Primitive.Vector →L[ℝ] Primitive.Vector := (realFive a).toLinearMap.toContinuousLinearMap
  change _ = T (∫ v, localSample q g x v)
  rw [← T.integral_comp_comm hx.1]
  have mp := measurePreserving_add_right (volume : Measure Velocity) a
  conv_rhs => rw [← mp.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [he] with v hv
  change localSample q (velocity q a g) x v = realFive a (localSample q g x (v+a))
  rw [localSample, localSample, map_smul, realFive_tests, add_sub_cancel_right, hv]

/-- Fourier transform the real fields after the triangular coordinate
change, or change the complex coordinates of their Fourier transform. -/
theorem fourier_localFields (hq : 6 < q) (a : Velocity) (g : Gas) (k : Wave) :
    (fun j => ∫ x, character k x * ↑(realFive a (Primitive.localFields q g x) j)) =
      five a (fun j => ∫ x, character k x * ↑(Primitive.localFields q g x j)) := by
  have he : (fun j => ∫ x, character k x * ↑(Primitive.localFields q g x j)) =
      momentAt q g k := funext fun j => (Primitive.integrated hq g k j).symm
  rw [he, ← moment_velocity hq]
  funext j
  rw [Primitive.integrated hq]
  apply integral_congr_ae
  filter_upwards [localFields_velocity hq a g] with x hx
  rw [hx]

/-! ## Slow coordinates and graphs -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {i : E →L[ℝ] Gas} {j : F →L[ℝ] Gas}
  {a : Velocity} {K : Finset Wave}

/-- Canonical choice of centered slow coordinates. The parameter space is
unchanged and its inclusion is transported to the new frame. -/
def inclusion (q : ℝ) (a : Velocity) (i : E →L[ℝ] Gas) : E →L[ℝ] Gas :=
  (velocity q a).toContinuousLinearMap.comp i

theorem inclusion_apply (q : ℝ) (a : Velocity) (i : E →L[ℝ] Gas) (x : E) :
    inclusion q a i x = velocity q a (i x) := rfl

theorem inclusion_injective (q : ℝ) (a : Velocity) (hi : Function.Injective i) :
    Function.Injective (inclusion q a i) := (velocity q a).injective.comp hi

theorem inclusion_range (q : ℝ) (a : Velocity) (i : E →L[ℝ] Gas) :
    LinearMap.range (inclusion q a i).toLinearMap =
      (LinearMap.range i.toLinearMap).map (velocity q a).toLinearEquiv.toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨i x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

/-- The two slow subspaces as subspaces of Gas. -/
def identify (q : ℝ) (a : Velocity) (i : E →L[ℝ] Gas) :
    LinearMap.range i.toLinearMap ≃L[ℝ] LinearMap.range (inclusion q a i).toLinearMap :=
  (velocity q a).ofSubmodules _ _ (inclusion_range q a i).symm

theorem identify_apply (q : ℝ) (a : Velocity) (i : E →L[ℝ] Gas)
    (x : LinearMap.range i.toLinearMap) :
    (identify q a i x).val = velocity q a x.val := rfl

/-- Allow independently parametrized centered slow spaces. The identification
is a commuting square of inclusions and the bounded velocity equivalence. -/
theorem injective_of_centered (hq : 6 < q) (e : E ≃L[ℝ] F)
    (he : ∀ x, j (e x) = velocity q a (i x))
    (hj : Function.Injective (fun y => moments q K (j y))) :
    Function.Injective (fun x => moments q K (i x)) := by
  intro x y h
  apply e.injective
  apply hj
  change moments q K (j (e x)) = moments q K (j (e y))
  rw [he, he, moments_velocity hq, moments_velocity hq]
  exact congrArg (fields a K) h

theorem injective_iff (hq : 6 < q) (a : Velocity) (K : Finset Wave) (i : E →L[ℝ] Gas) :
    Function.Injective (fun x => moments q K (inclusion q a i x)) ↔
      Function.Injective (fun x => moments q K (i x)) := by
  simp_rw [inclusion_apply, moments_velocity hq]
  exact (fields a K).injective.of_comp_iff (fun x => moments q K (i x))

theorem injOn_iff (hq : 6 < q) (a : Velocity) (K : Finset Wave) (S : Set Gas) :
    InjOn (moments q K) (velocity q a '' S) ↔ InjOn (moments q K) S := by
  constructor
  · intro h x hx y hy he
    apply (velocity q a).injective
    apply h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rw [moments_velocity hq, moments_velocity hq, he]
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    rw [moments_velocity hq, moments_velocity hq] at he
    exact congrArg (velocity q a) (h hx hy ((fields a K).injective he))

theorem graph_image (q : ℝ) (a : Velocity) (M : Gas) (i : E →L[ℝ] Gas)
    (h : E → Gas) (δ : ℝ) :
    velocity q a '' graphSet M i h δ =
      graphSet (velocity q a M) (inclusion q a i) (fun x => velocity q a (h x)) δ := by
  simp only [graphSet, image_image, map_add, inclusion_apply]

theorem graph_injective_iff (hq : 6 < q) (a : Velocity) (K : Finset Wave)
    (M : Gas) (i : E →L[ℝ] Gas) (h : E → Gas) (δ : ℝ) :
    InjOn (moments q K)
      (graphSet (velocity q a M) (inclusion q a i) (fun x => velocity q a (h x)) δ) ↔
    InjOn (moments q K) (graphSet M i h δ) := by
  rw [← graph_image, injOn_iff hq]

/-- If recovery is known on the nonlinear graph itself, take its tangent
at zero. Here we use exactly the Lipschitz inverse in closedLaw and the
little-o bound in the manifold theorem. -/
theorem injective_of_graph (hq : 6 < q) {M : Gas} {h : E → Gas} {δ : ℝ}
    {D : Fields K →L[ℝ] E} (hi : Function.Injective i) (hδ : 0 < δ) (h0 : h 0 = 0)
    (ht : Asymptotics.IsLittleO (𝓝 (0 : E)) h (fun x => x))
    (law : closedLaw q (graphSet M i h δ) K D) :
    Function.Injective (fun x => moments q K (i x)) := by
  obtain ⟨J,hJ⟩ := (moment_maps q hq K).1
  obtain ⟨_,_,C,hC,_,hl,_⟩ := law
  have hM : M ∈ graphSet M i h δ := ⟨0, Metric.mem_ball_self hδ, by simp [h0]⟩
  have bound (y : E) (hy : y ∈ Metric.ball (0:E) δ) (hz : J (i y) = 0) :
      ‖i y‖ ≤ (C * ‖J‖ + 1) * ‖h y‖ := by
    have hy' : M + i y + h y ∈ graphSet M i h δ := ⟨y, hy, rfl⟩
    have hb := hl _ hy' _ hM
    rw [← hJ, ← hJ, map_add, map_add, hz, add_zero, add_sub_cancel_left,
      add_assoc, add_sub_cancel_left] at hb
    calc
      ‖i y‖ ≤ ‖i y + h y‖ + ‖h y‖ := by
        simpa only [add_sub_cancel_right] using norm_sub_le (i y + h y) (h y)
      _ ≤ C * (‖J‖ * ‖h y‖) + ‖h y‖ := add_le_add_left
        (hb.trans (mul_le_mul_of_nonneg_left (J.le_opNorm _) hC)) _
      _ = _ := by ring
  have ker (x : E) (hz : J (i x) = 0) : x = 0 := by
    by_contra hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hi' : 0 < ‖i x‖ := norm_pos_iff.mpr (fun e => hx (hi (e.trans (map_zero i).symm)))
    let B := C * ‖J‖ + 1
    have hB : 0 < B := by unfold B; positivity
    let ε := ‖i x‖ / (2 * B * ‖x‖)
    have hε : 0 < ε := by unfold ε; positivity
    have he : B * ε * ‖x‖ < ‖i x‖ := by
      unfold ε
      field_simp
      linarith
    have hlim : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t • x) := by fun_prop
      simpa only [zero_smul] using hc.continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht',hy,hty⟩ := (hpos.and ((hlim.eventually (Metric.ball_mem_nhds _ hδ)).and
      (hlim.eventually (Asymptotics.isLittleO_iff.mp ht hε)))).exists
    have hb := bound (t • x) hy (by rw [map_smul, map_smul, hz, smul_zero])
    change ‖h (t • x)‖ ≤ ε * ‖t • x‖ at hty
    change ‖i (t • x)‖ ≤ B * ‖h (t • x)‖ at hb
    have hh := hb.trans (mul_le_mul_of_nonneg_left hty hB.le)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht'.le] at hh
    linarith only [hh, mul_lt_mul_of_pos_left he ht']
  intro x y hxy
  apply sub_eq_zero.mp
  apply ker
  rw [map_sub, map_sub, hJ, hJ]
  exact sub_eq_zero.mpr hxy

/-- The graph may use its own centered parameter space and its own
chart. Transfer its tangent injectivity to the original inclusion. -/
theorem injective_of_centered_graph (hq : 6 < q) (e : E ≃L[ℝ] F)
    (he : ∀ x, j (e x) = velocity q a (i x))
    {M : Gas} {h : F → Gas} {δ : ℝ} {D : Fields K →L[ℝ] F}
    (hi : Function.Injective i) (hδ : 0 < δ) (h0 : h 0 = 0)
    (ht : Asymptotics.IsLittleO (𝓝 (0 : F)) h (fun x => x))
    (law : closedLaw q (graphSet M j h δ) K D) :
    Function.Injective (fun x => moments q K (i x)) := by
  apply injective_of_centered hq e he
  refine injective_of_graph hq ?_ hδ h0 ht law
  intro u v huv
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  rw [he, he] at huv
  exact congrArg e (hi ((velocity q a).injective huv))

/-! ## Maxwellian normalization and conjugated Fourier coefficients -/

open ModeEnergy

theorem rest_value (m : Maxwell) (v : Velocity) : m.value (v+m.mean) = (rest m).value v := by
  simp [Maxwell.value, rest]

theorem centered_equilibrium {M : Gas} (hM : equilibrium q m M) :
    equilibrium q (rest m) (velocity q m.mean M) := by
  filter_upwards [velocity_density q m.mean M,
    (move_preserves m.mean).quasiMeasurePreserving.ae hM] with z hz he
  exact hz.trans (he.trans (rest_value m z.2))

theorem unit_value (m : Maxwell) (v : Velocity) :
    m.value (v+m.mean) = m.mass * (unit m).value v := by
  rw [rest_value]
  simp only [unit, rest, Maxwell.value]
  ring

theorem unit_eq_of_temperature {n : Maxwell} (ht : m.temperature = n.temperature) :
    unit m = unit n := by
  unfold unit rest
  simp only [ht]

def translateH (a : Velocity) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume a)

theorem translateH_ae (a : Velocity) (u : H) :
    ∀ᵐ v : Velocity, translateH a u v = u (v+a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume a)

/-- Centering alone preserves the mass. Normalizing to unit mass then
multiplies the conjugated coefficient by the square root of the mass. -/
theorem represents_rest {u : H} (hr : Represents m q g k u) :
    Represents (rest m) q (velocity q m.mean g) k (translateH m.mean u) := by
  filter_upwards [coefficient_velocity q m.mean g k, translateH_ae m.mean u,
    (measurePreserving_add_right (volume : Measure Velocity) m.mean).quasiMeasurePreserving.ae hr]
    with v hc hu hv
  exact hc.trans (hv.trans (by rw [rest_value, hu]))

theorem represents_unit {u : H} (hr : Represents m q g k u) :
    Represents (unit m) q (velocity q m.mean g) k
      ((Real.sqrt m.mass : ℂ) • translateH m.mean u) := by
  filter_upwards [coefficient_velocity q m.mean g k, translateH_ae m.mean u,
    Lp.coeFn_smul (Real.sqrt m.mass : ℂ) (translateH m.mean u),
    (measurePreserving_add_right (volume : Measure Velocity) m.mean).quasiMeasurePreserving.ae hr]
    with v hc hu hs hv
  refine hc.trans (hv.trans ?_)
  rw [unit_value, Real.sqrt_mul m.mass_pos.le, Complex.ofReal_mul, hs, Pi.smul_apply,
    smul_eq_mul, hu]
  ring

/-! ## Transfer of Proposition 2.7 -/

/-- Finite support, injectivity on the original slow subspace, and the
graph conclusion with the original (laboratory) conservation flux. -/
def Recovery (q : ℝ) (K : Finset Wave) (i : E →L[ℝ] Gas) : Prop :=
  (∀ x k, active q (i x) k → k ∈ K) ∧
  Function.Injective (fun x => moments q K (i x)) ∧
  ∃ (D : Fields K →L[ℝ] E) (η : ℝ), 0 < η ∧
    (∀ x, D (moments q K (i x)) = x) ∧
    ∀ (M : Gas) (h : E → Gas) (δ : ℝ),
      (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
        ‖h x - h y‖ ≤ η * ‖x - y‖) → closedLaw q (graphSet M i h δ) K D

theorem recovery_of_centered [FiniteDimensional ℝ E] (hq : 6 < q) (e : E ≃L[ℝ] F)
    (he : ∀ x, j (e x) = velocity q a (i x))
    (hs : ∀ y k, active q (j y) k → k ∈ K)
    (hj : Function.Injective (fun y => moments q K (j y)))
    (hinv : Conservation.CollisionInvariants q) (hb : Conservation.CompanionBound q) :
    Recovery q K i := by
  have inj := injective_of_centered hq e he hj
  obtain ⟨⟨J,hJ⟩,⟨Φ,hΦ⟩⟩ := moment_maps q hq K
  have hji : Function.Injective (J.comp i) := by
    intro x y hxy
    apply inj
    simpa only [ContinuousLinearMap.comp_apply, hJ] using hxy
  obtain ⟨D,hd,hlaw⟩ := fluid_coordinates q K i J Φ hJ hΦ hji
    (Conservation.solution_conserves hq hinv hb K)
  let η := 1 / (2 * (1 + ‖D‖ * ‖J‖))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨?_,inj,D,η,hη,?_,?_⟩
  · intro x k hk
    apply hs (e x) k
    rw [he, active_velocity]
    exact hk
  · intro x
    rw [← hJ]
    exact hd _
  · intro M h δ hh
    apply hlaw M h δ η hη.le hh
    unfold η
    field_simp
    linarith

/-- Fix one temperature before the mass, mean and slow inclusion. The
Mode hypothesis is on the translated coefficients at that temperature.
The set of waves works for every mean velocity at the same mass. -/
theorem recover_centered_modes (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula (unit n) A B)
    (hc : 0 < c) (hd : Grad (unit n) c) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (q γ : ℝ) (i : E →L[ℝ] Gas),
      6 < q → γ ≤ cStar * ρ → Function.Injective i →
      (∀ x k, active q (i x) k →
        Nonempty (Mode (unit m) q ρ γ (inclusion q m.mean i x) k)) →
      Conservation.CollisionInvariants q → Conservation.CompanionBound q → Recovery q K i := by
  obtain ⟨cStar, hstar, h⟩ := ModeEnergy.recover_modes hA hB hg hc hd
  refine ⟨cStar, hstar, ?_⟩
  intro ρ hρ
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K, ?_⟩
  intro m ht _ E _ _ _ q γ i hq hγ hi hm hinv hb
  have hmode (x : E) (k : Wave) (ha : active q (inclusion q m.mean i x) k) :
      Nonempty (Mode (unit n) q ρ γ (inclusion q m.mean i x) k) := by
    rw [← unit_eq_of_temperature ht]
    exact hm _ _ ((active_velocity q m.mean (i x) k).mp ha)
  obtain ⟨hs, hj, _⟩ := hK q γ _ hq hγ (inclusion_injective q m.mean hi) hmode hinv hb
  exact recovery_of_centered (i := i) (a := m.mean) hq (ContinuousLinearEquiv.refl ℝ E)
    (fun _ => rfl) hs hj hinv hb

/-! ## Conjugating an already constructed laboratory mode

For the laboratory generator use Mode m q 1 γ. The collision term is
linear in the background mass. After centering we divide the generator
by that mass and add the purely imaginary correction to transport.
This step takes place within a mode, after any finite-dimensional descent. -/

/-- The Fourier coefficient divided by the centered unit Maxwellian's
square root, expressed in terms of the original conjugated coefficient. -/
def normalizeH (m : Maxwell) : H →ₗ[ℂ] H :=
  (Real.sqrt m.mass : ℂ) • (translateH m.mean).toLinearMap

theorem normalizeH_injective (m : Maxwell) : Function.Injective (normalizeH m) := by
  have hs : (Real.sqrt m.mass : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr m.mass_pos).ne'
  intro x y h
  apply (translateH m.mean).injective
  exact (smul_right_injective _ hs) h

theorem normalizeH_ae (m : Maxwell) (x : H) :
    ∀ᵐ v : Velocity, normalizeH m x v = ↑(Real.sqrt m.mass) * x (v+m.mean) := by
  filter_upwards [translateH_ae m.mean x,
    Lp.coeFn_smul (Real.sqrt m.mass : ℂ) (translateH m.mean x)] with v hv hs
  change ((Real.sqrt m.mass : ℂ) • translateH m.mean x : H) v = _
  rw [hs, Pi.smul_apply, smul_eq_mul, hv]

def relativeShift (m : Maxwell) (φ : Velocity → ℂ) (v : Velocity) : ℂ :=
  m.mass * φ (v + m.mean)

theorem normalize_relative {x : H} {φ : Velocity → ℂ} (hx : Relative m x φ) :
    Relative (unit m) (normalizeH m x) (relativeShift m φ) := by
  refine ⟨measurable_const.mul (hx.1.comp (measurable_id.add_const m.mean)), ?_⟩
  filter_upwards [normalizeH_ae m x,
    (measurePreserving_add_right (volume : Measure Velocity) m.mean).quasiMeasurePreserving.ae hx.2]
    with v he hv
  have hs : (Real.sqrt m.mass : ℂ)^2 = m.mass := by
    exact_mod_cast Real.sq_sqrt m.mass_pos.le
  rw [he, hv, unit_value, Real.sqrt_mul m.mass_pos.le, Complex.ofReal_mul, relativeShift]
  rw [← hs]
  ring

def movePartner (a : Velocity) : (Velocity × Direction) ≃ᵐ (Velocity × Direction) :=
  (MeasurableEquiv.addRight a).prodCongr (MeasurableEquiv.refl Direction)

theorem partner_preserves (a : Velocity) : MeasurePreserving (movePartner a)
    (volume.prod uniformSphere) (volume.prod uniformSphere) := by
  let : IsProbabilityMeasure uniformSphere := sphere_probability
  exact (measurePreserving_add_right volume a).prod (MeasurePreserving.id _)

theorem kernel_shift (m : Maxwell) (φ : Velocity → ℂ) (v : Velocity) :
    kernel (unit m) (relativeShift m φ) v =
      kernel m φ (v+m.mean) ∘ movePartner m.mean := by
  funext p
  rcases p with ⟨w,σ⟩
  have hc : ModeEnergy.center (v+m.mean) (w+m.mean) = ModeEnergy.center v w + m.mean := by
    unfold ModeEnergy.center
    module
  have hd : offset (v+m.mean) (w+m.mean) σ = offset v w σ := by
    simp [offset]
  change kernel (unit m) (relativeShift m φ) v (w,σ) =
    kernel m φ (v+m.mean) (w+m.mean,σ)
  simp only [kernel, relativeShift, hc, hd, add_sub_add_right_eq_sub, unit_value,
    add_right_comm (ModeEnergy.center v w) m.mean, add_sub_right_comm (ModeEnergy.center v w) m.mean]
  push_cast
  ring

theorem normalize_collision {x y : H} (hy : LinearCollision m x y) :
    LinearCollision (unit m) (normalizeH m x) ((m.mass : ℂ)⁻¹ • normalizeH m y) := by
  obtain ⟨φ,hx,hφ⟩ := hy
  refine ⟨relativeShift m φ, normalize_relative hx, ?_⟩
  have htrans := measurePreserving_add_right (volume : Measure Velocity) m.mean
  filter_upwards [htrans.quasiMeasurePreserving.ae hφ,
    normalizeH_ae m y, Lp.coeFn_smul (m.mass : ℂ)⁻¹ (normalizeH m y)] with v hv he hs
  rw [kernel_shift]
  have hmp := partner_preserves m.mean
  refine ⟨hmp.integrable_comp_of_integrable hv.1, ?_⟩
  simp only [Function.comp_apply]
  rw [hmp.integral_comp (movePartner m.mean).measurableEmbedding, hs, Pi.smul_apply,
    smul_eq_mul, he, hv.2, unit_value, Real.sqrt_mul m.mass_pos.le, Complex.ofReal_mul]
  have hmass : (m.mass : ℂ) ≠ 0 := by exact_mod_cast m.mass_pos.ne'
  have hsqrt : (Real.sqrt m.mass : ℂ)^2 = m.mass := by exact_mod_cast Real.sq_sqrt m.mass_pos.le
  field_simp
  rw [← hsqrt]

/-- The scalar shift has zero real part. -/
def phase (ℓ a : Velocity) : ℂ := Complex.I * ↑(inner ℝ ℓ a)

theorem phase_re (ℓ a : Velocity) : (phase ℓ a).re = 0 := by simp [phase]

theorem normalize_transport {x y : H} (m : Maxwell) {ℓ : Velocity} (hy : Transport ℓ x y) :
    Transport (m.mass⁻¹ • ℓ) (normalizeH m x)
      ((m.mass : ℂ)⁻¹ • (normalizeH m y - phase ℓ m.mean • normalizeH m x)) := by
  filter_upwards [normalizeH_ae m x, normalizeH_ae m y,
    (measurePreserving_add_right (volume : Measure Velocity) m.mean).quasiMeasurePreserving.ae hy,
    Lp.coeFn_smul (phase ℓ m.mean) (normalizeH m x),
    Lp.coeFn_sub (normalizeH m y) (phase ℓ m.mean • normalizeH m x),
    Lp.coeFn_smul (m.mass : ℂ)⁻¹ (normalizeH m y - phase ℓ m.mean • normalizeH m x)]
    with v hx he hv hs hd ht
  rw [ht, Pi.smul_apply, hd, Pi.sub_apply, hs, Pi.smul_apply, hx, he, hv, phase,
    real_inner_smul_left, inner_add_right]
  simp only [smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

section Generator

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Conjugate, remove the frame drift and rescale time by the mass. -/
def generator (m : Maxwell) (ℓ : Velocity) (e : V ≃ₗ[ℂ] W)
    (A : Module.End ℂ V) : Module.End ℂ W :=
  (m.mass : ℂ)⁻¹ • (e.conj A + phase ℓ m.mean • (1 : Module.End ℂ W))

theorem generator_apply (m : Maxwell) (ℓ : Velocity) (e : V ≃ₗ[ℂ] W)
    (A : Module.End ℂ V) (x : V) :
    generator m ℓ e A (e x) =
      (m.mass : ℂ)⁻¹ • (e (A x) + phase ℓ m.mean • e x) := by
  simp [generator, LinearEquiv.conj_apply_apply]

theorem generator_slow (m : Maxwell) (ℓ : Velocity) (e : V ≃ₗ[ℂ] W)
    {A : Module.End ℂ V} (h : ∀ z : ℂ, A.HasEigenvalue z → -z.re < γ / ρ)
    (z : ℂ) (hz : (generator m ℓ e A).HasEigenvalue z) :
    -z.re < γ / (m.mass * ρ) := by
  obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
  obtain ⟨x,rfl⟩ := e.surjective y
  have hν : (m.mass : ℂ) ≠ 0 := by exact_mod_cast m.mass_pos.ne'
  have hxy := hy.apply_eq_smul
  rw [generator_apply] at hxy
  have h' := congrArg (fun w : W => (m.mass : ℂ) • w) hxy
  rw [smul_inv_smul₀ hν, smul_smul] at h'
  have heig : A.HasEigenvalue ((m.mass : ℂ) * z - phase ℓ m.mean) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply e.injective
      rw [map_smul, sub_smul]
      exact eq_sub_of_add_eq h'
    · intro hx
      exact hy.2 (by rw [hx, map_zero])
  have hh := h _ heig
  rw [Complex.sub_re, phase_re, sub_zero, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hh
  rw [mul_comm m.mass, ← div_div]
  apply (lt_div_iff₀ m.mass_pos).mpr
  linarith only [hh]

end Generator

/-- Transport the whole invariant space, its generator and the represented
initial coefficient. The spectral shift is purely imaginary before division
by the mass. -/
def normalizeMode (D : Mode m q ρ γ g k) :
    Mode (unit m) q (m.mass * ρ) γ (velocity q m.mean g) k := by
  let W := D.space.map (normalizeH m)
  let e : D.space ≃ₗ[ℂ] W :=
    Submodule.equivMapOfInjective (normalizeH m) (normalizeH_injective m) D.space
  let : FiniteDimensional ℂ D.space := D.finite
  refine { space := W
           finite := FiniteDimensional.of_surjective e.toLinearMap e.surjective
           A := generator m (wave k ρ) e D.A
           graph := ?_
           slow := generator_slow m (wave k ρ) e D.slow
           initial := e D.initial
           represents := represents_unit D.represents }
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨L,T,hL,hT,hA⟩ := D.graph x
  have hw : wave k (m.mass * ρ) = m.mass⁻¹ • wave k ρ := by
    rw [wave, wave, mul_inv, smul_smul]
  rw [hw]
  refine ⟨_, _, normalize_collision hL, normalize_transport m hT, ?_⟩
  rw [generator_apply]
  change (m.mass : ℂ)⁻¹ • (normalizeH m (D.A x).val + phase (wave k ρ) m.mean •
    normalizeH m x.val) = _
  rw [hA, map_sub, ← smul_sub]
  congr 1
  abel

theorem normalize_physical (D : Mode m q 1 γ g k) :
    Nonempty (Mode (unit m) q m.mass γ (velocity q m.mean g) k) := by
  simpa only [mul_one] using (show Nonempty (Mode (unit m) q (m.mass * 1) γ
    (velocity q m.mean g) k) from ⟨normalizeMode D⟩)

/-- Proposition 2.7 for a laboratory Maxwellian with arbitrary mass and
mean, starting directly with the unscaled physical modes. The one Grad
formula and gap are required only at the common temperature, unit mass
and zero mean. -/
theorem recover_modes (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula (unit n) A B)
    (hc : 0 < c) (hd : Grad (unit n) c) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (q γ : ℝ) (i : E →L[ℝ] Gas),
      6 < q → γ ≤ cStar * ρ → Function.Injective i →
      (∀ x k, active q (i x) k → Nonempty (Mode m q 1 γ (i x) k)) →
      Conservation.CollisionInvariants q → Conservation.CompanionBound q → Recovery q K i := by
  obtain ⟨cStar,hstar,h⟩ := recover_centered_modes n hA hB hg hc hd
  refine ⟨cStar,hstar,?_⟩
  intro ρ hρ
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro m ht hmass E _ _ _ q γ i hq hγ hi hm
  apply hK m ht hmass q γ i hq hγ hi
  intro x k hx
  obtain ⟨D⟩ := hm x k hx
  rw [← hmass]
  exact normalize_physical D

end ExactFluid.Centered
end
