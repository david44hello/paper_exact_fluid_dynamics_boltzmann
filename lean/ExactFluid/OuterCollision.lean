-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Manifold
public import ExactFluid.MemoryPDE

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff

/-! # The companion bilinear estimate on the periodic phase space

This is the periodic counterpart of MemoryPDE.Q and MemoryPDE.J. The
velocity-only inputs, convergence lemmas and representative-independence
argument are shared with that module. Only the spatial variable changes.
The actual frequency divides each stored source. -/

namespace Periodic
open MeasureTheory Filter
open MemoryPDE (Weighted R1 Frequency nu poly poly_pos measurable_poly measurable_nu
  integral_meas sphere_sfinite collision_symm collision_add_left collision_smul_left)

variable {q : ℝ} {m : Maxwell}

def rhs (q : ℝ) (m : Maxwell) (g : Gas) (z : Phase) := nu m z.2 * density q g z

@[fun_prop] theorem measurable_density (q : ℝ) (u : Gas) : Measurable (density q u) :=
  (Lp.stronglyMeasurable u).measurable.div ((measurable_poly q).comp measurable_snd)

theorem weighted_slice {u : Gas} {f : Phase → ℝ} (hf : Measurable f)
    (he : f =ᵐ[volume] density q u) :
    ∀ᵐ x : Box, Weighted q ‖u‖ (fun w => f (x,w)) := by
  have hh : ∀ᵐ z : Phase, |f z| * poly q z.2 ≤ ‖u‖ := by
    filter_upwards [he, Manifold.ae_gas_norm u] with z hz hu
    rw [hz, show density q u z = u z / poly q z.2 from rfl, abs_div,
      abs_of_pos (poly_pos q _), div_mul_cancel₀ _ (poly_pos q _).ne']
    exact hu
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
  exact ⟨hf.comp (measurable_const.prodMk measurable_id), hx⟩

def rawQ (f g : Phase → ℝ) (z : Phase) :=
  collision (fun w => f (z.1, w)) (fun w => g (z.1, w)) z.2

@[fun_prop] theorem measurable_rawQ {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (rawQ f g) := by
  let : SFinite uniformSphere := sphere_sfinite
  have hr (u : Phase → ℝ) (hu : Measurable u) :
      Measurable (fun z : Phase => collisionRate (fun w => u (z.1,w)) z.2) := by
    unfold collisionRate
    apply integral_meas
    unfold Function.uncurry
    fun_prop
  have hgain : Measurable (fun z : Phase =>
      gain (fun w => f (z.1,w)) (fun w => g (z.1,w)) z.2) := by
    unfold gain
    apply Measurable.const_mul
    apply integral_meas
    unfold Function.uncurry
    apply integral_meas
    unfold Function.uncurry
    fun_prop
  exact hgain.sub (((hf.mul (hr g hg)).add (hg.mul (hr f hf))).div_const _)

theorem ae_eq_of_slices {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ᵐ x : Box, ∀ᵐ v : Velocity, f (x,v) = g (x,v)) :
    f =ᵐ[volume] g :=
  (Measure.ae_prod_iff_ae_ae (p := fun z : Phase => f z = g z)
    (measurableSet_eq_fun hf hg)).mpr ha

theorem rawQ_congr (R : R1 q) {u v : Gas} {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] density q u) (he' : g =ᵐ[volume] density q v) :
    rawQ f g =ᵐ[volume] rawQ (density q u) (density q v) := by
  refine ae_eq_of_slices (measurable_rawQ hf hg)
    (measurable_rawQ (measurable_density q u) (measurable_density q v)) ?_
  filter_upwards [weighted_slice hf he, weighted_slice hg he',
    weighted_slice (measurable_density q u) ae_eq_rfl,
    weighted_slice (measurable_density q v) ae_eq_rfl,
    Measure.ae_ae_of_ae_prod he, Measure.ae_ae_of_ae_prod he'] with x hx hy hu hv h₁ h₂
  simp only [rawQ]
  exact R.congr hx hu hy hv h₁ h₂

theorem density_add (q : ℝ) (u v : Gas) :
    density q u + density q v =ᵐ[volume] density q (u + v) := by
  filter_upwards [Lp.coeFn_add u v] with z hz
  simp only [Pi.add_apply, density, hz, add_div]

theorem density_smul (q : ℝ) (c : ℝ) (u : Gas) :
    c • density q u =ᵐ[volume] density q (c • u) := by
  filter_upwards [Lp.coeFn_smul c u] with z hz
  simp only [Pi.smul_apply, smul_eq_mul, density, hz, mul_div_assoc]

theorem rawQ_add (R : R1 q) (u v h : Gas) :
    rawQ (density q (u + v)) (density q h) =ᵐ[volume]
      rawQ (density q u) (density q h) + rawQ (density q v) (density q h) := by
  have hu := measurable_density q u
  have hv := measurable_density q v
  have hh := measurable_density q h
  refine (rawQ_congr R (hu.add hv) hh (density_add q u v) ae_eq_rfl).symm.trans ?_
  refine ae_eq_of_slices (measurable_rawQ (hu.add hv) hh)
    ((measurable_rawQ hu hh).add (measurable_rawQ hv hh)) ?_
  filter_upwards [weighted_slice hu ae_eq_rfl, weighted_slice hv ae_eq_rfl,
    weighted_slice hh ae_eq_rfl] with x hx hy hz
  filter_upwards [R.bound hx hz, R.bound hy hz] with w hw hw'
  exact collision_add_left hw.1 hw'.1

theorem rawQ_smul (R : R1 q) (c : ℝ) (u h : Gas) :
    rawQ (density q (c • u)) (density q h) =ᵐ[volume]
      c • rawQ (density q u) (density q h) := by
  refine (rawQ_congr R (measurable_const.smul (measurable_density q u))
    (measurable_density q h) (density_smul q c u) ae_eq_rfl).symm.trans ?_
  filter_upwards with z
  exact collision_smul_left (fun w => density q u (z.1, w))
    (fun w => density q h (z.1, w)) z.2 c

def starred (q : ℝ) (m : Maxwell) (f : Phase → ℝ) (z : Phase) : ℝ :=
  f z * poly q z.2 / nu m z.2

@[fun_prop] theorem measurable_starred {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (starred q m f) := by
  unfold starred
  fun_prop

variable (R : R1 q) (F : Frequency m)

include R F in
theorem starred_bound (u v : Gas) :
    ∀ᵐ z : Phase, ‖starred q m (rawQ (density q u) (density q v)) z‖ ≤
      R.C / F.c * ‖u‖ * ‖v‖ := by
  have hm := measurable_starred (q := q) (m := m)
    (measurable_rawQ (measurable_density q u) (measurable_density q v))
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    ‖starred q m (rawQ (density q u) (density q v)) z‖ ≤ R.C / F.c * ‖u‖ * ‖v‖)
    (measurableSet_le hm.norm measurable_const)).mpr ?_
  filter_upwards [weighted_slice (measurable_density q u) ae_eq_rfl,
    weighted_slice (measurable_density q v) ae_eq_rfl] with x hx hy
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

def Qfield (u v : Gas) : Gas :=
  (memLp_top_of_bound (measurable_starred (measurable_rawQ (measurable_density q u)
    (measurable_density q v))).aestronglyMeasurable _ (starred_bound R F u v)).toLp _

theorem Qfield_eq (u v : Gas) :
    ⇑(Qfield R F u v) =ᵐ[volume] starred q m (rawQ (density q u) (density q v)) :=
  MemLp.coeFn_toLp _

theorem Qfield_add (u v h : Gas) :
    Qfield R F (u + v) h = Qfield R F u h + Qfield R F v h := by
  apply Lp.ext
  filter_upwards [Qfield_eq R F (u + v) h, Qfield_eq R F u h, Qfield_eq R F v h,
    Lp.coeFn_add (Qfield R F u h) (Qfield R F v h), rawQ_add R u v h] with z ha hu hv hs he
  simp only [hs, Pi.add_apply, ha, hu, hv, starred, he, add_mul, add_div]

theorem Qfield_smul (c : ℝ) (u h : Gas) :
    Qfield R F (c • u) h = c • Qfield R F u h := by
  apply Lp.ext
  filter_upwards [Qfield_eq R F (c • u) h, Qfield_eq R F u h,
    Lp.coeFn_smul c (Qfield R F u h), rawQ_smul R c u h] with z ha hu hs he
  simp only [hs, Pi.smul_apply, smul_eq_mul, ha, hu, starred, he, mul_assoc, mul_div_assoc]

theorem Qfield_symm (u v : Gas) : Qfield R F u v = Qfield R F v u := by
  apply Lp.ext
  filter_upwards [Qfield_eq R F u v, Qfield_eq R F v u] with z hu hv
  rw [hu, hv]
  unfold starred rawQ
  rw [collision_symm (fun w => density q u (z.1, w))]

theorem Qfield_bound (u v : Gas) : ‖Qfield R F u v‖ ≤ R.C / F.c * ‖u‖ * ‖v‖ := by
  apply Lp.norm_le_of_ae_bound_top
  · exact mul_nonneg (mul_nonneg (div_nonneg R.pos.le F.pos.le) (norm_nonneg _)) (norm_nonneg _)
  filter_upwards [Qfield_eq R F u v, starred_bound R F u v] with z hz hb
  exact hz.symm ▸ hb

theorem bounded_bilinear :
    IsBoundedBilinearMap ℝ (fun p : Gas × Gas => Qfield R F p.1 p.2) where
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
def Q : Gas →L[ℝ] Gas →L[ℝ] Gas := (bounded_bilinear R F).toContinuousLinearMap

/-- Collision formula for arbitrary measurable representatives. -/
theorem Q_formula {u v : Gas} {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] density q u) (he' : g =ᵐ[volume] density q v) :
    rhs q m (Q R F u v) =ᵐ[volume] rawQ f g := by
  filter_upwards [Qfield_eq R F u v, rawQ_congr R hf hg he he'] with z hz hz'
  change nu m z.2 * (Qfield R F u v z / poly q z.2) = rawQ f g z
  rw [hz', hz, starred, ← mul_div_assoc, mul_div_cancel₀ _ (F.nu_pos _).ne',
    mul_div_cancel_right₀ _ (poly_pos q _).ne']

include F in
/-- Natural inclusion, which divides the stored state by the collision frequency. -/
theorem J_bound (u : Gas) : ∀ᵐ z : Phase, ‖u z / nu m z.2‖ ≤ F.c⁻¹ * ‖u‖ := by
  filter_upwards [Manifold.ae_gas_norm u] with z hz
  rw [norm_div, Real.norm_eq_abs (nu _ _), abs_of_pos (F.nu_pos _), inv_mul_eq_div]
  exact div_le_div₀ (norm_nonneg _) hz F.pos (F.min_rate _)

def Jfield (u : Gas) : Gas :=
  (memLp_top_of_bound ((Lp.stronglyMeasurable u).measurable.div
    ((measurable_nu m).comp measurable_snd)).aestronglyMeasurable _ (J_bound F u)).toLp _

theorem Jfield_eq (u : Gas) : ⇑(Jfield F u) =ᵐ[volume] fun z => u z / nu m z.2 :=
  MemLp.coeFn_toLp _

def Jlin : Gas →ₗ[ℝ] Gas where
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

theorem Jfield_bound (u : Gas) : ‖Jfield F u‖ ≤ F.c⁻¹ * ‖u‖ := by
  apply Lp.norm_le_of_ae_bound_top (mul_nonneg (inv_nonneg.mpr F.pos.le) (norm_nonneg _))
  filter_upwards [Jfield_eq F u, J_bound F u] with z hz hb
  rwa [hz]

def J : Gas →L[ℝ] Gas :=
  (Jlin F).mkContinuous F.c⁻¹ (Jfield_bound F)

theorem J_formula (q : ℝ) (u : Gas) :
    rhs q m (J F u) =ᵐ[volume] density q u := by
  filter_upwards [Jfield_eq F u] with z hz
  change nu m z.2 * (Jfield F u z / poly q z.2) = u z / poly q z.2
  rw [hz, ← mul_div_assoc, mul_div_cancel₀ _ (F.nu_pos _).ne']

theorem Q_norm : ‖Q R F‖ ≤ R.C / F.c :=
  (Q R F).opNorm_le_bound₂ (div_nonneg R.pos.le F.pos.le) (Qfield_bound R F)

theorem J_norm : ‖J F‖ ≤ F.c⁻¹ :=
  (J F).opNorm_le_bound (inv_nonneg.mpr F.pos.le) (Jfield_bound F)

end Periodic

end ExactFluid.OuterCutoff
end
