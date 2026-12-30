-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedForms

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The macroscopic frequency comparison from finite dimensionality. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


abbrev Coeff := ℝ × (Fin 3 → ℝ) × ℝ
abbrev Yv := Lp ℝ 2 (volume : Measure Velocity)

variable {m : Maxwell} {K : Kernel m}

def polynomial (m : Maxwell) (a : Coeff) (v : Velocity) :=
  a.1 + (∑ i : Fin 3, (v - m.mean) i * a.2.1 i) +
    (‖v - m.mean‖^2 / m.temperature - 3) * a.2.2

@[fun_prop] theorem polynomial_meas (m : Maxwell) (a : Coeff) : Measurable (polynomial m a) := by
  unfold polynomial
  fun_prop

theorem polynomial_bound (m : Maxwell) (a : Coeff) :
    ∃ D ≥ (0:ℝ), ∀ v, |polynomial m a v| ≤ D*(1+‖v‖^2) := by
  have ht := m.temp_pos
  refine ⟨|a.1| + (∑ i, |a.2.1 i| * velCoeff m) + |a.2.2| * enCoeff m,
    by unfold velCoeff enCoeff; positivity,fun v => ?_⟩
  unfold polynomial
  rw [add_mul, add_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (vel_test m i v) (abs_nonneg _)
  · rw [abs_mul, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (en_test m v) (abs_nonneg _)

theorem nu_upper (m : Maxwell) : ∃ C ≥ (0:ℝ), ∀ v, nu m v ≤ C*(1+‖v‖^2) := by
  obtain ⟨a,hm⟩ := maxwell_weighted m (q := 7) (by norm_num)
  have h0 := hm.loss (by norm_num) 0
  simp only [zero_sub,norm_neg] at h0
  let k := fun w => m.value w + ‖w‖ * m.value w
  have hk : Integrable k := (hm.mass (by norm_num)).add h0
  refine ⟨∫ w, k w, integral_nonneg (fun w => by
    have hw := m.value_pos w; unfold k; positivity), fun v => ?_⟩
  rw [← integral_mul_const]
  refine integral_mono (hm.loss (by norm_num) v) (hk.mul_const _) ?_
  intro w
  unfold k
  have hw := m.value_pos w
  refine (mul_le_mul_of_nonneg_right (norm_sub_le v w) hw.le).trans ?_
  have h : ‖v‖ ≤ 1 + ‖v‖^2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
  linarith only [mul_le_mul_of_nonneg_right h hw.le,
    mul_nonneg (mul_nonneg (norm_nonneg w) hw.le) (sq_nonneg ‖v‖)]

def mode (m : Maxwell) (a : Coeff) (v : Velocity) :=
  Real.sqrt (m.value v) * polynomial m a v

theorem mode_mem (m : Maxwell) (a : Coeff) {k : Profile} (hk : Measurable k)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v, k v^2 ≤ C*(1+‖v‖^2)) :
    MemLp (fun v => k v * mode m a v) 2 (volume : Measure Velocity) := by
  obtain ⟨D,hD,hp⟩ := polynomial_bound m a
  obtain ⟨B,_,hb⟩ := maxwell_weighted m (q := 10) (by norm_num)
  have hmk : Measurable (fun v => k v * mode m a v) :=
    hk.mul ((measurable_maxwell _).sqrt.mul (polynomial_meas _ _))
  apply (memLp_two_iff_integrable_sq hmk.aestronglyMeasurable).mpr
  refine (vel_int.const_mul (C*D^2*B)).mono' (hmk.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hb] with v hv
  have hm := m.value_pos v
  have hu : 0 < 1+‖v‖^2 := by positivity
  rw [abs_of_pos hm, poly_eq, show (10:ℝ)/2 = (5:ℕ) by norm_num, Real.rpow_natCast] at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_:ℝ)), mode, mul_pow, mul_pow,
    Real.sq_sqrt hm.le, poly_eq, show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hp v) 2
  rw [sq_abs] at hh
  have h₁ := mul_le_mul (h v) (mul_le_mul_of_nonneg_left hh hm.le)
    (mul_nonneg hm.le (sq_nonneg _)) (mul_nonneg hC hu.le)
  apply h₁.trans
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hu)]
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C*D^2)]

def modeMap (m : Maxwell) (k : Profile)
    (h : ∀ a, MemLp (fun v => k v * mode m a v) 2 (volume : Measure Velocity)) :
    Coeff →ₗ[ℝ] Yv where
  toFun a := (h a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((h a).toLp _) ((h b).toLp _),
      (h (a+b)).coeFn_toLp, (h a).coeFn_toLp, (h b).coeFn_toLp] with v h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
    simp only [mode, polynomial, Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.sum_univ_three]
    ring
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c ((h a).toLp _), (h (c • a)).coeFn_toLp, (h a).coeFn_toLp]
      with v h₁ h₂ h₃
    rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃]
    simp only [mode, polynomial, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three]
    ring

theorem map_comparison (P Q : Coeff →ₗ[ℝ] Yv)
    (h : ∀ a b, P a = P b → Q a = Q b) :
    ∃ C > (0:ℝ), ∀ a, ‖Q a‖^2 ≤ C * ‖P a‖^2 := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  let L : LinearMap.range P →L[ℝ] Yv :=
    ⟨Q.comp s, (Q.comp s).continuous_of_finiteDimensional⟩
  refine ⟨‖L‖^2+1,by positivity,fun a => ?_⟩
  have he : L (P.rangeRestrict a) = Q a := by
    apply h
    exact congrArg Subtype.val (DFunLike.congr_fun hs (P.rangeRestrict a))
  have hle := L.le_opNorm (P.rangeRestrict a)
  rw [he] at hle
  change ‖Q a‖ ≤ ‖L‖ * ‖P a‖ at hle
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

theorem mode_mem₀ (m : Maxwell) (a : Coeff) :
    MemLp (fun v => 1 * mode m a v) 2 (volume : Measure Velocity) :=
  mode_mem m a measurable_const zero_le_one (fun v => by simp)

theorem mode_memν (m : Maxwell) (a : Coeff) :
    MemLp (fun v => Real.sqrt (nu m v) * mode m a v) 2 (volume : Measure Velocity) := by
  obtain ⟨C,hC,h⟩ := nu_upper m
  exact mode_mem m a (measurable_nu _).sqrt hC (fun v => by
    rw [Real.sq_sqrt ((frequency m).nu_pos v).le]
    exact h v)

theorem mode_norm (m : Maxwell) (k : Profile)
    (h : ∀ a, MemLp (fun v => k v * mode m a v) 2 (volume : Measure Velocity)) (a : Coeff) :
    ‖modeMap m k h a‖^2 = ∫ v, (k v * mode m a v)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(h a).coeFn_toLp] with v hv
  change (modeMap m k h a) v = _ at hv
  rw [Real.inner_apply, hv, sq]

theorem mode_comparison (m : Maxwell) :
    ∃ C > (0:ℝ), ∀ a : Coeff,
      (∫ v, nu m v * (mode m a v)^2) ≤ C * (∫ v, (mode m a v)^2) := by
  let P := modeMap m (fun _ => 1) (mode_mem₀ m)
  let Q := modeMap m (fun v => Real.sqrt (nu m v)) (mode_memν m)
  have he (a b : Coeff) (hab : P a = P b) : Q a = Q b := by
    apply Lp.ext
    filter_upwards [(mode_mem₀ m a).coeFn_toLp, (mode_mem₀ m b).coeFn_toLp,
      (mode_memν m a).coeFn_toLp, (mode_memν m b).coeFn_toLp] with v ha hb ha' hb'
    change P a v = 1 * mode m a v at ha
    change P b v = 1 * mode m b v at hb
    change Q a v = Real.sqrt (nu m v) * mode m a v at ha'
    change Q b v = Real.sqrt (nu m v) * mode m b v at hb'
    rw [hab, hb, one_mul, one_mul] at ha
    rw [ha', hb', ha]
  obtain ⟨C,hC,h⟩ := map_comparison P Q he
  refine ⟨C,hC,fun a => ?_⟩
  simpa only [P, Q, mode_norm, one_mul, mul_pow, Real.sq_sqrt ((frequency m).nu_pos _).le]
    using h a

def coordinates (m : Maxwell) (f : Profile) : Coeff :=
  let g := fun w => gaussian m w * f w
  ((∫ w, g w) / m.mass,
    fun i => (∫ w, (w-m.mean) i * g w) / m.temperature / m.mass,
    (∫ w, (‖w-m.mean‖^2 / m.temperature - 3) * g w) / 6 / m.mass)

theorem projected_mode (m : Maxwell) (f : Profile) :
    ∀ v, (1/poly 2 v) * macroX m f v = mode m (coordinates m f) v := by
  let g := fun w => gaussian m w * f w
  let A := ∫ w, g w
  let B := fun i : Fin 3 => ∫ w, (w-m.mean) i * g w
  let D := ∫ w, (‖w-m.mean‖^2 / m.temperature - 3) * g w
  intro v
  change (1/poly 2 v) * macroX m f v = mode m (A / m.mass, fun i => B i / m.temperature / m.mass, D / 6 / m.mass) v
  have he : (1/poly 2 v) * (Xweight m v * (m.value v / m.mass)) =
      Real.sqrt (m.value v) / m.mass := by
    have hp := Real.sqrt_pos.mpr (m.value_pos v)
    have hm := m.mass_pos
    have hv : 0 < 1 + ‖v‖^2 := by positivity
    rw [Xweight, poly_eq, show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one]
    field_simp
    nlinarith only [Real.sq_sqrt (m.value_pos v).le]
  unfold macroX localP
  rw [← mul_assoc (Xweight _ _), ← mul_assoc, he]
  simp only [mode, polynomial, Fin.sum_univ_three, A,B,D,g]
  ring

theorem macro_control (m : Maxwell) : ∃ C > (0:ℝ), ∀ f : Profile,
    Integrable (collisionEnergy m (macroX m f)) ∧
    (∫ v, collisionEnergy m (macroX m f) v) ≤ C * macroEnergy m f := by
  obtain ⟨C,hC,h⟩ := mode_comparison m
  refine ⟨C,hC,fun f => ?_⟩
  let a := coordinates m f
  have ha : ∀ v, (1/poly 2 v)*macroX m f v = mode m a v := projected_mode m f
  have hp : macroEnergy m f = ∫ v, mode m a v ^ 2 := by
    unfold macroEnergy
    simp only [← ha, mul_pow]
  have he : collisionEnergy m (macroX m f) = fun v => nu m v * mode m a v ^ 2 := by
    funext v
    rw [collisionEnergy, ← ha, mul_pow, mul_left_comm]
  rw [he, hp]
  refine ⟨?_, h a⟩
  exact (mode_memν m a).integrable_sq.congr (ae_of_all _ fun v => by
    simp only [mul_pow, Real.sq_sqrt ((frequency m).nu_pos _).le])

theorem micro_int {f : Profile} (hf : Measurable f) (hi : Integrable (collisionEnergy m f))
    (hp : Integrable (collisionEnergy m (macroX m f))) :
    Integrable (collisionEnergy m (f - macroX m f)) := by
  have hm : Measurable (macroX m f) := by
    unfold macroX localP
    fun_prop
  have hm' : Measurable (collisionEnergy m (f - macroX m f)) :=
    (((measurable_const.div (measurable_poly 2)).pow_const 2).mul
      ((measurable_nu m).mul ((hf.sub hm).pow_const 2)))
  refine ((hi.add hp).const_mul 2).mono' hm'.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (collisionEnergy_nonneg _ _ _)]
  simp only [collisionEnergy, Pi.add_apply, Pi.sub_apply]
  linarith only [mul_nonneg
    (mul_nonneg (sq_nonneg (1/poly 2 v)) ((frequency m).nu_pos v).le)
    (sq_nonneg (f v + macroX m f v))]

/-- The static Grad gap (Lemma Grad(ii)), written for the supplied
K₁ row. Orthogonality identifies the contribution of the subtracted
projection with `macroEnergy`. This is the only form input. -/
structure MicroscopicGap (K : Kernel m) where
  c : ℝ
  pos : 0 < c
  bound : ∀ f : Profile, Measurable f → (∃ A, ∀ v, |f v| ≤ A) →
    Integrable (collisionEnergy m f) →
    c * (∫ v, collisionEnergy m (f - macroX m f) v) ≤
      (∫ v, collisionEnergy m f v) - (∫ v, gainEnergy K f v) - macroEnergy m f

/-- The projection inherits the required weighted bound. -/
def MicroscopicGap.grad (H : MicroscopicGap K) : Grad K := by
  let C := (macro_control m).choose
  have hc := (macro_control m).choose_spec
  refine ⟨H.c,C,macroEnergy m, fun f =>
    integral_nonneg fun v => mul_nonneg (sq_nonneg _) (sq_nonneg _), H.pos,hc.1,?_⟩
  intro f hf hb hi
  exact ⟨(hc.2 f).1, micro_int hf hi (hc.2 f).1, (hc.2 f).2, H.bound f hf hb hi⟩

end
end ExactFluid.DampedCore
