-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.VelocityRowsKernel
public import ExactFluid.ModeEnergy
public import ExactFluid.MaxwellResidualFormula

/-! Version 1.00. Match the five centered velocity moments with the Hilbert projection. -/
@[expose] public section
noncomputable section
namespace ExactFluid.VelocityRows
open MeasureTheory Set Filter Topology MemoryPDE DampedCore
open scoped ENNReal RealInnerProductSpace

variable {m : Maxwell} {D : ℝ} {f : Profile}

open MaxwellResidual MatchedMaxwell

/-! A spatially constant lift lets us use the existing differentiated
Maxwellian moment identity. All subsequent comparisons are in velocity. -/

def momentsV (g : Profile) : Vec := fun j => ∫ w, invariantTest w j * g w

private theorem lift_density {g : Profile} (h : Weighted 7 D g) :
    ∃ U : Gas, ∀ᵐ z : Phase, density 7 U z = g z.2 := by
  let F := fun z : Phase => g z.2 * poly 7 z.2
  have hF : MemLp F ∞ volume := by
    apply memLp_top_of_bound
      (((h.1.comp measurable_snd).mul ((measurable_poly 7).comp measurable_snd)).aestronglyMeasurable) D
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Box))
      (ν := (volume : Measure Velocity))).ae h.2] with z hz
    change ‖g z.2 * poly 7 z.2‖ ≤ D
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)]
    exact hz
  refine ⟨hF.toLp _, ?_⟩
  filter_upwards [hF.coeFn_toLp] with z hz
  rw [density, hz]
  exact mul_div_cancel_right₀ _ (poly_pos 7 _).ne'

private theorem totals_lift {g : Profile} {U : Gas} (h : ∀ᵐ z : Phase, density 7 U z = g z.2) :
    totals 7 U = momentsV g := by
  let _ : IsProbabilityMeasure (volume : Measure Box) := by
    constructor
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure (AddCircle (1:ℝ))))) univ = 1
    simp [Measure.pi_univ, AddCircle.measure_univ]
  funext j
  unfold totals momentsV
  refine (integral_congr_ae (h.mono fun z hz => congrArg (invariantTest z.2 j * ·) hz)).trans ?_
  rw [Measure.volume_eq_prod, integral_fun_snd (fun w => invariantTest w j * g w),
    probReal_univ, one_smul]

private theorem raw_velocity {g : Profile} (h : Weighted 7 D g) (i : Fin 3) :
    Integrable (fun w => w i * g w) := by
  simpa using h.velocity (by norm_num) 0 i

private theorem momentum (m : Maxwell) {g : Profile} (h : Weighted 7 D g) (i : Fin 3) :
    (∫ w, (w-m.mean) i * g w) = m.mass * meanVariation m (momentsV g) i := by
  have hi : (fun w => (w-m.mean) i * g w) = fun w => w i * g w - m.mean i * g w := by
    funext w
    rw [PiLp.sub_apply, sub_mul]
  rw [hi, integral_sub (raw_velocity h i) ((h.mass (by norm_num)).const_mul _), integral_const_mul]
  change _ = m.mass * ((_ - _) / m.mass)
  rw [mul_div_cancel₀ _ m.mass_pos.ne']
  fin_cases i <;> simp [momentsV, invariantTest]

private theorem energy (m : Maxwell) {g : Profile} (h : Weighted 7 D g) :
    (∫ w, (‖w - m.mean‖^2 / m.temperature - 3) * g w) =
      3 * m.mass * tempVariation m (momentsV g) / m.temperature := by
  have hi : Integrable (fun w => ‖w‖^2 * g w) := by
    apply h.integrable_mul (by norm_num) (by fun_prop) zero_le_one
    intro w
    rw [abs_of_nonneg (sq_nonneg _), one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have hm := h.mass (by norm_num)
  let b := fun (i : Fin 3) (w : Velocity) => m.mean i * (w i * g w)
  have hb (i) : Integrable (b i) := (raw_velocity h i).const_mul _
  have hs : Integrable (fun w => ∑ i, b i w) := integrable_finsetSum _ (fun i _ => hb i)
  have he (w : Velocity) : (‖w - m.mean‖^2 / m.temperature - 3) * g w =
      ((‖w‖^2 * g w - 2 * ∑ i, b i w) + ‖m.mean‖^2 * g w) / m.temperature - 3 * g w := by
    rw [norm_sub_sq_real]
    simp [b, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hu : Integrable (fun w => ‖w‖^2 * g w - 2 * ∑ i, b i w) :=
    hi.sub (hs.const_mul 2)
  have hv : Integrable (fun w => (‖w‖^2 * g w - 2 * ∑ i, b i w) + ‖m.mean‖^2 * g w) :=
    hu.add (hm.const_mul (‖m.mean‖^2))
  simp_rw [he]
  rw [integral_sub (hv.div_const _) (hm.const_mul _), integral_div,
    integral_add hu (hm.const_mul _), integral_sub hi (hs.const_mul _),
    integral_const_mul, integral_finsetSum _ (fun i _ => hb i)]
  have hn : ‖m.mean‖ ^ 2 = (m.mean 0)^2 + (m.mean 1)^2 + (m.mean 2)^2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [sq]
  simp [b, integral_const_mul, tempVariation, meanVariation, momentsV, invariantTest,
    hn, PiLp.inner_apply, Fin.sum_univ_three]
  have := m.mass_pos
  have := m.temp_pos
  field_simp
  ring

theorem localP_moments (m : Maxwell) {g : Profile} (h : Weighted 7 D g) :
    momentsV (localP m g) = momentsV g := by
  obtain ⟨U,hU⟩ := lift_density h
  obtain ⟨M,hM,_⟩ := maxwell_realization m (q := 7) (by norm_num)
  have hq : (6:ℝ) < 7 := by norm_num
  have hp : ∀ᵐ z : Phase, density 7 (MaxwellResidual.projection hq m M U) z =
      localP m g z.2 := by
    filter_upwards [projection_density hq hM U] with z hz
    have hmass : momentsV g 0 = ∫ w, g w := by simp [momentsV, invariantTest]
    rw [hz, totals_lift hU, localP, energy m h]
    simp_rw [momentum m h]
    rw [← hmass]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    have := m.mass_pos
    have ht := m.temp_pos
    field_simp
    ring
  rw [← totals_lift hp, ← totals_lift hU]
  simpa only [momentMap_apply] using projection_moments hq hM U

open ModeEnergy (H)

/-- Every centered quadratic of the five-mode form is a linear combination
of the uncentered collision invariants. -/
private theorem polynomial_span (m : Maxwell) (a : Coeff) :
    ∃ b : Fin 5 → ℝ, ∀ v, polynomial m a v = ∑ j, b j * invariantTest v j := by
  let t := a.2.2 / m.temperature
  let c := a.1 - ∑ i, m.mean i * a.2.1 i
  let r := fun i => a.2.1 i - 2 * m.mean i * t
  refine ⟨![c + ‖m.mean‖^2*t - 3*a.2.2, r 0, r 1, r 2, t], fun v => ?_⟩
  simp [polynomial, c, r, t, invariantTest, norm_sub_sq_real, PiLp.inner_apply,
    Fin.sum_univ_succ]
  ring

private theorem mode_in_span (m : Maxwell) (a : Coeff) :
    ∃ y : H, y ∈ ModeEnergy.macroSpace m ∧ ∀ᵐ v, y v = (mode m a v : ℂ) := by
  obtain ⟨b,hb⟩ := polynomial_span m a
  let z := fun j => (b j : ℂ) • ModeEnergy.row m j
  refine ⟨∑ j, z j, Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_range_self j))), ?_⟩
  filter_upwards [show ⇑(∑ j, z j) =ᵐ[volume] ∑ j, ⇑(z j) from Lp.coeFn_finsetSum _ _,
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (b j : ℂ) (ModeEnergy.row m j)),
    ae_all_iff.mpr (ModeEnergy.row_ae m)] with v hv hs hr
  rw [hv, Finset.sum_apply, mode, hb, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  unfold z
  rw [hs, Pi.smul_apply, smul_eq_mul, hr, ModeEnergy.rowFun]
  push_cast
  ring

private theorem row_moment (m : Maxwell) {x : H} {g : Profile}
    (hx : ∀ᵐ v, (Real.sqrt (m.value v) : ℂ) * x v = (g v : ℂ)) (j : Fin 5) :
    inner ℂ (ModeEnergy.row m j) x = (momentsV g j : ℂ) := by
  rw [L2.inner_def, momentsV, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hx, ModeEnergy.row_ae m j] with v hv hj
  rw [hj, RCLike.inner_apply, ModeEnergy.rowFun, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_mul, ← hv]
  ring

/-- The centered moment operator used for the memory equation is exactly
the Hilbert space projection used by the mode gap. -/
theorem project_ae (m : Maxwell) {x : H} (hf : Measurable f) (hb : ∀ v, |f v| ≤ D)
    (hx : ∀ᵐ v, x v = (↑(factor v * f v) : ℂ)) :
    ∀ᵐ v, ModeEnergy.project m x v = (↑(factor v * macroX m f v) : ℂ) := by
  let g := fun v => gaussian m v * f v
  obtain ⟨_,hg⟩ := physical_weighted m hf hb
  obtain ⟨y,hy,he⟩ := mode_in_span m (coordinates m f)
  have hp : ∀ᵐ v, y v = (↑(factor v * macroX m f v) : ℂ) := by
    filter_upwards [he] with v hv
    rw [hv, factor_eq, projected_mode]
  have h₁ : ∀ᵐ v, (Real.sqrt (m.value v) : ℂ) * x v = (g v : ℂ) := by
    filter_upwards [hx] with v hv
    unfold g
    rw [hv, ← Complex.ofReal_mul, gaussian_eq, mul_assoc]
  have h₂ : ∀ᵐ v, (Real.sqrt (m.value v) : ℂ) * y v = (localP m g v : ℂ) := by
    filter_upwards [hp] with v hv
    rw [hv, ← Complex.ofReal_mul, ← mul_assoc, ← gaussian_eq, macroX, gaussian,
      inv_mul_cancel_left₀ (Xweight_pos _ _).ne']
  have hz : ModeEnergy.project m (x-y) = 0 := by
    apply (ModeEnergy.project_eq_zero_iff m _).mpr
    intro j
    rw [inner_sub_right, row_moment m h₁, row_moment m h₂,
      localP_moments m hg, sub_self]
  have hpy : ModeEnergy.project m y = y := Submodule.starProjection_eq_self_iff.mpr hy
  rw [map_sub, hpy, sub_eq_zero] at hz
  rw [hz]
  exact hp

end ExactFluid.VelocityRows
