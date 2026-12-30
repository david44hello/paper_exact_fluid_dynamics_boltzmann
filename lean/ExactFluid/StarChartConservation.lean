-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.StarChartLinear
public import ExactFluid.StarChartInvariants

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart
open MeasureTheory Set Filter Topology PositiveFlow PositiveFlow.Model
open scoped NNReal RealInnerProductSpace

variable {q σ : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : SlowGas.Chart E} {D : Slow.Projected σ Gas E}
variable {G : Model q m M A.i A.π A.r} (H : Spectral G A.sys)

/-- The five spatially constant tests applied to the physical source. -/
def starMoment (q : ℝ) (m : Maxwell) (y : Gas) (j : Fin 5) : ℂ :=
  ∫ z, SlowGas.starRhs q m y z • Conservation.test 0 j z

/-- On included state data the starred moment is the usual zero Fourier moment. -/
theorem starMoment_inclusion (G : Model q m M A.i A.π A.r) (y : Gas) (j : Fin 5) :
    starMoment q m (G.J y) j = Fluid.momentAt q y 0 j := by
  apply integral_congr_ae
  filter_upwards [G.incl y] with z hz
  change SlowGas.starRhs q m (G.J y) z = _ at hz
  rw [hz]
  simp only [Conservation.test,Complex.real_smul,Complex.ofReal_mul]
  ring

/-- The nonconserved block sum agrees with the full slow projection on
the kernel of the five moment functionals. This is a condition on the
linear projections alone and contains no collision identity. -/
def Projects (D : Slow.Projected σ Gas E) (q : ℝ) (m : Maxwell) (P : Gas →L[ℝ] E) : Prop :=
  ∀ y, (∀ j, starMoment q m y j = 0) → D.all y = P y

/-- Collision frequency grows at most linearly, with a fixed constant
for the background Maxwellian. -/
theorem nu_linear (m : Maxwell) :
    ∃ C ≥ (0:ℝ), ∀ v, MemoryPDE.nu m v ≤ C * (1 + ‖v‖) := by
  obtain ⟨_,hm⟩ := MemoryPDE.maxwell_weighted m (q := 7) (by norm_num)
  have h₀ := hm.loss (by norm_num) 0
  simp only [zero_sub,norm_neg] at h₀
  let u := fun w => m.value w + ‖w‖ * m.value w
  have hu : Integrable u := (hm.mass (by norm_num)).add h₀
  refine ⟨|∫ w, u w|,abs_nonneg _,fun v => ?_⟩
  refine le_trans (integral_mono (hm.loss (by norm_num) v) (hu.mul_const (1+‖v‖)) ?_) ?_
  · intro w
    change ‖v-w‖ * m.value w ≤ (m.value w + ‖w‖ * m.value w) * (1+‖v‖)
    rw [← one_add_mul,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (m.value_pos w).le
    apply (norm_sub_le v w).trans
    nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg v)]
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-- With q > 6 all five tests are absolutely integrable against any
starred source. -/
theorem starMoment_integrable (hq : 6 < q) (m : Maxwell) (y : Gas) (j : Fin 5) :
    Integrable (fun z => SlowGas.starRhs q m y z • Conservation.test 0 j z) := by
  obtain ⟨C,hC,hν⟩ := nu_linear m
  have hm := ((MemoryPDE.measurable_nu m).comp measurable_snd).mul (SlowGas.measurable_density q y)
  refine (Conservation.integrable_major hq (C * ‖y‖)).mono'
    (hm.smul (Conservation.measurable_test 0 j)).aestronglyMeasurable ?_
  filter_upwards [Conservation.density_bound q y] with z hz
  rw [Conservation.major,← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _),
    norm_smul,SlowGas.starRhs,Real.norm_eq_abs,abs_mul,
    abs_of_pos ((MemoryPDE.frequency m).nu_pos _)]
  calc
    _ = MemoryPDE.nu m z.2 * (|density q y z| * bracket z.2 ^ q) *
        ‖Conservation.test 0 j z‖ := by ring
    _ ≤ C * (1 + ‖z.2‖) * ‖y‖ * (1+‖z.2‖^2) :=
      mul_le_mul (mul_le_mul (hν _) hz
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (bracket_pos _).le _)) (by positivity))
        (Conservation.test_norm _ _ _) (norm_nonneg _) (by positivity)
    _ = C * ‖y‖ * ((1+‖z.2‖) * (1+‖z.2‖^2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Fluid.cubic_bound _ (norm_nonneg _))
        (by positivity : 0 ≤ C * ‖y‖)).trans_eq (by ring)

/-- Signed perturbations satisfy the five identities on each velocity
slice. Fubini transfers them to the spatially constant modes. -/
theorem starMoment_eq_zero (hq : 6 < q) {Q : SlowGas.Quadratic}
    (hQ : SlowGas.CollisionLaw q m Q) (g : Gas) (j : Fin 5) :
    starMoment q m (Q g g) j = 0 := by
  have he := hQ g (density q g) (SlowGas.measurable_density q g) ae_eq_rfl
  refine (integral_prod _ (starMoment_integrable hq m (Q g g) j)).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [Model.slices q g,Measure.ae_ae_of_ae_prod he] with x hx he'
  let f := fun v => density q g (x,v)
  calc
    _ = ∫ v, (invariantTest v j * collision f f v) • character 0 x := by
      apply integral_congr_ae
      filter_upwards [he'] with v hv
      rw [hv]
      simp only [f,Conservation.test,Complex.real_smul,Complex.ofReal_mul]
      ring
    _ = 0 := by
      rw [integral_smul_const,Scattering.collision_test hq hx,zero_smul]

theorem conservation (hq : 6 < q)
    {Q : SlowGas.Quadratic} (hQ : SlowGas.CollisionLaw q m Q)
    {P : Gas →L[ℝ] E} (hp : Projects D q m P) (g : Gas) : D.all (Q g g) = P (Q g g) :=
  hp _ (starMoment_eq_zero hq hQ g)

/-- Every field of the kinetic linear input for the same chart and model. -/
def linear [CompleteSpace E] (hq : 6 < q)
    (gen : Generates D H.B) (hp : Projects D q m H.πs) : A.Linear q m M G.Q D where
  P := H.πs
  conservation := conservation hq G.collisionLaw hp
  slow_formula := slow_formula H gen
  slow_lift T x n hx cn hn := slow_lift H T x n hx cn hn
  fast_lift T a n z y ha _ hn := fast_lift H T a n z y ha hn

end ExactFluid.StarChart
end
