-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MemoryPDE
public import ExactFluid.Conservation

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart.Scattering
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal

abbrev Pair := Velocity × Velocity
abbrev Sample := Pair × Direction
abbrev samples := (volume : Measure Pair).prod uniformSphere

local instance : IsProbabilityMeasure uniformSphere := MemoryPDE.sphere_probability

private abbrev area := (volume : Measure Velocity).toSphere
private abbrev radial := volumeIoiPow (Module.finrank ℝ Velocity - 1)
private def cart (p : Direction × Ioi (0:ℝ)) : Velocity := p.2.val • p.1.val

private theorem polar : MeasurePreserving cart (area.prod radial) volume := by
  let e := (homeomorphUnitSphereProd Velocity).toMeasurableEquiv
  have hi := MeasurePreserving.symm e (measurePreserving_homeomorphUnitSphereProd volume)
  have hc : MeasurePreserving (Subtype.val : ↥({0}ᶜ : Set Velocity) → Velocity)
      (Measure.comap Subtype.val volume) volume := by
    refine ⟨measurable_subtypeVal,?_⟩
    rw [(MeasurableEmbedding.subtypeVal (measurableSet_singleton (0:Velocity)).compl).map_comap,
      Subtype.range_coe]
    exact restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  exact hc.comp hi

/-- Redrawing the angular coordinate leaves Lebesgue measure unchanged. -/
private theorem redraw :
    MeasurePreserving (fun p : Velocity × Direction => ‖p.1‖ • p.2.val)
      (volume.prod uniformSphere) volume := by
  let f := fun p : Velocity × Direction => ‖p.1‖ • p.2.val
  have hm : Measurable f := by unfold f; fun_prop
  have hp := polar.prod (MeasurePreserving.id uniformSphere)
  have hd : MeasurePreserving Prod.snd (area.prod (radial.prod uniformSphere))
      (radial.prod area) := by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_snd_prod,show uniformSphere = (area univ)⁻¹ • area from rfl,
      prod_smul_right,smul_smul,ENNReal.mul_inv_cancel
        (measure_univ_ne_zero.mpr (toSphere_ne_zero _)) (measure_ne_top _ _),one_smul]
  have hs := polar.comp (measurePreserving_swap.comp
    (hd.comp (measurePreserving_prodAssoc area radial uniformSphere)))
  refine ⟨hm,?_⟩
  rw [← hp.map_eq, map_map hm hp.measurable]
  refine Eq.trans (congrArg (fun g => Measure.map g ((area.prod radial).prod uniformSphere)) ?_) hs.map_eq
  funext p
  change ‖cart p.1‖ • p.2.val = p.1.2.val • p.2.val
  simp only [cart,norm_smul,Real.norm_eq_abs,abs_of_pos p.1.2.property,
    mem_sphere_zero_iff_norm.mp p.1.1.property,mul_one]

/-- The centre of mass and the unscaled relative velocity have unit Jacobian. -/
private def coords : Pair ≃ᵐ Pair where
  toFun p := ((1/2:ℝ) • (p.1 + p.2),p.1-p.2)
  invFun p := (p.1 + (1/2:ℝ) • p.2,p.1 - (1/2:ℝ) • p.2)
  left_inv p := by ext1 <;> dsimp <;> module
  right_inv p := by ext1 <;> dsimp <;> module
  measurable_toFun := by change Measurable (fun p : Pair => ((1/2:ℝ) • (p.1 + p.2),p.1-p.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun p : Pair => (p.1 + (1/2:ℝ) • p.2,p.1 - (1/2:ℝ) • p.2))
    fun_prop

private theorem coords_preserves : MeasurePreserving coords volume volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure Velocity)).skew_product
    (g := fun v w : Velocity => v - w) (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun v => (measurePreserving_sub_left volume v).map_eq)
  have h₂ := (MeasurePreserving.id (volume : Measure Velocity)).skew_product
    (g := fun d v : Velocity => v + (-(1/2):ℝ) • d) (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun d => (measurePreserving_add_right volume _).map_eq)
  have h := measurePreserving_swap.comp (h₂.comp (measurePreserving_swap.comp h₁))
  convert h using 1
  funext p
  apply Prod.ext
  · change (1/2:ℝ) • (p.1 + p.2) = p.1 + (-(1/2):ℝ) • (p.1-p.2)
    module
  · rfl

def out (p : Sample) : Pair :=
  let c := (1/2:ℝ) • (p.1.1 + p.1.2)
  let d := (‖p.1.1 - p.1.2‖ / 2) • p.2.val
  (c+d,c-d)

theorem out_preserves : MeasurePreserving out samples volume := by
  have h₁ := coords_preserves.prod (MeasurePreserving.id uniformSphere)
  have h₂ := measurePreserving_prodAssoc (volume : Measure Velocity) (volume : Measure Velocity) uniformSphere
  have h₃ := (MeasurePreserving.id (volume : Measure Velocity)).prod redraw
  have h := (MeasurePreserving.symm coords coords_preserves).comp (h₃.comp (h₂.comp h₁))
  convert h using 1
  funext p
  change out p = coords.symm ((1/2:ℝ) • (p.1.1+p.1.2),‖p.1.1-p.1.2‖ • p.2.val)
  have hd : (‖p.1.1-p.1.2‖ / 2) • p.2.val =
      (1/2:ℝ) • ‖p.1.1-p.1.2‖ • p.2.val := by module
  unfold out
  dsimp only
  rw [hd]
  rfl

theorem energy (p : Sample) :
    ‖(out p).1‖^2 + ‖(out p).2‖^2 = ‖p.1.1‖^2 + ‖p.1.2‖^2 := by
  simpa only [out,sub_zero] using MemoryPDE.energy_identity 0 p.1.1 p.1.2 p.2

theorem speed (p : Sample) : ‖(out p).1 - (out p).2‖ = ‖p.1.1-p.1.2‖ := by
  have h : (out p).1 - (out p).2 = ‖p.1.1-p.1.2‖ • p.2.val := by
    simp only [out]
    module
  rw [h,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mem_sphere_zero_iff_norm.mp p.2.property,
    mul_one]

theorem test_add (p : Sample) (j : Fin 5) :
    invariantTest (out p).1 j + invariantTest (out p).2 j =
      invariantTest p.1.1 j + invariantTest p.1.2 j := by
  have h : (out p).1 + (out p).2 = p.1.1 + p.1.2 := by
    simp only [out]
    module
  have he (i : Fin 3) : (out p).1 i + (out p).2 i = p.1.1 i + p.1.2 i :=
    congrArg (fun v : Velocity => v i) h
  exact Conservation.test_sum he (energy p) j

end ExactFluid.StarChart.Scattering
end
