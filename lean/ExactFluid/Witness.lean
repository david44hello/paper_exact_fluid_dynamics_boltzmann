-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Frequency
public import ExactFluid.MemoryPDE
public import ExactFluid.Manifold

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- Maxwellians genuinely give elements of the polynomial space, for all
nonnegative exponents. The construction uses the nonzero Maxwellian itself. -/
theorem maxwell_realization (m : Maxwell) {q : ℝ} (hq : 0 ≤ q) :
    ∃ M : Gas, equilibrium q m M ∧ M ≠ 0 ∧ nonnegative M ∧
      solution q (fun _ => M) ∧ planar (fun _ => M) := by
  obtain ⟨D,hmeas,hbd⟩ := MemoryPDE.maxwell_weighted m hq
  let f := fun z : Phase => m.value z.2 * bracket z.2 ^ q
  have hf : MemLp f ∞ volume := by
    apply memLp_top_of_bound (by apply Measurable.aestronglyMeasurable; unfold f bracket Maxwell.value; fun_prop) D
    have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Box))
      (ν := (volume : Measure Velocity))).ae hbd
    filter_upwards [h] with z hz
    change |m.value z.2| * (bracket z.2 ^ q) ≤ D at hz
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (bracket_pos z.2) q)]
    exact hz
  let M := hf.toLp f
  have he : equilibrium q m M := by
    filter_upwards [hf.coeFn_toLp] with z hz
    unfold density M
    rw [hz]
    exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne'
  have hpos : ∀ᵐ z : Phase, 0 < M z := by
    filter_upwards [hf.coeFn_toLp] with z hz
    unfold M
    rw [hz]
    exact mul_pos (m.value_pos z.2) (Real.rpow_pos_of_pos (bracket_pos z.2) q)
  have hn : nonnegative M := hpos.mono fun _ hz => hz.le
  refine ⟨M,he,?_,hn,⟨fun _ => hn,fun _ => ⟨‖M‖,fun _ _ => le_rfl⟩,
    Manifold.equilibrium_signed he⟩,fun a _ _ => Manifold.equilibrium_shift he a⟩
  intro hz
  obtain ⟨z,hz',hz''⟩ := (hpos.and (Lp.coeFn_zero ℝ ∞ (volume : Measure Phase))).exists
  rw [hz] at hz'
  exact hz'.ne' hz''

/-- Nonzero equilibrium for the exponent eight appearing in the allowed range. -/
theorem unit_example :
    ∃ M : Gas, equilibrium 8 Frequency.unitMaxwell M ∧ M ≠ 0 ∧
      nonnegative M ∧ solution 8 (fun _ => M) ∧ planar (fun _ => M) :=
  maxwell_realization _ (by norm_num)

end ExactFluid
end
