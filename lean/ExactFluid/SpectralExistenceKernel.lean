-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.GradEvolution

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralExistence
open MeasureTheory Set Filter Topology Real Spectrum SpectralSplit
open scoped ENNReal NNReal RealInnerProductSpace


open HighFrequency KernelGeometry
variable {m : Maxwell} {A B : ℝ}

/-- The Jacobian converts each physical row integral into the normalized
one multiplied by the collision time scale. -/
theorem physical_schur (m : Maxwell) (hA : 0 < A) (hB : 0 < B) :
    ∃ c > (0:ℝ), Flights.Schur (Physical.kernel m A B) c c := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  obtain ⟨C,hC,rows⟩ := Physical.grad_rows hA hB
  have hs := Physical.speed_pos m
  have hk := scale_pos m
  have hj (v w : Velocity) :
      Physical.speed m ^ 3 * ‖Physical.kernel m A B (Physical.coord m R v) (Physical.coord m R w)‖ =
      scale m * ‖gradKernel A B v w‖ := by
    have h := congrArg norm (Physical.kernel_coord m R A B v w)
    simpa only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hs.le 3),
      Real.norm_of_nonneg hk.le] using h
  have symm (v w : Velocity) : ‖Physical.kernel m A B v w‖ = ‖Physical.kernel m A B w v‖ := by
    obtain ⟨v,rfl⟩ := (Physical.coord m R).surjective v
    obtain ⟨w,rfl⟩ := (Physical.coord m R).surjective w
    apply mul_left_cancel₀ (pow_ne_zero 3 hs.ne')
    rw [hj,hj,Physical.grad_symm A B v w]
  have row (v : Velocity) : Integrable (fun w => ‖Physical.kernel m A B v w‖) ∧
      (∫ w, ‖Physical.kernel m A B v w‖) ≤ scale m * C := by
    obtain ⟨v,rfl⟩ := (Physical.coord m R).surjective v
    constructor
    · rw [← memLp_one_iff_integrable,Physical.memLp_coord m R,memLp_one_iff_integrable]
      apply (((rows v).1.const_mul (scale m)).const_mul (Physical.speed m ^ 3)⁻¹).congr
      filter_upwards with w
      rw [← hj,inv_mul_cancel_left₀ (pow_ne_zero 3 hs.ne')]
      rfl
    · rw [Physical.integral_coord m R,smul_eq_mul,← integral_const_mul]
      simp_rw [hj]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (rows v).2 hk.le
  refine ⟨scale m * C,mul_pos hk hC,⟨?_,row,?_⟩⟩
  · unfold Function.uncurry Physical.kernel axial sep
    fun_prop
  · intro w
    simp_rw [symm _ w]
    exact row w

/-- For positive physical coefficients the L² rows suffice for the
complex projection step, independently of any weighted approximants. -/
theorem physical_velocity (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B) :
    Duhamel.VelocityLaw m (ModeEnergy.rate m) (Physical.kernel m A B) := by
  intro x hx p f hf he
  have hp : MemLp (fun w => p (x w)) 2 volume := p.comp_memLp' hx
  have he' : ∀ᵐ v : Velocity, f v = √(m.value v) * p (x v) := by
    filter_upwards [he] with v hv
    change f v = p (√(m.value v) • x v) at hv
    rw [hv,map_smul,smul_eq_mul]
  filter_upwards [ModeEnergy.real_velocity hg _ hp f hf he'] with v hv
  have hi : Integrable (fun w => Physical.kernel m A B v w * x w) := by
    apply (Physical.kernel_integrable m hA.le hB.le v (hx.toLp x)).congr
    filter_upwards [hx.coeFn_toLp] with w hw
    rw [hw]
  rw [hv]
  change _ = p (√(m.value v) • (∫ w, Physical.kernel m A B v w * x w))
  rw [map_smul,smul_eq_mul,← p.integral_comp_comm hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  change _ = p ((Physical.kernel m A B v w).re • x w)
  rw [map_smul,smul_eq_mul]

theorem physical_kernel (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B) :
    ∃ K : Space →L[ℂ] Space, Flights.Acts K (Physical.kernel m A B) ∧
      Duhamel.KernelLaw m (ModeEnergy.rate m) K := by
  obtain ⟨c,hc,h⟩ := physical_schur m hA hB
  obtain ⟨K,hK⟩ := Flights.of_schur h hc hc.le
  exact ⟨K,hK,Duhamel.of_velocity hK (physical_velocity hA hB hg)⟩

end ExactFluid.SpectralExistence
end
