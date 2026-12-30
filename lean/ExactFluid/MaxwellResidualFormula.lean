-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MaxwellResidualProjection

@[expose] public section
noncomputable section
namespace ExactFluid.MaxwellResidual
open MeasureTheory Set Filter Topology MatchedMaxwell
open scoped RealInnerProductSpace ENNReal NNReal

variable {q : ℝ} {m : Maxwell} {M : Gas}

/-! Closed formula for the conserved projection. The moment increments
are ordered as mass, three components of momentum, and energy. -/

def meanVariation (m : Maxwell) (y : Vec) : Velocity :=
  WithLp.toLp 2 (fun j : Fin 3 => (y j.succ.castSucc - m.mean j * y 0) / m.mass)

def tempVariation (m : Maxwell) (y : Vec) : ℝ :=
  ((y 4 - (‖m.mean‖^2 + 3*m.temperature) * y 0) / m.mass -
    2 * inner ℝ m.mean (meanVariation m y)) / 3

def logVariation (m : Maxwell) (y : Vec) : Params :=
  (y 0 / m.mass - (3/2) * (tempVariation m y / m.temperature),
   m.temperature⁻¹ • meanVariation m y,
   tempVariation m y / (2 * m.temperature^2))

private theorem primitive_variation (h : PlanarData.sameMoments q M m)
    {p : ℝ → Vec} {y : Vec} (hp : HasDerivAt p y 0) (he : p 0 = totals q M) :
    HasDerivAt (fun t => mean (p t)) (meanVariation m y) 0 ∧
    HasDerivAt (fun t => temp (p t)) (tempVariation m y) 0 := by
  have hρ : p 0 0 = m.mass := by rw [he, mass_eq h]
  have hρ' : p 0 0 ≠ 0 := hρ.trans_ne m.mass_pos.ne'
  have hm := m.mass_pos
  have hc := hasDerivAt_pi.mp hp
  have hu : HasDerivAt (fun t => mean (p t)) (meanVariation m y) 0 := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
    have hd : HasDerivAt (fun t => (mean (p t)).ofLp) (meanVariation m y).ofLp 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      have hj : p 0 j.succ.castSucc = m.mass * m.mean j := by
        rw [he]
        fin_cases j
        · exact h.2.1 0
        · exact h.2.1 1
        · exact h.2.1 2
      have H := (hc j.succ.castSucc).div (hc 0) hρ'
      rw [hρ,hj,show (y j.succ.castSucc * m.mass - m.mass * m.mean j * y 0) / m.mass^2 =
        (y j.succ.castSucc - m.mean j * y 0) / m.mass by field_simp] at H
      exact H
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨hu,?_⟩
  have he4 : p 0 4 = m.mass * (‖m.mean‖^2 + 3*m.temperature) := by
    rw [he]
    exact h.2.2
  have H := (((hc 4).div (hc 0) hρ').sub hu.norm_sq).div_const 3
  rw [hρ,he4,he,mean_eq h,show
    (y 4 * m.mass - m.mass * (‖m.mean‖^2 + 3*m.temperature) * y 0) / m.mass^2 =
    (y 4 - (‖m.mean‖^2 + 3*m.temperature) * y 0) / m.mass by field_simp] at H
  exact H

private theorem amplitude_variation (h : PlanarData.sameMoments q M m)
    {p : ℝ → Vec} {y : Vec} (hp : HasDerivAt p y 0) (he : p 0 = totals q M)
    (ht : HasDerivAt (fun t => temp (p t)) (tempVariation m y) 0) :
    HasDerivAt (fun t => Real.log (amp (p t) / Thermal.amplitude m))
      (y 0 / m.mass - (3/2) * (tempVariation m y / m.temperature)) 0 := by
  have hρ := hasDerivAt_pi.mp hp 0
  have hρ' : 0 < p 0 0 := by rw [he,mass_eq h]; exact m.mass_pos
  have hT : 0 < temp (p 0) := by rw [he,temp_eq h]; exact m.temp_pos
  have H := ((hρ.log hρ'.ne').sub (((ht.log hT.ne').const_add (Real.log (2*Real.pi))).const_mul
    (3/2))).sub_const (Real.log (Thermal.amplitude m))
  rw [he,mass_eq h,temp_eq h] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hρ.continuousAt.eventually (lt_mem_nhds hρ'),
    ht.continuousAt.eventually (lt_mem_nhds hT)] with t h₁ h₂
  change 0 < p t 0 at h₁
  change 0 < temp (p t) at h₂
  simp only [amp, Pi.sub_apply]
  rw [Real.log_div (by positivity) (Thermal.amplitude_pos _).ne',
    Real.log_div h₁.ne' (by positivity),Real.log_rpow (by positivity),
    Real.log_mul (by positivity) h₂.ne']

/-- Exact differential of the coefficients of the log-density ratio. -/
theorem tilt_derivative (h : PlanarData.sameMoments q M m) (y : Vec) :
    fderiv ℝ (tilt m) (totals q M) y = logVariation m y := by
  let p := fun t : ℝ => totals q M + t • y
  have he : p 0 = totals q M := by simp [p]
  have hp : HasDerivAt p y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add (totals q M)
  have hd : HasFDerivAt (tilt m) (fderiv ℝ (tilt m) (totals q M)) (p 0) := by
    rw [he]
    exact ((tilt_smooth h).differentiableAt one_ne_zero).hasFDerivAt
  apply (hd.comp_hasDerivAt 0 hp).unique
  obtain ⟨hu,ht⟩ := primitive_variation h hp he
  have hT : temp (p 0) ≠ 0 := by rw [he,temp_eq h]; exact m.temp_pos.ne'
  have h₂ : 2 * temp (p 0) ≠ 0 := mul_ne_zero two_ne_zero hT
  have hu' := hu.sub_const m.mean
  have hA := (amplitude_variation h hp he ht).sub (hu'.norm_sq.div (ht.const_mul 2) h₂)
  have hB := (ht.inv hT).smul hu'
  have hD := ((hasDerivAt_const (0:ℝ) (1:ℝ)).div (ht.const_mul 2) h₂).const_sub
    (1/(2*m.temperature))
  simp only [he,mean_eq h,temp_eq h,sub_self,inner_zero_left,norm_zero,
    show (0:ℝ)^2 = 0 by norm_num,Pi.inv_apply,one_mul,mul_zero,zero_mul,zero_sub,zero_div,
    sub_zero,smul_zero,add_zero] at hA hB hD
  rw [show -(-(2 * tempVariation m y) / (2 * m.temperature)^2) =
    tempVariation m y / (2 * m.temperature^2) by ring] at hD
  exact hA.prodMk (hB.prodMk hD)

/-- At v the derivative is the Gaussian times the usual polynomial
in the perturbations of density, mean velocity and temperature. -/
theorem projection_density (hq : 6 < q) (h : equilibrium q m M) (g : Gas) :
    ∀ᵐ z : Phase, density q (projection hq m M g) z = m.value z.2 *
      (totals q g 0 / m.mass + inner ℝ (meanVariation m (totals q g)) (z.2 - m.mean) /
        m.temperature + (‖z.2 - m.mean‖^2 / m.temperature - 3) *
          tempVariation m (totals q g) / (2 * m.temperature)) := by
  simp only [projection, ContinuousLinearMap.comp_apply, momentMap_apply,
    tilt_derivative (equilibrium_moments h)]
  filter_upwards [tangent_density hq m (logVariation m (totals q g))] with z hz
  rw [hz]
  simp only [evaluate,logVariation,real_inner_smul_left]
  ring

end ExactFluid.MaxwellResidual
end
