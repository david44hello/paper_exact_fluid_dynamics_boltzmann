-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MatchedMaxwell

@[expose] public section
noncomputable section
namespace ExactFluid.MaxwellResidual
open MeasureTheory Set Filter Topology MatchedMaxwell
open scoped RealInnerProductSpace ENNReal NNReal

variable {q : ℝ} {m : Maxwell} {M : Gas}

/-! Exact Gaussian moments for the unit torus. Comparing the radial
integrals cancels the common area of the velocity sphere. -/

private theorem radial_second {b : ℝ} (hb : 0 < b) :
    (∫ v : Velocity, ‖v‖^2 * Real.exp (-b * ‖v‖^2)) =
      3 / (2*b) * ∫ v : Velocity, Real.exp (-b * ‖v‖^2) := by
  have h₂ := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2)
    (by norm_num) (by norm_num) hb
  have h₄ := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 4)
    (by norm_num) (by norm_num) hb
  rw [show -(4+1:ℝ)/2 = -(2+1:ℝ)/2 - 1 by norm_num,
      Real.rpow_sub_one hb.ne', show (4+1:ℝ)/2 = (2+1:ℝ)/2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num)] at h₄
  simp only [Real.rpow_two, show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast] at h₂ h₄
  rw [integral_fun_norm_addHaar volume (fun r => r^2 * Real.exp (-b*r^2)),
      integral_fun_norm_addHaar volume (fun r => Real.exp (-b*r^2))]
  simp only [Velocity, finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
    smul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [h₄, h₂]
  ring

private def centered (m : Maxwell) (v : Velocity) :=
  Thermal.amplitude m * Real.exp (-(1/(2*m.temperature)) * ‖v‖^2)

private theorem centered_mass (m : Maxwell) :
    (∫ v, centered m v) = m.mass := by
  have ht := m.temp_pos
  unfold centered Thermal.amplitude
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    show Real.pi / (1 / (2 * m.temperature)) = 2 * Real.pi * m.temperature by field_simp]
  simp only [Velocity,finrank_euclideanSpace,Fintype.card_fin,Nat.cast_ofNat]
  exact div_mul_cancel₀ _ (by positivity)

private theorem centered_energy (m : Maxwell) :
    (∫ v, ‖v‖^2 * centered m v) = 3 * m.temperature * m.mass := by
  have ht := m.temp_pos
  have ha := centered_mass m
  unfold centered at *
  simp_rw [mul_left_comm (‖_‖^2) (Thermal.amplitude m)]
  rw [integral_const_mul, radial_second (by positivity)]
  rw [integral_const_mul] at ha
  rw [← ha, show 3 / (2 * (1 / (2 * m.temperature))) = 3 * m.temperature by field_simp]
  ring

private theorem unit_volume : IsProbabilityMeasure (volume : Measure Box) := by
  constructor
  change (Measure.pi (fun _ : Fin 3 => (volume : Measure (AddCircle (1:ℝ))))) univ = 1
  simp [Measure.pi_univ, AddCircle.measure_univ]

private theorem centered_integrable (m : Maxwell) : Integrable (centered m) := by
  by_contra hn
  exact m.mass_pos.ne' ((centered_mass m).symm.trans (integral_undef hn))

private theorem centered_energy_integrable (m : Maxwell) :
    Integrable (fun v => ‖v‖^2 * centered m v) := by
  by_contra hn
  have h := (centered_energy m).symm.trans (integral_undef hn)
  have := m.temp_pos
  have := m.mass_pos
  exact (by positivity : 0 < 3 * m.temperature * m.mass).ne' h

private theorem centered_odd (m : Maxwell) (L : Velocity →L[ℝ] ℝ) :
    Integrable (fun v => L v * centered m v) ∧ (∫ v, L v * centered m v) = 0 := by
  have hm := centered_integrable m
  have he := centered_energy_integrable m
  constructor
  · apply ((hm.add he).const_mul ‖L‖).mono' (by
      apply Measurable.aestronglyMeasurable
      unfold centered
      fun_prop)
    filter_upwards with v
    have hp : 0 < centered m v := mul_pos (Thermal.amplitude_pos _) (Real.exp_pos _)
    rw [norm_mul, Real.norm_of_nonneg hp.le]
    have h := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_left
      (show ‖v‖ ≤ 1 + ‖v‖^2 by nlinarith [sq_nonneg (‖v‖-1/2)]) (norm_nonneg L))
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right h hp.le]
  · have h := integral_neg_eq_self (fun v => L v * centered m v) volume
    simp only [map_neg, centered, norm_neg, neg_mul, integral_neg] at h
    simp only [centered, neg_mul]
    linarith only [h]

private theorem shift_integral (m : Maxwell) (f : Velocity → ℝ) :
    (∫ z : Phase, f z.2 * m.value z.2) = ∫ v, f (v + m.mean) * centered m v := by
  let _ := unit_volume
  rw [Measure.volume_eq_prod, integral_fun_snd (fun v => f v * m.value v),
    probReal_univ, one_smul, ← integral_add_right_eq_self (fun v => f v * m.value v) m.mean]
  simp only [Maxwell.value, add_sub_cancel_right, centered, Thermal.amplitude,
    div_eq_mul_inv, one_mul, neg_mul, mul_comm (2*m.temperature)⁻¹]

/-- Gaussian integration gives the actual moments of every equilibrium,
independently of any assumption on the long-time dynamics. -/
theorem equilibrium_moments (h : equilibrium q m M) : PlanarData.sameMoments q M m := by
  have H (f : Velocity → ℝ) :
      (∫ z : Phase, f z.2 * density q M z) = ∫ v, f (v + m.mean) * centered m v := by
    rw [← shift_integral]
    exact integral_congr_ae (h.mono fun z hz => congrArg (f z.2 * ·) hz)
  have hm := centered_integrable m
  refine ⟨?_,?_,?_⟩
  · simpa [PlanarData.totalMass, centered_mass] using H (fun _ => 1)
  · intro j
    rw [H (fun v => v j)]
    obtain ⟨hi,hz⟩ := centered_odd m (EuclideanSpace.proj j)
    change Integrable (fun v : Velocity => v j * centered m v) at hi
    change (∫ v : Velocity, v j * centered m v) = 0 at hz
    simp only [PiLp.add_apply, add_mul]
    rw [integral_add hi (hm.const_mul _), hz, integral_const_mul, centered_mass]
    ring
  · rw [H (fun v => ‖v‖^2)]
    have he := centered_energy_integrable m
    obtain ⟨hi,hz⟩ := centered_odd m (innerSL ℝ m.mean)
    change Integrable (fun v => inner ℝ m.mean v * centered m v) at hi
    change (∫ v, inner ℝ m.mean v * centered m v) = 0 at hz
    have hpoly (v : Velocity) : ‖v + m.mean‖^2 * centered m v =
        ‖v‖^2 * centered m v + 2 * (inner ℝ m.mean v * centered m v) +
          ‖m.mean‖^2 * centered m v := by
      rw [norm_add_sq_real, real_inner_comm]
      ring
    simp_rw [hpoly]
    have hi' : Integrable (fun v => ‖v‖^2 * centered m v +
        2 * (inner ℝ m.mean v * centered m v)) := he.add (hi.const_mul 2)
    rw [integral_add hi' (hm.const_mul _),
      integral_add he (hi.const_mul 2), integral_const_mul, hz, centered_energy,
      integral_const_mul, centered_mass]
    ring

/-- The continuous linear moment operator in the paper's order. -/
theorem moments_linear (hq : 6 < q) :
    ∃ L : Gas →L[ℝ] Vec, ∀ u, L u = totals q u := by
  have coord (j : Fin 5) : ∃ l : Gas →L[ℝ] ℝ, ∀ u, l u = totals q u j := by
    let test := fun z : Phase => (invariantTest z.2 j : ℂ)
    have hm : Measurable test :=
      Complex.continuous_ofReal.measurable.comp ((Fluid.measurable_test j).comp measurable_snd)
    have hb (z : Phase) : ‖test z‖ ≤ 3 * (1 + ‖z.2‖^3) := by
      unfold test
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Fluid.bound_test z.2 j).trans ((le_mul_of_one_le_left (by positivity)
        (show 1 ≤ 1+‖z.2‖ by simp)).trans (Fluid.cubic_bound _ (norm_nonneg _)))
    obtain ⟨l,hl⟩ := Fluid.bounded_functional q hq test hm 3 (by norm_num) hb
    refine ⟨Complex.reCLM.comp l, fun u => ?_⟩
    rw [ContinuousLinearMap.comp_apply, hl]
    simp only [test, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re, totals]
  choose l hl using coord
  exact ⟨ContinuousLinearMap.pi l, fun u => funext fun j => hl j u⟩

def momentMap (hq : 6 < q) : Gas →L[ℝ] Vec := (moments_linear hq).choose

theorem momentMap_apply (hq : 6 < q) (u : Gas) : momentMap hq u = totals q u :=
  (moments_linear hq).choose_spec u

theorem equal_totals {N : Gas} (h : PlanarData.sameMoments q M m)
    (e : equilibrium q m N) : totals q M = totals q N := by
  have h' := equilibrium_moments e
  funext j
  fin_cases j
  · exact (mass_eq h).trans (mass_eq h').symm
  · exact (h.2.1 0).trans (h'.2.1 0).symm
  · exact (h.2.1 1).trans (h'.2.1 1).symm
  · exact (h.2.1 2).trans (h'.2.1 2).symm
  · exact h.2.2.trans h'.2.2.symm

end ExactFluid.MaxwellResidual
end
