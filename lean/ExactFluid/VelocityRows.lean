-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.VelocityRowsProjection
public import ExactFluid.VelocityRowsForms

/-! Version 1.00. The frequency form gap and Proposition 3.1 from the physical inputs.

* `rows` uses the physical Grad formula, the spectral row estimates for its
  kernel and the companion bilinear estimate. `compactPart_bounded` proves
  the extension of the physical formula by compact velocity cutoffs.
* `project_ae` identifies the five centered moments using the differentiated
  Maxwellian moment identity. The auxiliary exponent 7 is internal to this
  calculation and independent of the exponent of the companion estimate.
* `gap` transfers the mode coercivity constant to any such rows. Only the
  compactly supported inputs need to be put in the collision graph.
  `extend_gap` passes the inequality to the frequency form domain.
* `fadingMemory` then uses the existing damped evolution and large-velocity
  estimate to obtain constants uniform over time windows.
-/
@[expose] public section
noncomputable section
namespace ExactFluid.VelocityRows
open MeasureTheory Set Filter Topology MemoryPDE DampedCore
open scoped ENNReal RealInnerProductSpace

variable {m : Maxwell} {A B C q d : ℝ}

open ModeEnergy (H)

variable {f : Profile} {D : ℝ} {x y : H}

/-- Bounded X profiles, after dividing the density by √M, give honest
Lebesgue L² vectors since the square of the inverse weight is integrable. -/
private theorem lift_X (hf : Measurable f) (hb : ∀ w, |f w| ≤ D) :
    ∃ x : H, ∀ᵐ v, x v = (↑(factor v * f v) : ℂ) := by
  let u := fun v => (↑(factor v * f v) : ℂ)
  have hu : Measurable u := Complex.continuous_ofReal.measurable.comp (factor_meas.mul hf)
  have hi : MemLp u 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable]
    refine (vel_int.mul_const (D^2)).mono' (hu.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with v
    have hv := pow_le_pow_left₀ (abs_nonneg _) (hb v) 2
    rw [sq_abs] at hv
    unfold u
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mul_pow, factor_eq]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  exact ⟨hi.toLp _, hi.coeFn_toLp⟩

private def linear (J : Rows m) (f : Profile) : Profile :=
  fun v => (∫ w, J.k v w * f w) - nu m v * f v

private theorem lift_linear (J : Rows m) (hf : Measurable f) (hb : ∀ w, |f w| ≤ D)
    (hν : ∃ B, ∀ v, |nu m v * f v| ≤ B) :
    ∃ y : H, ∀ᵐ v, y v = (↑(factor v * linear J f v) : ℂ) := by
  obtain ⟨B,hB⟩ := hν
  have hk : Measurable (fun v => ∫ w, J.k v w * f w) :=
    integral_meas (J.meas.mul (hf.comp measurable_snd))
  have hl : Measurable (linear J f) := hk.sub ((measurable_nu m).mul hf)
  apply lift_X hl (D := J.L * D + B)
  intro v
  exact (abs_sub _ _).trans (add_le_add (row_bound (J.integrable v) (J.row v)
    ((abs_nonneg _).trans (hb 0)) hb) (hB v))

private theorem kinetic (J : Rows m) (hf : Measurable f) (hb : ∀ w, |f w| ≤ D)
    (hx : ∀ᵐ v, x v = (↑(factor v * f v) : ℂ))
    (hy : ∀ᵐ v, y v = (↑(factor v * linear J f v) : ℂ)) :
    ModeEnergy.KineticEquation m x y := by
  let φ := fun v => (↑((factor v * f v) / Real.sqrt (m.value v)) : ℂ)
  have hp (v) := (Real.sqrt_pos.mpr (m.value_pos v)).ne'
  have hr : ModeEnergy.Relative m x φ := by
    refine ⟨Complex.continuous_ofReal.measurable.comp
      ((factor_meas.mul hf).div (measurable_maxwell m).sqrt), ?_⟩
    filter_upwards [hx] with v hv
    unfold φ
    rw [hv, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hp v)]
  have hre : ModeEnergy.perturbation m φ Complex.reCLM =
      fun w => gaussian m w * f w := by
    funext w
    simp only [ModeEnergy.perturbation, φ, Complex.reCLM_apply, Complex.ofReal_re, gaussian_eq]
    have hs := hp w
    rw [← mul_div_assoc, div_eq_iff hs]
    linear_combination -(factor w * f w) * Real.sq_sqrt (m.value_pos w).le
  have him : ModeEnergy.perturbation m φ Complex.imCLM = 0 := by
    funext w
    simp [ModeEnergy.perturbation, φ]
  have hz (v) : collision m.value 0 v = 0 := by
    rw [collision_symm]
    simpa using collision_smul_left m.value m.value v 0
  refine ⟨φ,hr,?_⟩
  filter_upwards [hy, J.formula f hf ⟨D,hb⟩] with v hv he
  rw [hv, Complex.ofReal_re, Complex.ofReal_im, hre, him, hz, mul_zero, mul_zero]
  refine ⟨?_,rfl⟩
  rw [← mul_assoc, ← gaussian_eq, linear, mul_sub, ← he]
  ring

private theorem projected_energy (m : Maxwell) (hf : Measurable f) (hb : ∀ w, |f w| ≤ D)
    (hx : ∀ᵐ v, x v = (↑(factor v * f v) : ℂ)) :
    (∫ v, ModeEnergy.energyDensity m (x - ModeEnergy.project m x) v) =
      ∫ v, collisionEnergy m (f - macroX m f) v := by
  apply integral_congr_ae
  filter_upwards [hx, project_ae m hf hb hx, Lp.coeFn_sub x (ModeEnergy.project m x)]
    with v hv hp hs
  rw [ModeEnergy.energyDensity, hs, Pi.sub_apply, hv, hp, ← Complex.ofReal_sub,
    ← mul_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, factor_eq,
    collisionEnergy, Pi.sub_apply, nu, mul_left_comm]

private theorem negative_pairing (J : Rows m) (hf : Measurable f)
    (hb : ∀ w, |f w| ≤ D) (hi : Integrable (collisionEnergy m f))
    (hx : ∀ᵐ v, x v = (↑(factor v * f v) : ℂ))
    (hy : ∀ᵐ v, y v = (↑(factor v * linear J f v) : ℂ)) :
    -inner ℝ x y = (∫ v, collisionEnergy m f v) - ∫ v, J.gain f v := by
  rw [L2.inner_def, ← integral_neg, ← integral_sub hi (J.gain_int hf hb)]
  apply integral_congr_ae
  filter_upwards [hx,hy] with v h₁ h₂
  rw [h₁,h₂, real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.conj_ofReal,
    ← Complex.ofReal_mul]
  change -(factor v * linear J f v * (factor v * f v)) = _
  rw [factor_eq, linear, collisionEnergy, Rows.gain]
  ring

/-- The mode gap only needs to be applied where multiplication by ν
is bounded in X. In particular this covers all velocity cutoffs. -/
theorem gap_on_domain (J : Rows m) (hg : ModeEnergy.Grad m d)
    (g : Profile) (hf : Measurable g) (hb : ∃ D, ∀ w, |g w| ≤ D)
    (hν : ∃ B, ∀ v, |nu m v * g v| ≤ B) (hi : Integrable (collisionEnergy m g)) :
    d * (∫ v, collisionEnergy m (g - macroX m g) v) ≤
      (∫ v, collisionEnergy m g v) - ∫ v, J.gain g v := by
  obtain ⟨D,hD⟩ := hb
  obtain ⟨u,hu⟩ := lift_X hf hD
  obtain ⟨L,hL⟩ := lift_linear J hf hD hν
  have he := (hg u L (kinetic J hf hD hu hL)).2
  rwa [projected_energy m hf hD hu, negative_pairing J hf hD hi hu hL] at he

/-- The independent Grad(ii) input transfers with its original constant
to the entire velocity quadratic form domain of Section 3. -/
def gap (J : Rows m) (hd : 0 < d) (hg : ModeEnergy.Grad m d) : Gap J where
  c := d
  pos := hd
  bound f hf hb hi := by
    obtain ⟨D,hD⟩ := hb
    exact extend_gap J hd (gap_on_domain J hg) hf hD hi

open SpectralSplit.Flights (Grad)

/-- Proposition 3.1, now using the physical kernel data and the mode gap.
The companion inputs remain the same bilinear and large-velocity bounds. -/
theorem fadingMemory (h : Physical.GradFormula m A B) (G : Grad (Physical.kernel m A B) C)
    (R : R1 q) (hd : 0 < d) (hg : ModeEnergy.Grad m d) (gain : GainLarge q m) :
    ∃ ε K l : ℝ, 0 < ε ∧ 1 ≤ K ∧ 0 < l ∧ ∀ {I : Set ℝ} (W : Window I),
      ∃ fn : Functional I ε, FadingMemory q m I W ε K l fn :=
  DampedCore.fadingMemory (gap (rows h G R) hd hg) R gain

end ExactFluid.VelocityRows
