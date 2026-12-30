-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Exact Fourier support of the real slow space and the two wave-number thresholds.
module
public import ExactFluid.MaxwellianRegime
public import ExactFluid.FieldRecovery

@[expose] public section
noncomputable section
namespace ExactFluid.SmallRegime
open MeasureTheory Set Filter Topology Spectrum SpectralSplit ModeEnergy SlowGas.Modes Fluid
open scoped ENNReal NNReal RealInnerProductSpace

variable {m : Maxwell} {T : Spectrum.Flow} {A B C q bar γ : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E →L[ℝ] Gas}

private theorem opposite (k : Wave) (a : Box) :
    character k a * character (-k) a = 1 := by
  unfold character
  rw [← Circle.coe_mul,← AddCircle.toCircle_add,← Finset.sum_add_distrib]
  simp

/-- Recombine the two real Fourier coefficients at the specified lattice
point. This argument works for every wave, including zero. -/
private theorem recover_profile (k : Wave) (z : ℂ) :
    (∫ a, character k a * ↑(character (-k) a * z).re) +
      (∫ a, character k a * ↑(character (-k) a * z).im) * Complex.I = z := by
  let : IsProbabilityMeasure (volume : Measure Box) := Primitive.normalizedVolume
  have h (π : ℂ →L[ℝ] ℝ) :
      Integrable (fun a => character k a * ↑(π (character (-k) a * z))) := by
    have hc := (char_cont k).mul (Complex.continuous_ofReal.comp
      (π.continuous.comp ((char_cont (-k)).mul (continuous_const (y:=z)))))
    exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hr := h Complex.reCLM
  have hi := h Complex.imCLM
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at hr hi
  rw [← integral_mul_const,← integral_add hr (hi.mul_const _)]
  calc
    _ = ∫ _a : Box, z := by
      apply integral_congr_ae
      filter_upwards with a
      rw [mul_assoc,← mul_add,Complex.re_add_im,← mul_assoc,opposite,one_mul]
    _ = z := by simp

/-- A velocity eigenmode in the open spectral half-plane gives a real
slow state with a nonzero coefficient at the very same wave number. -/
theorem active_of_mode (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) (hi : representsSpace m T q γ i)
    {k : Wave} {z : ℂ} (hm : HasMode m (frequencyVector k) z) (hz : -z.re < γ) :
    ∃ x, active q (i x) k := by
  obtain ⟨ψ,hψ⟩ := hm
  let u := PlaneWave.vector hψ.1 k
  have hr : root T z 1 u := by
    rw [← Raw.same_root]
    obtain ⟨hd,he⟩ := Semigroup.hasDerivWithinAt_iff_generator.mp
      (PlaneWave.derivative hT hg G hψ)
    exact ⟨hd,sub_eq_zero.mpr he⟩
  have part (π : ℂ →L[ℝ] ℝ) : ∃ x, ∀ᵐ v : Velocity, coefficient q (i x) k v =
      ∫ a, character k a * ↑(π (character (-k) a * ψ v)) := by
    obtain ⟨x,hx⟩ := hi.2 (fun s => π (actual m u s))
      (Submodule.subset_span ⟨z,by linarith,1,u,hr,π,rfl⟩)
    have he : ∀ᵐ v : Velocity, ∀ᵐ a : Box,
        density q (i x) (a,v) = π (character (-k) a * ψ v) := by
      apply Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Velocity))
        (ν:=(volume : Measure Box))
        (p:=fun w => density q (i x) w.swap = π (character (-k) w.2 * ψ w.1))
      filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx,
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          (PlaneWave.displays hψ.1 k)] with w hw hv
      exact hw.trans (congrArg π hv)
    refine ⟨x,?_⟩
    filter_upwards [he] with v hv
    apply integral_congr_ae
    filter_upwards [hv] with a ha
    rw [ha]
  obtain ⟨x,hx⟩ := part Complex.reCLM
  obtain ⟨y,hy⟩ := part Complex.imCLM
  by_contra hn
  have hn' (b : E) : ∀ᵐ v, coefficient q (i b) k v = 0 :=
    not_not.mp (fun h => hn ⟨b,h⟩)
  apply hψ.2.1
  filter_upwards [hx,hy,hn' x,hn' y] with v hx' hy' h1 h2
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at hx' hy'
  rw [← recover_profile k (ψ v),← hx',← hy',h1,h2,zero_mul,add_zero]

/-- Exact support criterion for the real space in Theorem 2.1.
Generalized roots do not introduce any additional wave numbers. -/
theorem active_iff_mode (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (hq : 0 ≤ q) (hbar : bar < minRate m)
    (hc : Spectrum.cut T bar γ) (hi : representsSpace m T q γ i) (k : Wave) :
    (∃ x, active q (i x) k) ↔ ∃ z, HasMode m (frequencyVector k) z ∧ -z.re < γ := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hf,⟨U⟩⟩ := model hT hA hB hg G riesz hq hbar hc hi slices
    obtain ⟨L,hL⟩ := decomposes_of_grad hA hB hg
    obtain ⟨D⟩ := U.modes one_pos hL x k
    exact active_eigen hA hB hg D hx
  · rintro ⟨z,hm,hz⟩
    exact active_of_mode hT hg G hi hm hz

/-- The two radii in the printed form, with actual physical wave vector
2πk. Both boundary inequalities are inclusive. -/
def WaveBounds (q γ ρ b a : ℝ) (i : E →L[ℝ] Gas) : Prop :=
  ∀ k : Wave, k ≠ 0 →
    (‖frequencyVector k‖ ≤ b * Real.sqrt (γ*ρ) → ∃ x, active q (i x) k) ∧
    (a * Real.sqrt (γ*ρ) ≤ ‖frequencyVector k‖ → ∀ x, ¬ active q (i x) k)

theorem wave_bounds {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (hγ : 0 < γ)
    (hs : ∀ k : Wave, (∃ x, active q (i x) k) ↔
      ∃ z, HasMode m (frequencyVector k) z ∧ -z.re < γ)
    (hr : ∀ v : Velocity, v ≠ 0 →
      (b * ‖v‖^2 ≤ γ*m.mass → ∃ z, HasMode m v z ∧ -z.re < γ) ∧
      (γ*m.mass ≤ a * ‖v‖^2 → ∀ z, HasMode m v z → γ ≤ -z.re)) :
    WaveBounds q γ m.mass (Real.sqrt b)⁻¹ (Real.sqrt a)⁻¹ i := by
  intro k hk
  have hm := m.mass_pos
  have hne := norm_pos_iff.mp ((show 0 < 2 * Real.pi by positivity).trans_le
    (first_shell_min k hk))
  obtain ⟨hin,hout⟩ := hr _ hne
  constructor
  · intro h
    apply (hs k).mpr
    apply hin
    have hh := pow_le_pow_left₀ (by positivity) ((le_inv_mul_iff₀
      (Real.sqrt_pos.mpr hb)).mp h) 2
    rwa [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt (by positivity)] at hh
  · intro h x hx
    obtain ⟨z,hz,he⟩ := (hs k).mp ⟨x,hx⟩
    apply (hout _ z hz).not_gt he
    have hh := pow_le_pow_left₀ (by positivity) ((inv_mul_le_iff₀
      (Real.sqrt_pos.mpr ha)).mp h) 2
    rwa [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (by positivity)] at hh

end ExactFluid.SmallRegime
end
