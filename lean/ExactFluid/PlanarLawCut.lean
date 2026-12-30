-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FluidManifold
public import ExactFluid.SmallCut

@[expose] public section

/-!
# A nonempty interval of fluid cutoffs for each positive mass

Use dissipation at zero wave
number and the coercive bound on the other shells. This does not require
the analytic branches of Proposition 2.9.
-/

noncomputable section
namespace ExactFluid.PlanarLaw
open MeasureTheory ModeEnergy SlowGas.Modes SpectralSplit
open scoped RealInnerProductSpace

/-- At zero wave number a mode of strictly positive decay has zero
macroscopic projection, so the microscopic gap applies directly. -/
private theorem zero_wave {m : Maxwell} (hm : m.mean = 0) {c : ℝ}
    (hc : 0 < c) (gap : Grad m c) {z : ℂ} (hz : HasMode m (axis 0) z)
    (hdecay : 0 < -z.re) : c * minRate m ≤ -z.re := by
  have haxis : axis 0 = 0 := by
    ext j
    fin_cases j <;> rfl
  rw [haxis] at hz
  obtain ⟨u,y,T,hu,hL,ht,he⟩ := from_profile hm 0 z hz
  have hT : T = 0 := by
    apply Lp.ext
    filter_upwards [ht] with v hv
    simp [hv]
  rw [hT,sub_zero] at he
  subst y
  have hd := gap.dissipation hc.le (le_refl _)
  have hproj := hL.macro_orthogonal (mul_pos hc (minRate_pos m)) hd (project_mem m u)
  have hp : inner ℂ (project m u) u = inner ℂ (project m u) (project m u) := by
    have hs := (macroSpace m).inner_starProjection_left_eq_right (project m u) u
    change inner ℂ (project m (project m u)) u = inner ℂ (project m u) (project m u) at hs
    have hf : project m (project m u) = project m u :=
      Submodule.starProjection_eq_self_iff.mpr (project_mem m u)
    rwa [hf] at hs
  rw [real_pairing,inner_smul_right,hp,inner_self_eq_norm_sq_to_K] at hproj
  have heq : z.re * ‖project m u‖ ^ 2 = 0 := by simpa [sq] using hproj
  have hzero : project m u = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (by linarith)))
  have h := hd _ _ hL
  rw [hzero,sub_zero,real_pairing,inner_smul_right,inner_self_eq_norm_sq_to_K] at h
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hu) 2)
  simpa [sq,neg_mul] using h

/-- Every positive mass has a positive lower bound for strictly positive
decay rates. The estimate is uniform in the choice of linear flow. -/
theorem rate_floor {m : Maxwell} {A B c C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ n, Physical.GradFormula n A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : Grad (Centered.unit m) c) :
    ∃ b > (0:ℝ), ∀ T, Spectrum.linearFlow m T →
      ∀ z, Spectrum.eigen T z → 0 < -z.re → b ≤ -z.re := by
  have hρ := m.mass_pos
  obtain ⟨L,d,hL,hd,hl⟩ := coercive_profile (m := centered m) rfl hA hB (hg _) hc gap
  let x := min (2 * Real.pi / m.mass) 1
  have hx : 0 < x := by unfold x; positivity
  have hν := minRate_pos (centered m)
  refine ⟨min (c * minRate (centered m)) (d / (L + 2*L)^2 * x^2) * m.mass,
    by positivity,?_⟩
  intro T hT z hz hdecay
  have hne : z ≠ 0 := by
    rintro rfl
    simp at hdecay
  obtain ⟨k,hk⟩ := (eigenvalue_iff m z).mp (fourier_eigen hT hA hB (hg m) G hz)
  obtain ⟨w,hw,_,he⟩ := spectral_member (frame m) hne hk
  apply (le_div_iff₀ hρ).mp
  rw [he]
  by_cases hk0 : k = 0
  · have hn : ‖frequencyVector k‖ / m.mass = 0 := by
      rw [hk0,frequency_size]
      simp [FiniteModes.size]
    rw [hn] at hw
    exact (min_le_left _ _).trans
      (zero_wave (m := centered m) rfl hc gap hw ((div_pos hdecay hρ).trans_eq he))
  · have hr := div_nonneg (norm_nonneg (frequencyVector k)) hρ.le
    have hxk : x ≤ ‖frequencyVector k‖ / m.mass :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_right (first_shell_min k hk0) hρ.le)
    exact (min_le_right _ _).trans (Slow.Spectral.coercive_gap hL hL.le hd
      (hl _ hr w hw) hx (min_le_right _ _) (hxk.trans (le_add_of_nonneg_left (norm_nonneg w))))

/-- All sufficiently small positive cutoffs work, even for a fixed small mass. -/
theorem small_cuts {m : Maxwell} {A B c C bar cap : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ n, Physical.GradFormula n A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : Grad (Centered.unit m) c) (hb : 0 < bar) (hs : 0 < cap) :
    ∃ ε > (0:ℝ), ∀ T, Spectrum.linearFlow m T → ∀ γ > (0:ℝ), γ < ε →
      Spectrum.cut T bar γ ∧ γ ≤ cap := by
  obtain ⟨b,hpos,hfloor⟩ := rate_floor hA hB hg G hc gap
  refine ⟨min (min bar cap) b,by positivity,?_⟩
  intro T hT γ hγ hε
  obtain ⟨hu,hlt⟩ := lt_min_iff.mp hε
  refine ⟨⟨hγ,(lt_min_iff.mp hu).1,?_⟩,(lt_min_iff.mp hu).2.le⟩
  intro z hz he
  have h := hfloor T hT z hz (by linarith)
  linarith

end ExactFluid.PlanarLaw
end
