-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.RieszReductionGenerator
public import ExactFluid.RieszReductionTime

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

/-!
# Reduction of the semigroup Riesz theorem

The only external input is `RieszReduction.SingleOperatorRiesz Spectrum.Space`,
the closed-exterior decomposition of one bounded operator with a compact
approximant. See `RieszReductionOperator` for its precise statement and reference.

`RieszReductionTime` passes from the given time to powers at any positive time.
`RieszReductionOperator` passes back from that power to its base and proves
commutation with the entire commutant. `RieszReductionGenerator` identifies the
two generator cutoffs and lifts eigenvalues at every positive time. Here we extend the
inverse on the exterior summand and treat the remaining spectrum.
-/

open ExactFluid.Semigroup ExactFluid.Spectrum
namespace RieszReduction

variable {S : CFlow} {bar γ : ℝ}

/-- Lemma 2.3 at an arbitrary positive time τ. A compact approximation at
*one* positive time suffices for all τ. The boundary is retained throughout. -/
theorem riesz_at (riesz : SingleOperatorRiesz Space)
    (law : IsContinuousSemigroup (flow S)) (hb : 0 ≤ bar)
    (approx : ∃ t > (0:ℝ), ∃ K : Space →L[ℂ] Space, IsCompactOperator K ∧
      ‖S t - K‖ < Real.exp (-bar*t)) {τ : ℝ} (hτ : 0 < τ) :
    (upperSpectrum (flow S) bar).Finite ∧
    ∃ D : Decomposition (S τ) (Real.exp (-bar*τ)),
      (∀ s ≥ 0, ∀ x, D.P (S s x) = S s (D.P x)) ∧
      D.V = Submodule.span ℂ {x | ∃ z : ℂ, -bar ≤ z.re ∧ ∃ n, root (flow S) z n x} ∧
      ∀ z : ℂ, Real.exp (-bar*τ) ≤ ‖z‖ →
        (z ∈ spectrum ℂ (S τ) ↔ ∃ w ∈ upperSpectrum (flow S) bar, z = Complex.exp (w * τ)) := by
  obtain ⟨D⟩ := (smallPower_at law hτ hb approx).decomposition (Real.exp_pos _).le riesz
  exact ⟨D.upper_finite hτ law,D,D.commute_flow hτ law,D.range_eq_closed hτ law,
    fun _ => D.spectrum_iff hτ law⟩

namespace Decomposition

/-- Keep the actual Riesz projection when passing to the paper's splitting. -/
theorem splitting (D : Decomposition (S 1) (Real.exp (-γ*1)))
    (law : IsContinuousSemigroup (flow S)) (hc : cut (flow S) bar γ) :
    ∃ Q : Splitting S γ, Q.proj = D.P := by
  obtain ⟨J,hJ,hL,hR⟩ := D.inverse (Real.exp_pos _)
  have he := D.range_eq_slowSpace zero_lt_one law hc
  refine ⟨⟨D.P,J,?_,?_,?_,D.commute_flow zero_lt_one law,?_,hL,hR⟩,rfl⟩
  · rw [← he]
    exact D.finite
  · rw [← he]
    exact D.mem
  · rw [← he]
    exact D.fix
  · rw [← he]
    exact hJ

/-- Nonzero spectrum of J is point spectrum since J has finite rank.
The eigenvalue is inverted before lifting to the generator. -/
theorem inverse_spectrum (D : Decomposition (S 1) (Real.exp (-γ*1)))
    (law : IsContinuousSemigroup (flow S)) (hc : cut (flow S) bar γ)
    (Q : Splitting S γ) (z : ℂ) (hz : z ∈ spectrum ℂ Q.J) (hn : z ≠ 0) :
    ∃ w : ℂ, eigen (flow S) w ∧ -γ < w.re ∧ z = Complex.exp (-w) := by
  have := Q.finite
  have hJ : IsCompactOperator Q.J := compact_range Q.inv_mem
  obtain ⟨x,hx⟩ := ((hJ.hasEigenvalue_iff_mem_spectrum hn).mpr hz).exists_hasEigenvector
  have he : Q.J x = z • x := hx.apply_eq_smul
  have hmem : x ∈ slowSpace (flow S) γ := by
    have hm := (slowSpace (flow S) γ).smul_mem z⁻¹ (Q.inv_mem x)
    rwa [he,inv_smul_smul₀ hn] at hm
  have he' : S 1 x = z⁻¹ • x := by
    have h := Q.right x
    rw [he,map_smul,Q.fix x hmem] at h
    exact (inv_smul_smul₀ hn (S 1 x)).symm.trans (congrArg (fun y => z⁻¹ • y) h)
  have hv : x ∈ D.V := by rwa [D.range_eq_slowSpace zero_lt_one law hc]
  obtain ⟨w,hw,hr,heq⟩ := D.lift_eigen zero_lt_one law (D.outer _ x hv hx.2 he') hx.2 he'
  refine ⟨w,hw,lt_of_le_of_ne hr (hc.2.2 w hw).symm,?_⟩
  rw [Complex.ofReal_one,mul_one] at heq
  rw [Complex.exp_neg,← heq,inv_inv]

/-- The fast operator acts as the time-one map on its nonzero eigenvectors.
Applying the single-operator result to the finite rank perturbation rules
out any other exterior spectrum. -/
theorem fast_spectrum (D : Decomposition (S 1) (Real.exp (-γ*1)))
    (U : Decomposition (S 1) (Real.exp (-bar*1)))
    (law : IsContinuousSemigroup (flow S)) (Q : Splitting S γ) (hp : Q.proj = D.P)
    (F : Decomposition Q.fast (Real.exp (-bar*1)))
    (z : ℂ) (hz : z ∈ spectrum ℂ Q.fast) (hr : Real.exp (-bar) < ‖z‖) :
    ∃ w : ℂ, eigen (flow S) w ∧ w.re ≤ -γ ∧ z = Complex.exp w := by
  rw [← mul_one (-bar)] at hr
  obtain ⟨x,hx,he⟩ := F.exists_eigen hz hr.le
  have hn : z ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hr)
  change S 1 (x - Q.proj x) = z • x at he
  rw [hp] at he
  have hp₀ : D.P x = 0 := by
    have h := congrArg D.P he
    rw [D.comm,D.sub_mem,map_zero,map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hn
  rw [hp₀,sub_zero] at he
  have hs : ‖z‖ < Real.exp (-γ*1) := lt_of_not_ge fun h => hx (D.inner z h x hp₀ he)
  obtain ⟨w,hw,_,heq⟩ := U.lift_eigen zero_lt_one law hr.le hx he
  rw [Complex.ofReal_one,mul_one] at heq
  rw [heq,Complex.norm_exp,Real.exp_lt_exp,mul_one] at hs
  exact ⟨w,hw,hs.le,heq⟩

end Decomposition

theorem smallPower_fast (Q : Splitting S γ) {r : ℝ}
    (h : SmallPower (S 1) r) : SmallPower Q.fast r := by
  have := Q.finite
  have hp : IsCompactOperator Q.proj := compact_range Q.mem
  apply h.perturb
  have he : S 1 - Q.fast = S 1 * Q.proj := by
    change S 1 - S 1 * (1 - Q.proj) = _
    rw [mul_sub,mul_one,sub_sub_cancel]
  rw [he]
  exact hp.clm_comp (S 1)

end RieszReduction

open RieszReduction

/-- Lemma 2.3, first paragraph. The hypothesis is solely about one bounded
operator. All semigroup, generator and time-one conclusions are proved here. -/
theorem rieszTheorem_of_singleOperatorRiesz (riesz : SingleOperatorRiesz Space) :
    RieszTheorem := by
  intro S bar γ law approx hc
  have hb := Real.exp_pos (-bar*1)
  have hg := Real.exp_pos (-γ*1)
  have H := smallPower_at law zero_lt_one (hc.1.trans hc.2.1).le approx
  obtain ⟨U⟩ := H.decomposition hb.le riesz
  have Hγ := H.mono hb.le (s := Real.exp (-γ*1)) (by
    rw [Real.exp_le_exp,mul_one,mul_one]; exact neg_le_neg hc.2.1.le)
  obtain ⟨D⟩ := Hγ.decomposition hg.le riesz
  obtain ⟨Q,hp⟩ := D.splitting law hc
  obtain ⟨F⟩ := (smallPower_fast Q H).decomposition hb.le riesz
  exact ⟨U.upper_finite zero_lt_one law,Q,D.inverse_spectrum law hc Q,D.fast_spectrum U law Q hp F⟩

end ExactFluid.SpectralSplit
end
