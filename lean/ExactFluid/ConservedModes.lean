-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TorusSpectrum
public import ExactFluid.MatchedMaxwell
public import ExactFluid.SmallCut

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Fluid SlowGas.Modes Spectrum SpectralSplit

variable {q γ : ℝ} {m : Maxwell} {A B : ℝ} {g : Gas} {k : Wave}

theorem active_eigen (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (D : ModeEnergy.Mode m q 1 γ g k) (ha : active q g k) :
    ∃ z : ℂ, HasMode m (frequencyVector k) z ∧ -z.re < γ := by
  have hn : D.initial ≠ 0 := fun h => D.represents.ne_zero ha (congrArg Subtype.val h)
  let : Nontrivial D.space := ⟨D.initial,0,hn⟩
  let := D.finite
  obtain ⟨z,hz⟩ := D.A.exists_eigenvalue
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  obtain ⟨L,V,hL,hV,he⟩ := D.graph x
  rw [hx.apply_eq_smul] at he
  rw [wave,inv_one,one_smul] at hV
  obtain ⟨hd,h⟩ := Branches.in_domain hA hB hg hL
  have hx' : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨z,Branches.to_profile hA hB hg hx' ⟨hd,?_⟩,by simpa using D.slow z hz⟩
  change z • x.val = L-V at he
  rw [he]
  filter_upwards [Lp.coeFn_sub L V,h,hV] with v hv hl ht
  rw [hv,Pi.sub_apply,hl,ht]
  ring

theorem zero_moment (q : ℝ) (g : Gas) (j : Fin 5) :
    momentAt q g 0 j = ↑(MatchedMaxwell.totals q g j) := by
  unfold momentAt MatchedMaxwell.totals
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  simp [character]

theorem inactive_moment (hq : 6 < q) (ha : ¬active q g k) (j : Fin 5) :
    momentAt q g k j = 0 := by
  rw [moment_eq_integral hq]
  apply integral_eq_zero_of_ae
  filter_upwards [not_not.mp ha] with v hv
  rw [hv,mul_zero,Pi.zero_apply]

theorem totals_injective {T : Flow} {C bar : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E →L[ℝ] Gas}
    {K : Finset Wave} (hT : linearFlow m T)
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) (riesz : RieszTheorem) (hq : 6 < q)
    (hbar : bar < minRate m) (hc : cut T bar γ) (hi : representsSpace m T q γ i)
    (hr : Centered.Recovery q K i)
    (hs : ∀ k : Wave, k ≠ 0 → ∀ z, HasMode m (frequencyVector k) z → γ ≤ -z.re) :
    Function.Injective (fun x => MatchedMaxwell.totals q (i x)) := by
  obtain ⟨hf,⟨U⟩⟩ := model hT hA hB hg G riesz (by linarith) hbar hc hi slices
  obtain ⟨L,hL⟩ := decomposes_of_grad hA hB hg
  have hz (x : E) (k : Wave) (hk : k ≠ 0) (j : Fin 5) : momentAt q (i x) k j = 0 := by
    apply inactive_moment hq _ j
    intro ha
    obtain ⟨D⟩ := U.modes one_pos hL x k
    obtain ⟨z,hm,h⟩ := active_eigen hA hB hg D ha
    exact (hs k hk z hm).not_gt h
  intro x y he
  apply hr.2.1
  funext k j
  change momentAt q (i x) k.val j = momentAt q (i y) k.val j
  rcases eq_or_ne k.val 0 with h|h
  · rw [h,zero_moment,zero_moment,show MatchedMaxwell.totals q (i x) = _ from he]
  rw [hz x _ h,hz y _ h]

end ModeEnergy

end ExactFluid
end
