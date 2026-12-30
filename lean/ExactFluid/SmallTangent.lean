-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MaxwellResidual

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MaxwellResidual
open MatchedMaxwell

variable {q δ γ : ℝ} {m : Maxwell} {M : Gas} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {A : Box → E →ₗᵢ[ℝ] E} {h : E → Gas}

/-- Differentiate the inclusion of the equilibrium family in the
manifold. Its five tangent directions must lie in the slow subspace. -/
theorem contains (hq : 6 < q) (hm : equilibrium q m M)
    (hg : FluidGraph q M i P δ γ A h) (hi : ∀ x, P (i x) = x) (v : Five) :
    i (P (embedding hq m M v)) = embedding hq m M v := by
  obtain ⟨F,d,C,hd,_,h0,hF,hmatch⟩ := five_dimensional hq hm
  let u := fun x => F x - M
  have hu : HasFDerivAt u (embedding hq m M) 0 := hF.hasFDerivAt.sub_const M
  have hp : HasFDerivAt (fun x => P (u x)) (P.comp (embedding hq m M)) 0 :=
    P.hasFDerivAt.comp 0 hu
  have hz : HasFDerivAt h (0 : E →L[ℝ] Gas) (P (u 0)) := by
    simp only [u,h0,sub_self,map_zero]
    rw [hasFDerivAt_iff_isLittleO]
    simpa [hg.section_zero] using hg.tangent
  have hsum := (i.hasFDerivAt.comp 0 hp).add (hz.comp 0 hp)
  obtain ⟨ε,hε,hmem⟩ := hg.equilibria
  have hclose : ∀ᶠ x in 𝓝 (0:Five), dist (F x) M < ε := by
    have hh := hF.hasFDerivAt.continuousAt
    exact (hh.dist continuousAt_const).eventually (gt_mem_nhds (by simpa [h0] using hε))
  have he : (fun x => i (P (u x)) + h (P (u x))) =ᶠ[𝓝 0] u := by
    filter_upwards [hclose,Metric.ball_mem_nhds (0:Five) hd] with x hx hx'
    obtain ⟨n,_,hn⟩ := (hmatch x (by simpa [Metric.mem_ball] using hx')).1
    obtain ⟨y,_,hy⟩ := hmem n (F x) hn hx
    have hu' : u x = i y + h y := by
      change M + i y + h y = F x at hy
      unfold u
      rw [← hy]
      abel
    rw [hu',map_add,hi,hg.fast,add_zero]
  have H := (hsum.congr_of_eventuallyEq he.symm).unique hu
  simpa using DFunLike.congr_fun H v

theorem realizes_of_injective (hq : 6 < q) (hm : equilibrium q m M)
    (hg : FluidGraph q M i P δ γ A h) (hi : ∀ x, P (i x) = x)
    (hinj : Function.Injective (fun x => totals q (i x))) :
    ∃ c : Thermal.Coefficients E, c.realizes m q i := by
  let j := (slow hq).comp i
  let c := coefficients q m M
  refine ⟨⟨c.a.comp j,c.b.comp j,c.d.comp j⟩,fun x => ?_⟩
  have he : embedding hq m M (j x) = i x := by
    have ht := contains hq hm hg hi (j x)
    have hh : P (embedding hq m M (j x)) = x := by
      apply hinj
      dsimp only
      rw [ht,show embedding hq m M (j x) = projection hq m M (i x) from embedding_slow hq m M _]
      rw [← momentMap_apply hq,← momentMap_apply hq,projection_moments hq hm]
    rwa [hh,eq_comm] at ht
  simpa only [he] using! embedding_realized hq m M (j x)

end MaxwellResidual

end ExactFluid
end
