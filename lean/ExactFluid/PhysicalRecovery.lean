-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.GradEvolution
public import ExactFluid.Centered

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Spectrum SpectralSplit ExactFluid.Semigroup

variable {m : Maxwell} {T : Flow} {A B C q γ bar : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E →L[ℝ] Gas}

/-- Real spectral coordinates need not be orthonormal in the ambient
space. The representation by the generalized eigenfunctions suffices. -/
theorem real_lift {ν : ℝ} (hc : Raw.Conclusion m T q ν bar γ)
    (hi : representsSpace m T q γ i) :
    FiniteDimensional ℂ (slowSpace T γ) ∧
    ∀ x, ∃ y : slowSpace T γ, IsReal y.val ∧
      density q (i x) =ᵐ[volume] physical m y.val := by
  obtain ⟨_,P,_,_,he,_,Q,a,b,_,_,_,_,hQ,hs,_⟩ := hc
  have heq : Raw.normalized (flow P.S) = Raw.normalized T := by
    funext t
    exact LinearMap.ext (he (max 0 t) (le_max_left _ _))
  have hsg : slowGenerators m T γ = slowGenerators m (flow P.S) γ := by
    rw [← Raw.same_generators m T γ,← heq,Raw.same_generators]
  constructor
  · rw [← hs]
    exact Q.finite
  intro x
  obtain ⟨g,hg,hx⟩ := hi.1 x
  rw [hsg] at hg
  obtain ⟨j,_,hj,hj'⟩ := hQ.identification
  obtain ⟨y,hy⟩ := hj'.2 g hg
  obtain ⟨h₁,h₂⟩ := mem_realSlow.mp y.property
  rw [hs] at h₁
  exact ⟨⟨y.val,h₁⟩,h₂,hx.trans (hy.symm.trans (hj y))⟩

theorem model (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (hq : 0 ≤ q)
    (hbar : bar < minRate m) (hc : cut T bar γ)
    (hi : representsSpace m T q γ i)
    (slices : ∀ k, ∃ J, Slice k J) :
    FiniteDimensional ℂ (slowSpace T γ) ∧
      Nonempty (FourierModel m q 1 γ i (slowSpace T γ)) := by
  obtain ⟨hf,hr⟩ := real_lift (homogeneous_split hT hg G riesz hq hbar hc) hi
  obtain ⟨L,hL,hl⟩ := restrict_generator T γ
  choose J hJ using slices
  choose u hu hv using hr
  refine ⟨hf,⟨⟨L,hl,fun k => (J k).toLinearMap.comp (slowSpace T γ).subtype,
    u,fun x k => (hJ k).represents (hu x) (hv x),?_⟩⟩⟩
  intro k x
  obtain ⟨hx,he⟩ := hL x
  obtain ⟨y,t,hy,ht,he'⟩ := ((hJ k).equation hT hA hB hg (Raw.collisionMap_acts G)
    (characteristic_formula hT hg G) ⟨x.val,hx⟩).2
  rw [he] at he'
  exact ⟨y,t,hy,ht,by simpa using he'⟩

end ModeEnergy

end ExactFluid
end
