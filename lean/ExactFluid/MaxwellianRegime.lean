-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SmallTangent
public import ExactFluid.ConservedModes

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open Spectrum SpectralSplit ModeEnergy SlowGas.Modes

/-- Remark 2.8. Small mass, or a small product of mass and cutoff,
leaves only the conserved tangent. This conclusion applies to the same
graph and the same projection as the manifold theorem. -/
theorem maxwellian_regime (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (centered n) c)
    (riesz : RieszTheorem) (kato : Branches.Kato) :
    ∃ cStar α ρ₁ : ℝ, 0 < cStar ∧ 0 < α ∧ 0 < ρ₁ ∧
      ∀ m : Maxwell, m.temperature = n.temperature →
      ∀ (T : Flow), linearFlow m T →
      ∀ (q bar γ : ℝ), 6 < q → bar < minRate m → cut T bar γ → γ ≤ cStar * m.mass →
      (γ*m.mass ≤ α ∨ m.mass ≤ ρ₁) →
      Conservation.CollisionInvariants q → Conservation.CompanionBound q →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (M : Gas) (δ r : ℝ)
        (S : Box → E →ₗᵢ[ℝ] E) (h : E → Gas),
        (∀ x, P (i x) = x) → representsSpace m T q γ i →
        equilibrium q m M → FluidGraph q M i P δ r S h →
        Function.Injective (fun x => MatchedMaxwell.totals q (i x)) ∧
        (∃ d > (0:ℝ), d ≤ δ ∧ ∀ v ∈ graphSet M i h d, ∃ m', equilibrium q m' v) := by
  obtain ⟨C,G⟩ := rows (centered n)
  obtain ⟨f⟩ := Branches.hard_sphere hA hB (hg _) hc gap G kato
  obtain ⟨H⟩ := Branches.local_spectrum f hA hB (hg _) hc gap
  obtain ⟨d,α,ρ₁,hd,hα,hρ,hs⟩ := small_cut H
  obtain ⟨e,he,hr⟩ := slow_space_recovery n hA hB hg rows hc gap riesz
  refine ⟨min d e,α,ρ₁,lt_min hd he,hα,hρ,?_⟩
  intro m ht T hT q bar γ hq hb hcut hγ hsmall cons quad E _ _ _ i P M δ r S h hi hrep hm hgraph
  obtain ⟨K,hK⟩ := hr _ m.mass_pos
  obtain ⟨C',G'⟩ := rows m
  have hd' := hγ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m.mass_pos.le)
  have he' := hγ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m.mass_pos.le)
  have hj := hK m ht rfl T hT q bar γ hq hb hcut he' i (Function.LeftInverse.injective hi)
    hrep cons quad
  have hinj := totals_injective hT hA hB (hg m) G' riesz hq hb hcut hrep hj
    (hs m ht γ hcut.1 hd' hsmall)
  obtain ⟨b,hb⟩ := MaxwellResidual.realizes_of_injective hq hm hgraph hi hinj
  exact ⟨hinj,Thermal.maxwellians_only b hq hm hb hgraph hi⟩

end ExactFluid
end
