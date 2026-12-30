-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.RieszReduction
public import ExactFluid.ManifoldTheorem

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit SplitBridge Spectrum MemoryPDE

/-- Finiteness is independent of the choice of the cutoff. Consequently,
every nonempty open interval contained in the allowed range contains an
admissible cutoff, even for gases of small mass. -/
theorem admissible_cut {m : Maxwell} {A B C q : ℝ}
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (g : GainLarge q m) (riesz : RieszReduction.SingleOperatorRiesz Space)
    {T : Flow} (hT : linearFlow m T) :
    (upperSpectrum T (ceilingRate g)).Finite ∧
    ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ ceilingRate g →
      ∃ γ ∈ Ioo s t, cut T (ceilingRate g) γ := by
  let D := ModeEnergy.data hT hg G
  have hA : D.evolution.Approximation := D.evolution.approximation_kinetic rfl
    (Flights.smoothing_kernels rfl D.transport (G.cutoffs (Raw.collisionMap_acts G)))
  obtain ⟨τ,ht,hτ⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (D.evolution.essential_growth hA (show ceilingRate g < D.evolution.ν from ceiling_lt g))).exists
  have hf := (RieszReduction.riesz_at (S:=D.evolution.S) riesz D.linear.1
    (ceiling_pos g).le ⟨τ,ht,hτ⟩ one_pos).1
  change (upperSpectrum (Raw.normalized T) (ceilingRate g)).Finite at hf
  unfold upperSpectrum at hf
  rw [Raw.same_eigen] at hf
  refine ⟨hf,?_⟩
  intro s t hs hst ht
  obtain ⟨γ,hγ,hn⟩ := (Set.Ioo_infinite hst).exists_notMem_finite
    (hf.image (fun z : ℂ => -z.re))
  refine ⟨γ,hγ,hs.trans_lt hγ.1,hγ.2.trans_le ht,?_⟩
  intro z hz h
  exact hn ⟨z,⟨hz,by linarith [hγ.2]⟩,by simpa using congrArg Neg.neg h⟩

/-- Theorem 2.1 with the single-operator decomposition as spectral
input. The physical evolution and arbitrarily small admissible cutoffs
exist before the graph is constructed. -/
theorem manifold_nonempty {m : Maxwell} {M : Gas} {A B C q : ℝ}
    (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M)
    (uniq : Manifold.FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszReduction.SingleOperatorRiesz Space) (brouwer : BrouwerFixedPoint) :
    0 < ceilingRate g ∧ (∃ T, linearFlow m T) ∧ ∀ T, linearFlow m T →
      (upperSpectrum T (ceilingRate g)).Finite ∧
      (∀ ε > (0:ℝ), ∃ γ, γ < ε ∧ cut T (ceilingRate g) γ) ∧
      ∀ γ, cut T (ceilingRate g) γ →
        (∀ z : ℂ, eigen T z → -γ < z.re → -z.re < γ) ∧ ManifoldAt R hm T γ := by
  obtain ⟨hp,he,h⟩ := theorem_2_1 R g hm uniq near hA hB hg G
    (rieszTheorem_of_singleOperatorRiesz riesz) brouwer
  refine ⟨hp,he,fun T hT => ?_⟩
  obtain ⟨hf,ha⟩ := admissible_cut hg G g riesz hT
  refine ⟨hf,?_,h T hT⟩
  intro ε hε
  obtain ⟨γ,hγ,hc⟩ := ha 0 (min ε (ceilingRate g)) le_rfl (lt_min hε hp) (min_le_right _ _)
  exact ⟨γ,hγ.2.trans_le (min_le_left _ _),hc⟩

end ExactFluid
end
