-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveRowsGrad
public import ExactFluid.TheoremFour

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open HighFrequency ExactFluid.Semigroup

/-- Theorem 4.1 and Remark 4.2 with the positive polynomial row proved
from the unit instance of the signed Grad formula and the companion bounds.
The Gaussian row bound and the large-velocity estimate remain unchanged. -/
theorem theorem_4_1_of_gradFormula (A B : ℝ)
    (hA : A = (2 * Real.pi) ^ (-(3 / 2 : ℝ))) (hB : 0 < B)
    (hGrad : ∀ m, Physical.GradFormula m A B)
    (R : ∀ q > (6 : ℝ), MemoryPDE.R1 q)
    (rows : gradRows (gradKernel A B))
    (gain : ∀ q > (6:ℝ), MemoryPDE.GainLarge q Frequency.unitMaxwell) :
    ∃ k₀ > (0:ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      (∀ z : ℂ, ∀ u : Y₀, Physical.boltzmannGraph m k u (z • u) → u = 0) ∧
      (∀ T : ℝ → Module.End ℂ Y₀, IsContinuousSemigroup T ∧
        (∀ x : (generator T).domain, Physical.boltzmannGraph m k x (generator T x)) →
        (∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥) ∧
        ¬ ∃ V : Submodule ℂ Y₀, Module.finrank ℂ V = 5 ∧
          ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) ∧
      (∀ q > (6 : ℝ),
        (∀ z : ℂ, ∀ f : Velocity → ℂ, PolyPhysical.Decay q f →
          PolyPhysical.Eigen m k A B z f → ∀ᵐ v, f v = 0) ∧
        ∀ E : Submodule ℂ PolyFlow.State, FiniteDimensional ℂ E →
          (∀ x ∈ E, PolyPhysical.Decay q x) →
          ∀ S : ℝ → Module.End ℂ E,
            (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) →
            (∀ x : E, PolyPhysical.IsMild m k A B x (fun t => S t x)) → E = ⊥) := by
  have ha : 0 < A := by rw [hA]; positivity
  exact theorem_4_1 A B ha hB hGrad
    (positiveGrad_of_gradFormula hA hB.le (hGrad Frequency.unitMaxwell) R) rows gain


end ExactFluid
end
