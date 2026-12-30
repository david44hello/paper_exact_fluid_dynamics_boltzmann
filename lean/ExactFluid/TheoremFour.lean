-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PolyPhysical
public import ExactFluid.TailRows
public import ExactFluid.HydroRange

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open HighFrequency ExactFluid.Semigroup

/-- The same threshold works in the Gaussian Hilbert space and for every
polynomial weight in Remark 4.2. The constants of the two parts of the
Grad representation are independent of the gas and of q. -/
theorem theorem_4_1 (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hGrad : ∀ m, Physical.GradFormula m A B)
    (positive : positiveGrad A B) (rows : gradRows (gradKernel A B))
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
  obtain ⟨k₁,h₁,g⟩ := Physical.no_closure_of_gradFormula A B hA hB hGrad
  obtain ⟨k₂,_,p⟩ := PolyPhysical.polynomial_exclusion A B hA hB
  obtain ⟨k₃,_,l⟩ := PolyPhysical.polynomial_no_invariant A B hA hB
  refine ⟨max k₁ (max k₂ k₃),lt_of_lt_of_le h₁ (le_max_left _ _),?_⟩
  intro m k hk
  rw [max_mul_of_nonneg _ _ m.mass_pos.le, max_mul_of_nonneg _ _ m.mass_pos.le,
    max_le_iff, max_le_iff] at hk
  refine ⟨(g m k hk.1).1,(g m k hk.1).2,?_⟩
  intro q hq
  obtain ⟨r⟩ := construct_rows hA hB hq positive rows (gain q hq)
  exact ⟨p m k hk.2.1 q hq r,l m k hk.2.2 q hq r⟩

end ExactFluid
end
