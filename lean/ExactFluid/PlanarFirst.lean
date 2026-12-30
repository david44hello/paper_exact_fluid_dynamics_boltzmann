-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PlanarFirst
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem no_short (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    2 * Real.pi ≤ 2 * Real.pi * Real.sqrt (∑ i, (k i : ℝ)^2) := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hsq : (1 : ℤ) ≤ (k i)^2 := by
    have h₀ := sq_nonneg (k i)
    have h₁ := pow_ne_zero 2 hi
    omega
  have hsum : (1 : ℝ) ≤ ∑ j, (k j : ℝ)^2 := by
    calc
      (1 : ℝ) ≤ (k i : ℝ)^2 := by exact_mod_cast hsq
      _ ≤ ∑ j, (k j : ℝ)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ))
          (Finset.mem_univ i)
  have hsqrt := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_one] at hsqrt
  exact le_mul_of_one_le_right (by positivity) hsqrt

end ExactFluid.PlanarFirst
end
