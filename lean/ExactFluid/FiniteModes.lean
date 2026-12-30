-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.FiniteModes
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev Wave := Fin 3 → ℤ
def size (k : Wave) : ℝ := 2 * Real.pi * Real.sqrt (∑ i, (k i : ℝ)^2)
theorem modes (R : ℝ) : ∃ K : Finset Wave, ∀ k : Wave, size k < R → k ∈ K := by
  let M : ℤ := ⌈R / (2 * Real.pi)⌉
  have hM : R / (2 * Real.pi) ≤ (M : ℝ) := Int.le_ceil _
  refine ⟨Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M), ?_⟩
  intro k hk
  unfold size at hk
  have hs : Real.sqrt (∑ i, (k i : ℝ)^2) < (M : ℝ) := by
    refine lt_of_lt_of_le ?_ hM
    rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm]
    exact hk
  simp only [Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hsq : (k i : ℝ)^2 ≤ ∑ j, (k j : ℝ)^2 :=
    Finset.single_le_sum (f := fun j : Fin 3 => (k j : ℝ)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hi : |(k i : ℝ)| < (M : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact lt_of_le_of_lt (Real.sqrt_le_sqrt hsq) hs
  obtain ⟨hl, hu⟩ := abs_le.mp hi.le
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

end ExactFluid.FiniteModes
end
