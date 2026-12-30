-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.Denominator
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
theorem ae_ne_zero (ν : V → ℝ) (a b k : ℝ) (hk : 0 < k) :
    ∀ᵐ v : V, (↑(ν v - a) : ℂ) + ↑(k * (v 0 - b)) * Complex.I ≠ 0 := by
  let s : AffineSubspace ℝ V :=
    ⟨{v : V | v 0 = b}, by
      intro c x y z hx hy hz
      change x 0 = b at hx
      change y 0 = b at hy
      change z 0 = b at hz
      change c * (x 0 - y 0) + z 0 = b
      rw [hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  have hs : s ≠ ⊤ := by
    intro h
    let w : V := WithLp.toLp 2 (fun _ : Fin 3 => b + 1)
    have hw : w ∈ s := by
      rw [h]
      simp
    change b + 1 = b at hw
    linarith
  have hnull : volume (s : Set V) = 0 := by
    apply Measure.addHaar_affineSubspace
    exact hs
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro v hv
  simp only [Set.mem_ofPred_eq, not_not] at hv
  have him := congrArg Complex.im hv
  have hprod : k * (v 0 - b) = 0 := by
    simpa using him
  change v 0 = b
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hk.ne')

end ExactFluid.Denominator
end
