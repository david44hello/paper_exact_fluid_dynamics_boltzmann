-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.MomentCone
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem macro_exclusion (a b a' b' : ℝ → ℝ) (c η : ℝ)
    (hc : 0 < c) (he : 0 ≤ η) (hs : 4 * η ≤ c)
    (ha : ∀ t ≥ 0, 0 ≤ a t) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hd : ∀ t ≥ 0, 2*c*b t - 2*η*Real.sqrt (a t * b t) ≤ b' t)
    (he' : ∀ t ≥ 0, |a' t| ≤ 2*η*Real.sqrt (a t*b t)) :
    ∀ t ≥ 0, a t ≤ b t → c * (b t-a t) ≤ b' t - a' t := by
  intro t ht hab
  have hroot : Real.sqrt (a t * b t) ≤ b t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hb t ht, ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right hab (hb t ht)
  have ha' : a' t ≤ 2 * η * Real.sqrt (a t * b t) :=
    (le_abs_self (a' t)).trans (he' t ht)
  have hη := mul_le_mul_of_nonneg_left hroot he
  have hcb := mul_le_mul_of_nonneg_right hs (hb t ht)
  have hca := mul_nonneg hc.le (ha t ht)
  linarith only [hd t ht, ha', hη, hcb, hca]

end ExactFluid.MomentCone
end
