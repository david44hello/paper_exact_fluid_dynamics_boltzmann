-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.FluidInverse
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem inverse_estimate (i : E →L[ℝ] F) (J : F →L[ℝ] G) (D : G →L[ℝ] E)
    (h : E → F) (s : Set E) (M : F)
    (hleft : ∀ x, D (J (i x)) = x)
    (L : ℝ) (hh : ∀ x ∈ s, ∀ y ∈ s, ‖h x - h y‖ ≤ L * ‖x - y‖)
    (hsmall : ‖D‖ * ‖J‖ * L ≤ 1/2)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    let f := fun z => M + i z + h z
    ‖x - y‖ ≤ 2 * ‖D (J (f x)) - D (J (f y))‖ ∧
    ‖f x - f y‖ ≤ 2 * (‖i‖ + L) * ‖D‖ * ‖J (f x) - J (f y)‖ := by
  intro f
  by_cases hxy : x = y
  · subst y
    simp
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hLip := hh x hx y hy
  have hL : 0 ≤ L := by
    by_contra! hneg
    exact (not_lt_of_ge ((norm_nonneg _).trans hLip))
      (mul_neg_of_neg_of_pos hneg hpos)
  have hdiff : f x - f y = i (x - y) + (h x - h y) := by
    dsimp only [f]
    rw [i.map_sub]
    abel
  have htel : D (J (f x)) - D (J (f y)) =
      (x - y) + D (J (h x - h y)) := by
    rw [← D.map_sub, ← J.map_sub, hdiff, J.map_add, D.map_add, hleft]
  have herr : ‖D (J (h x - h y))‖ ≤ 1 / 2 * ‖x - y‖ := by
    calc
      ‖D (J (h x - h y))‖ ≤ ‖D‖ * ‖J (h x - h y)‖ :=
        D.le_opNorm _
      _ ≤ ‖D‖ * (‖J‖ * ‖h x - h y‖) :=
        mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg _)
      _ = ‖D‖ * ‖J‖ * ‖h x - h y‖ := (mul_assoc _ _ _).symm
      _ ≤ ‖D‖ * ‖J‖ * (L * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hLip
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖D‖ * ‖J‖ * L * ‖x - y‖ := (mul_assoc _ _ _).symm
      _ ≤ 1 / 2 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hfirst : ‖x - y‖ ≤ 2 * ‖D (J (f x)) - D (J (f y))‖ := by
    have hbound : ‖x - y‖ ≤
        ‖D (J (f x)) - D (J (f y))‖ + ‖D (J (h x - h y))‖ := by
      rw [htel]
      simpa only [add_sub_cancel_right] using
        (norm_sub_le ((x - y) + D (J (h x - h y))) (D (J (h x - h y))))
    linarith only [hbound, herr]
  have hD : ‖D (J (f x)) - D (J (f y))‖ ≤
      ‖D‖ * ‖J (f x) - J (f y)‖ := by
    rw [← D.map_sub]
    exact D.le_opNorm _
  refine ⟨hfirst, ?_⟩
  calc
    ‖f x - f y‖ = ‖i (x - y) + (h x - h y)‖ := by rw [hdiff]
    _ ≤ ‖i (x - y)‖ + ‖h x - h y‖ := norm_add_le _ _
    _ ≤ ‖i‖ * ‖x - y‖ + L * ‖x - y‖ :=
      add_le_add (i.le_opNorm _) hLip
    _ = (‖i‖ + L) * ‖x - y‖ := (add_mul _ _ _).symm
    _ ≤ (‖i‖ + L) * (2 * ‖D (J (f x)) - D (J (f y))‖) :=
      mul_le_mul_of_nonneg_left hfirst (add_nonneg (norm_nonneg _) hL)
    _ ≤ (‖i‖ + L) * (2 * (‖D‖ * ‖J (f x) - J (f y)‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hD (by norm_num))
        (add_nonneg (norm_nonneg _) hL)
    _ = 2 * (‖i‖ + L) * ‖D‖ * ‖J (f x) - J (f y)‖ := by ring

end ExactFluid.FluidInverse
end
