-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.DuhamelSmall
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem absorb (a B ε : ℝ) (_hB : 0 ≤ B) (_he : 0 ≤ ε) (hs : ε ≤ 1/2)
    (g : ℝ → ℝ) (T : ℝ) (ht : 0 ≤ T)
    (hb : ∃ C, ∀ t ∈ Icc 0 T, g t ≤ C)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ g t)
    (h : ∀ t ∈ Icc 0 T, ∀ M ≥ 0, (∀ s ∈ Icc 0 t, Real.exp (a*s)*g s ≤ M) →
      g t ≤ Real.exp (-a*t)*B + ε*Real.exp (-a*t)*M) :
    g T ≤ 2 * B * Real.exp (-a*T) := by
  obtain ⟨C, hC⟩ := hb
  let f : ℝ → ℝ := fun t => Real.exp (a*t) * g t
  let S : Set ℝ := f '' Icc 0 T
  have hT : T ∈ Icc (0 : ℝ) T := ⟨ht, le_rfl⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, f t ∈ S := by
    intro t ht'
    exact ⟨t, ht', rfl⟩
  have hne : S.Nonempty := ⟨f T, hmem T hT⟩
  have hbound : BddAbove S := by
    refine ⟨Real.exp (|a| * T) * C, ?_⟩
    intro y hy
    rcases hy with ⟨t, ht', rfl⟩
    have hexp : Real.exp (a*t) ≤ Real.exp (|a| * T) := by
      exact Real.exp_le_exp.mpr
        (mul_le_mul (le_abs_self a) ht'.2 ht'.1 (abs_nonneg a))
    exact mul_le_mul hexp (hC t ht') (hg t ht') (Real.exp_pos _).le
  let M : ℝ := sSup S
  have hf : ∀ t ∈ Icc (0 : ℝ) T, f t ≤ M := by
    intro t ht'
    exact le_csSup hbound (hmem t ht')
  have hM : 0 ≤ M := by
    have hfT : 0 ≤ f T := mul_nonneg (Real.exp_pos _).le (hg T hT)
    exact hfT.trans (hf T hT)
  have hcancel : ∀ t : ℝ, Real.exp (a*t) * Real.exp (-a*t) = 1 := by
    intro t
    rw [← Real.exp_add, show a*t + -a*t = 0 by ring, Real.exp_zero]
  have hineq : M ≤ B + ε * M := by
    refine csSup_le hne ?_
    intro y hy
    rcases hy with ⟨t, ht', rfl⟩
    have hgt := h t ht' M hM (by
      intro s hs'
      exact hf s ⟨hs'.1, hs'.2.trans ht'.2⟩)
    calc
      f t ≤ Real.exp (a*t) *
          (Real.exp (-a*t)*B + ε*Real.exp (-a*t)*M) :=
        mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
      _ = (Real.exp (a*t) * Real.exp (-a*t)) * (B + ε * M) := by
        ring
      _ = B + ε * M := by rw [hcancel t, one_mul]
  have hM' : M ≤ 2 * B := by
    linarith only [hineq, mul_le_mul_of_nonneg_right hs hM]
  calc
    g T = (Real.exp (a*T) * Real.exp (-a*T)) * g T := by
      rw [hcancel T, one_mul]
    _ = f T * Real.exp (-a*T) := by
      dsimp only [f]
      ring
    _ ≤ 2 * B * Real.exp (-a*T) :=
      mul_le_mul_of_nonneg_right ((hf T hT).trans hM') (Real.exp_pos _).le

end ExactFluid.DuhamelSmall
end
