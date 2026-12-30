-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.RadialFreq
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

private lemma monotoneOn_Ici_of_hasDerivAt_nonneg
    (f f' : ℝ → ℝ)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hn : ∀ x ≥ 0, 0 ≤ f' x) :
    MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Ici (0 : ℝ) := interior_subset hx
    exact (hd x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ici (0 : ℝ) := interior_subset hx
    rw [(hd x hx').deriv]
    exact hn x hx'

private lemma hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sqrt (1 + y^2))
      (x / Real.sqrt (1 + x^2)) x := by
  have hq : HasDerivAt (fun y : ℝ => 1 + y^2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)
  have hs : HasDerivAt (fun y : ℝ => Real.sqrt (1 + y^2))
      ((2 * x) / (2 * Real.sqrt (1 + x^2))) x :=
    hq.sqrt (show 1 + x^2 ≠ 0 by positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at hs
  exact hs

/-- Frequency differences from the derivative bound. -/
theorem frequency (ν ν' : ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hd : ∀ r ≥ 0, HasDerivAt ν (ν' r) r)
    (hb : ∀ r ≥ 0, 0 ≤ ν' r ∧ ν' r ≤ C * (r / Real.sqrt (1 + r^2)))
    (r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Real.sqrt (1 + r^2) * |ν t - ν r| ≤ C * |t^2-r^2| := by
  let w : ℝ → ℝ := fun x => Real.sqrt (1 + x^2)
  have hw (x : ℝ) : 0 ≤ w x := Real.sqrt_nonneg _
  have hsq (x : ℝ) : (w x)^2 = 1 + x^2 :=
    Real.sq_sqrt (by positivity : 0 ≤ 1 + x^2)
  have hν : MonotoneOn ν (Ici 0) :=
    monotoneOn_Ici_of_hasDerivAt_nonneg ν ν' hd
      (fun x hx => (hb x hx).1)
  have hdiff : MonotoneOn (fun x => C * w x - ν x) (Ici 0) := by
    refine monotoneOn_Ici_of_hasDerivAt_nonneg _
      (fun x => C * (x / w x) - ν' x) ?_ ?_
    · intro x hx
      exact ((hasDerivAt_sqrt_one_add_sq x).const_mul C).sub (hd x hx)
    · intro x hx
      exact sub_nonneg.mpr (hb x hx).2
  have hbound (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a ≤ b) :
      |ν b - ν a| ≤ C * |w b - w a| := by
    have h₁ : ν a ≤ ν b := hν ha hb' hab
    have h₂ : C * w a - ν a ≤ C * w b - ν b := hdiff ha hb' hab
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    calc
      ν b - ν a ≤ C * (w b - w a) := by linarith only [h₂]
      _ ≤ C * |w b - w a| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hC.le
  have habs : |ν t - ν r| ≤ C * |w t - w r| := by
    rcases le_total r t with h | h
    · exact hbound r t hr ht h
    · rw [abs_sub_comm (ν t) (ν r), abs_sub_comm (w t) (w r)]
      exact hbound t r ht hr h
  have hfactor : t^2 - r^2 = (w t + w r) * (w t - w r) := by
    calc
      t^2 - r^2 = (w t)^2 - (w r)^2 := by
        rw [hsq t, hsq r]
        ring
      _ = (w t + w r) * (w t - w r) := by ring
  have heq : |t^2 - r^2| = (w t + w r) * |w t - w r| := by
    rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg (hw t) (hw r))]
  calc
    w r * |ν t - ν r| ≤ w r * (C * |w t - w r|) :=
      mul_le_mul_of_nonneg_left habs (hw r)
    _ ≤ (w t + w r) * (C * |w t - w r|) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hw t))
        (mul_nonneg hC.le (abs_nonneg _))
    _ = C * |t^2 - r^2| := by
      rw [heq]
      ring

end ExactFluid.RadialFreq
end
