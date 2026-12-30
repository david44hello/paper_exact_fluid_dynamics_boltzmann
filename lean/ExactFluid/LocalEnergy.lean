-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.LocalEnergy
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem local_decay (E E' : ℝ → ℝ) (l : ℝ)
    (h : ∀ t ≥ 0, HasDerivWithinAt E (E' t) (Set.Ici 0) t)
    (hd : ∀ t ≥ 0, E' t ≤ -2*l*E t) (t : ℝ) (ht : 0 ≤ t) :
    E t ≤ Real.exp (-2*l*t)*E 0 := by
  let F : ℝ → ℝ := fun x => Real.exp (2*l*x) * E x
  let F' : ℝ → ℝ := fun x =>
    Real.exp (2*l*x) * (2*l) * E x + Real.exp (2*l*x) * E' x
  have hF : ∀ x ≥ 0, HasDerivWithinAt F (F' x) (Set.Ici 0) x := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ => 2*l*y) (2*l) x := by
      simpa using (hasDerivAt_id' x).const_mul (2*l)
    have he : HasDerivWithinAt (fun y : ℝ => Real.exp (2*l*y))
        (Real.exp (2*l*x) * (2*l)) (Set.Ici 0) x :=
      hlin.exp.hasDerivWithinAt
    exact he.mul (h x hx)
  have hFi : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt F (F' x) x := by
    intro x hx
    have hx0 : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
    exact (hF x hx0).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  have hanti : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      exact (hF x hx).continuousWithinAt
    · intro x hx
      exact (hFi x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
      rw [(hFi x hx).deriv]
      dsimp only [F']
      linarith only [mul_le_mul_of_nonneg_left (hd x hx0)
        (Real.exp_pos (2*l*x)).le]
  have hle : Real.exp (2*l*t) * E t ≤ E 0 := by
    simpa [F] using hanti
      (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
      (show t ∈ Set.Ici (0 : ℝ) from ht) ht
  calc
    E t = Real.exp (-2*l*t) * (Real.exp (2*l*t) * E t) := by
      rw [← mul_assoc, ← Real.exp_add,
        show -2*l*t + 2*l*t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2*l*t) * E 0 :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

theorem coercive (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ l > (0:ℝ), ∀ W X Y P D : ℝ, 0 ≤ X → 0 ≤ P → W ≤ 2*(X+Y) → Y ≤ C*P →
      c*X ≤ D → l*W ≤ D+P := by
  let m := min c (1/C)
  have hm : 0 < m := lt_min hc (one_div_pos.mpr hC)
  have hmc : m ≤ c := min_le_left _ _
  have hmC : m * C ≤ 1 :=
    (le_div_iff₀ hC).mp (min_le_right c (1/C))
  refine ⟨m/2, half_pos hm, ?_⟩
  intro W X Y P D hX hP hW hY hD
  have hX' : m * X ≤ D :=
    (mul_le_mul_of_nonneg_right hmc hX).trans hD
  have hY' : m * Y ≤ P := by
    calc
      m * Y ≤ m * (C * P) := mul_le_mul_of_nonneg_left hY hm.le
      _ = (m * C) * P := (mul_assoc _ _ _).symm
      _ ≤ 1 * P := mul_le_mul_of_nonneg_right hmC hP
      _ = P := one_mul _
  calc
    m/2 * W ≤ m/2 * (2*(X+Y)) :=
      mul_le_mul_of_nonneg_left hW (half_pos hm).le
    _ = m * X + m * Y := by ring
    _ ≤ D + P := add_le_add hX' hY'

end ExactFluid.LocalEnergy
end
