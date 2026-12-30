-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.TiltError
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem error (a b t R D T x y z : ℝ) (hD : 0 < D) (hT : 0 < T) (_ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hR : 0 ≤ R)
    (ha : |a| ≤ D*x*(1+t^2)) (hb : |b| ≤ D*y*(1+t^2)) (hab : |a-b| ≤ D*z*(1+t^2))
    (hs : D*(x+y) ≤ 1/(4*T))
    (exp_error : ∀ u v L : ℝ, |u| ≤ L → |v| ≤ L →
       |Real.exp u - Real.exp v - (u-v)| ≤ L * Real.exp L * |u-v|) :
    R * Real.exp (-t^2/(2*T)) * |Real.exp a - Real.exp b - (a-b)| ≤
      (R * Real.exp (1/(4*T)) * Real.exp (-t^2/(4*T)) * (1+t^2)^2 * D^2) * (x+y) * z := by
  let L := D*(x+y)*(1+t^2)
  have ht2 : 0 ≤ 1+t^2 := by positivity
  have ha' : |a| ≤ L := by
    exact ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) hD.le) ht2)
  have hb' : |b| ≤ L := by
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hD.le) ht2)
  have hL : 0 ≤ L := (abs_nonneg a).trans ha'
  have hLs : L ≤ 1/(4*T)*(1+t^2) :=
    mul_le_mul_of_nonneg_right hs ht2
  have hgauss :
      Real.exp (-t^2/(2*T)) * Real.exp L ≤
        Real.exp (1/(4*T)) * Real.exp (-t^2/(4*T)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    calc
      _ ≤ -t^2/(2*T) + 1/(4*T)*(1+t^2) := add_le_add le_rfl hLs
      _ = 1/(4*T) + -t^2/(4*T) := by
        field_simp; ring
  have herr :
      |Real.exp a - Real.exp b - (a-b)| ≤ L * Real.exp L * (D*z*(1+t^2)) :=
    (exp_error a b L ha' hb').trans
      (mul_le_mul_of_nonneg_left hab (mul_nonneg hL (Real.exp_pos L).le))
  calc
    _ ≤ R * Real.exp (-t^2/(2*T)) * (L * Real.exp L * (D*z*(1+t^2))) :=
      mul_le_mul_of_nonneg_left herr (mul_nonneg hR (Real.exp_pos _).le)
    _ = (Real.exp (-t^2/(2*T)) * Real.exp L) * (R * L * (D*z*(1+t^2))) := by
      ring
    _ ≤ (Real.exp (1/(4*T)) * Real.exp (-t^2/(4*T))) * (R * L * (D*z*(1+t^2))) :=
      mul_le_mul_of_nonneg_right hgauss (by positivity)
    _ = _ := by
      dsimp [L]
      ring

end ExactFluid.TiltError
end
