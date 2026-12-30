-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.GaussianLayer
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem layer (R W d s z C c : ℝ) (hR : 1 ≤ R) (hW : 0 ≤ W)
    (hs : 0 ≤ s) (hw : W ≤ R+s) (hC : 0 < C) (hc : 0 < c)
    (hd : R * |d| ≤ C * (s^2 + z^2)) :
    W * Real.exp (-c*(s^2 + z^2)) ≤ (2 + 2/c) * R *
      Real.exp (-(c/(2*C))*R*|d|) := by
  have hR0 : 0 ≤ R := by linarith
  have hhalf : 0 ≤ c / 2 := by positivity
  have hs2 : s ≤ 1 + s^2 := by
    nlinarith [sq_nonneg (s - 1)]
  have hsize : W ≤ (2 + s^2) * R := by
    calc
      W ≤ R + s := hw
      _ ≤ (1 + s) * R := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hR) hs]
      _ ≤ (2 + s^2) * R :=
        mul_le_mul_of_nonneg_right (by linarith only [hs2]) hR0
  have hexp : 1 + c / 2 * s^2 ≤ Real.exp (c / 2 * (s^2 + z^2)) := by
    linarith only [Real.add_one_le_exp (c / 2 * (s^2 + z^2)),
      mul_nonneg hhalf (sq_nonneg z)]
  have hone : 1 ≤ Real.exp (c / 2 * (s^2 + z^2)) := by
    linarith only [hexp, mul_nonneg hhalf (sq_nonneg s)]
  have hquad : s^2 ≤ 2 / c * Real.exp (c / 2 * (s^2 + z^2)) := by
    calc
      s^2 = 2 / c * (c / 2 * s^2) := by
        field_simp [hc.ne']
      _ ≤ 2 / c * Real.exp (c / 2 * (s^2 + z^2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hexp]) (by positivity)
  have hpoly : 2 + s^2 ≤ (2 + 2 / c) * Real.exp (c / 2 * (s^2 + z^2)) := by
    rw [add_mul]
    exact add_le_add (by linarith only [hone]) hquad
  have hweight : W ≤ (2 + 2 / c) * R * Real.exp (c / 2 * (s^2 + z^2)) := by
    calc
      W ≤ (2 + s^2) * R := hsize
      _ ≤ ((2 + 2 / c) * Real.exp (c / 2 * (s^2 + z^2))) * R :=
        mul_le_mul_of_nonneg_right hpoly hR0
      _ = (2 + 2 / c) * R * Real.exp (c / 2 * (s^2 + z^2)) := by ring
  have hscaled := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ c / (2 * C) by positivity)
  have hcancel : c / (2 * C) * (C * (s^2 + z^2)) =
      c / 2 * (s^2 + z^2) := by
    field_simp [hC.ne']
  rw [hcancel] at hscaled
  have harg : -c * (s^2 + z^2) ≤
      -(c / (2 * C)) * R * |d| - c / 2 * (s^2 + z^2) := by
    linarith only [hscaled]
  calc
    W * Real.exp (-c * (s^2 + z^2)) ≤
        W * Real.exp (-(c / (2 * C)) * R * |d| - c / 2 * (s^2 + z^2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hW
    _ = W / Real.exp (c / 2 * (s^2 + z^2)) *
        Real.exp (-(c / (2 * C)) * R * |d|) := by
      rw [Real.exp_sub]
      ring
    _ ≤ (2 + 2 / c) * R * Real.exp (-(c / (2 * C)) * R * |d|) :=
      mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (Real.exp_pos _)).mpr hweight)
        (Real.exp_pos _).le

end ExactFluid.GaussianLayer
end
