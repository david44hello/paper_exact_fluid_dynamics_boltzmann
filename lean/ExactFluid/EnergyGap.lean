-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.EnergyGap
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem spectral_gap (C c d : ℝ) (hC : 0 < C) (hc : 0 < c) (hd : 0 < d) :
    ∃ c₂ > (0 : ℝ), ∀ a e r rate : ℝ,
      0 ≤ a → 0 ≤ e → d ≤ r → 1 ≤ a + C*e →
      r*a ≤ C*(1+r)*e → c*e^2 ≤ rate → c₂ ≤ rate := by
  let K : ℝ := C * (1 / d + 1) + C
  have hK : 0 < K := by
    unfold K
    positivity
  refine ⟨c * (1 / K)^2, by positivity, ?_⟩
  intro a e r rate _ha he hdr hnorm hproj hrate
  have hr : 0 < r := lt_of_lt_of_le hd hdr
  have hrd : 1 ≤ r * (1 / d) := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hd).2 (by simpa using hdr)
  have ha' : a ≤ C * (1 / d + 1) * e := by
    apply le_of_mul_le_mul_left _ hr
    calc
      r * a ≤ C * (1 + r) * e := hproj
      _ ≤ C * (r * (1 / d) + r) * e :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hrd (le_refl r)) hC.le) he
      _ = r * (C * (1 / d + 1) * e) := by ring
  have hbound : 1 ≤ (C * (1 / d + 1) + C) * e := by
    rw [add_mul]
    exact hnorm.trans (add_le_add ha' (le_refl _))
  have he' : 1 / K ≤ e := by
    apply (div_le_iff₀ hK).2
    rw [mul_comm e K]
    exact hbound
  exact le_trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he' 2) hc.le) hrate

theorem acoustic (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ c₃ > (0 : ℝ), ∀ a e r rate : ℝ,
      1/2 ≤ a → 0 ≤ e → 0 ≤ r → r ≤ 1 →
      r*a ≤ C*(1+r)*e → c*e^2 ≤ rate → c₃*r^2 ≤ rate := by
  refine ⟨c / (4 * C)^2, by positivity, ?_⟩
  intro a e r rate ha he hr hr1 hproj hrate
  have hhalf : r / 2 ≤ 2 * C * e := by
    calc
      r / 2 = r * (1 / 2) := by ring
      _ ≤ r * a := mul_le_mul_of_nonneg_left ha hr
      _ ≤ C * (1 + r) * e := hproj
      _ ≤ C * 2 * e :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hr1]) hC.le) he
      _ = 2 * C * e := by ring
  have he' : r / (4 * C) ≤ e := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * C)).2
    linarith only [hhalf]
  calc
    c / (4 * C)^2 * r^2 = c * (r / (4 * C))^2 := by
      rw [div_pow]
      ring
    _ ≤ c * e^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he' 2) hc.le
    _ ≤ rate := hrate

end ExactFluid.EnergyGap
end
