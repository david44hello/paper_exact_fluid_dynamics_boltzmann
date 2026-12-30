-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.RelativeAxis
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure V)

theorem bounded (ν : V → ℝ) (c : ℝ) (hc : 0 < c) (hl : ∀ v : V, c * ‖v‖ ≤ ν v)
    (K : H →L[ℂ] H) (x y : H)
    (hy : ∀ᵐ v : V, y v = K x v - (ν v : ℂ) * x v) :
    ∃ u : H, (∀ᵐ v, u v = (↑(v 0) : ℂ) * x v) ∧
      ‖u‖ ≤ c⁻¹ * (‖K‖ * ‖x‖ + ‖y‖) := by
  let f : V → ℂ := fun v => (↑(v 0) : ℂ) * x v
  let z : H := (↑(c⁻¹) : ℂ) • (K x - y)
  have hcont : Continuous (fun v : V => (↑(v 0) : ℂ)) := by
    fun_prop
  have hmeasLp (w : H) : AEStronglyMeasurable (fun v => w v) (volume : Measure V) := by
    exact Lp.aestronglyMeasurable w
  have hmeas : AEStronglyMeasurable f (volume : Measure V) :=
    hcont.aestronglyMeasurable.mul (hmeasLp x)
  have hbound : ∀ᵐ v : V, ‖f v‖ ≤ ‖z v‖ := by
    filter_upwards [hy, Lp.coeFn_sub (K x) y,
      Lp.coeFn_smul (↑(c⁻¹) : ℂ) (K x - y)] with v hv hsub hsmul
    change (K x - y : H) v = K x v - y v at hsub
    change z v = (↑(c⁻¹) : ℂ) * (K x - y : H) v at hsmul
    have hcoord : ‖v 0‖ ≤ ‖v‖ := by
      apply PiLp.norm_apply_le
    have hν : |v 0| ≤ c⁻¹ * |ν v| := by
      rw [le_inv_mul_iff₀ hc, ← Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hcoord hc.le).trans
        ((hl v).trans (le_abs_self _))
    change ‖(↑(v 0) : ℂ) * x v‖ ≤ ‖z v‖
    rw [hsmul, hsub, hv, sub_sub_cancel]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hν (norm_nonneg _)
  have hf : MemLp f 2 (volume : Measure V) :=
    (Lp.memLp z).mono hmeas hbound
  refine ⟨hf.toLp f, hf.coeFn_toLp, ?_⟩
  calc
    ‖hf.toLp f‖ ≤ ‖z‖ := by
      have hle : ∀ᵐ v : V, ‖(hf.toLp f) v‖ ≤ ‖z v‖ := by
        filter_upwards [hf.coeFn_toLp, hbound] with v huv hv
        rw [huv]
        exact hv
      exact Lp.norm_le_norm_of_ae_le hle
    _ = c⁻¹ * ‖K x - y‖ := by
      unfold z
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc)]
    _ ≤ c⁻¹ * (‖K‖ * ‖x‖ + ‖y‖) := by
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hc).le
      exact (norm_sub_le (K x) y).trans (add_le_add (K.le_opNorm x) le_rfl)

end ExactFluid.RelativeAxis
end
