-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.Resolvent
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-- Kernel test after conjugation. The exceptional zero set is null. -/
theorem vanishing {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (K : α → α → ℂ) (D u : α → ℂ) (B θ : ℝ)
    (hD : ∀ᵐ w ∂μ, D w ≠ 0)
    (hθ : θ < 1)
    (hrow : ∀ v, Integrable (fun w => ‖K v w‖ / ‖D w‖) μ)
    (hsmall : ∀ v, (∫ w, ‖K v w‖ / ‖D w‖ ∂μ) ≤ θ)
    (hB : ∀ v, ‖∫ w, K v w * u w ∂μ‖ ≤ B)
    (heq : ∀ᵐ v ∂μ, D v * u v = ∫ w, K v w * u w ∂μ) :
    ∀ᵐ v ∂μ, u v = 0 := by
  let G : α → ℂ := fun v => ∫ w, K v w * u w ∂μ
  have hGu : ∀ᵐ w ∂μ, u w = G w / D w := by
    filter_upwards [hD, heq] with w hd hw
    exact (eq_div_iff hd).2 ((mul_comm (u w) (D w)).trans hw)
  let S : Set ℝ := Set.range (fun v => ‖G v‖)
  have hbounded : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hB v
  let M : ℝ := sSup S
  have hle (v : α) : ‖G v‖ ≤ M :=
    le_csSup hbounded (show ‖G v‖ ∈ S from ⟨v, rfl⟩)
  filter_upwards [hGu] with v hv
  have hM : 0 ≤ M := (norm_nonneg (G v)).trans (hle v)
  have hcontract : M ≤ θ * M := by
    refine csSup_le (show S.Nonempty from ⟨‖G v‖, v, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    change ‖G x‖ ≤ θ * M
    calc
      ‖G x‖ = ‖∫ w, K x w * u w ∂μ‖ := rfl
      _ ≤ ∫ w, (‖K x w‖ / ‖D w‖) * M ∂μ := by
        apply norm_integral_le_of_norm_le ((hrow x).mul_const M)
        filter_upwards [hGu] with w hw
        change ‖K x w * u w‖ ≤ (‖K x w‖ / ‖D w‖) * M
        rw [norm_mul, hw, norm_div]
        calc
          ‖K x w‖ * (‖G w‖ / ‖D w‖) =
              (‖K x w‖ / ‖D w‖) * ‖G w‖ := by
                simp only [div_eq_mul_inv]
                ring
          _ ≤ (‖K x w‖ / ‖D w‖) * M :=
            mul_le_mul_of_nonneg_left (hle w)
              (div_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (∫ w, ‖K x w‖ / ‖D w‖ ∂μ) * M := by
        rw [integral_mul_const]
      _ ≤ θ * M := mul_le_mul_of_nonneg_right (hsmall x) hM
  have hzero : M ≤ 0 := by
    by_contra! hpos
    have hlt := mul_lt_mul_of_pos_right hθ hpos
    rw [one_mul] at hlt
    exact (not_lt_of_ge hcontract) hlt
  have hGv : G v = 0 :=
    norm_eq_zero.mp (le_antisymm ((hle v).trans hzero) (norm_nonneg _))
  rw [hv, hGv, zero_div]

end ExactFluid.Resolvent
end
