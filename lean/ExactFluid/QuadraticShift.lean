-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.QuadraticShift
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
def gauss (T m : ℝ) (u v : V) := m / (2 * Real.pi * T) ^ (3/2:ℝ) *
  Real.exp (-‖v-u‖^2/(2*T))
theorem recenter (T m : ℝ) (u : V) (a : ℝ) (b : V) (d : ℝ)
    (hT : 0 < T) (hm : 0 < m) (hd : d < 1/(2*T)) :
    ∃ T' m' : ℝ, 0 < T' ∧ 0 < m' ∧ ∃ u' : V, ∀ v : V,
      gauss T m u v * Real.exp (a + inner ℝ b (v-u) + d * ‖v-u‖^2) = gauss T' m' u' v := by
  have hp : 0 < 1 / T - 2 * d := by
    have h : 1 / T = 2 * (1 / (2 * T)) := by
      field_simp
    linarith only [hd, h]
  let S : ℝ := 1 / (1 / T - 2 * d)
  have hS : 0 < S := one_div_pos.mpr hp
  have hInv : 1 / S = 1 / T - 2 * d := by
    simp [S, one_div]
  let A : ℝ := m / (2 * Real.pi * T) ^ (3/2:ℝ)
  let B : ℝ := (2 * Real.pi * S) ^ (3/2:ℝ)
  let c : ℝ := a + S / 2 * ‖b‖^2
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨S, A * Real.exp c * B, hS,
    mul_pos (mul_pos hA (Real.exp_pos c)) hB, u + S • b, ?_⟩
  intro v
  have hv : v - (u + S • b) = (v - u) - S • b := by
    abel
  have hcomm : inner ℝ (v - u) b = inner ℝ b (v - u) := by
    apply real_inner_comm
  have he :
      -‖v-u‖^2/(2*T) + (a + inner ℝ b (v-u) + d * ‖v-u‖^2) =
        c + -‖v-(u + S • b)‖^2/(2*S) := by
    calc
      _ = a + inner ℝ b (v-u) - ‖v-u‖^2 / 2 * (1 / S) := by
        rw [hInv]
        field_simp; ring
      _ = _ := by
        rw [hv, norm_sub_sq_real (v - u) (S • b), real_inner_smul_right,
          hcomm, norm_smul, Real.norm_eq_abs, abs_of_pos hS]
        dsimp [c]
        field_simp; ring
  have hcancel : A * Real.exp c * B / B = A * Real.exp c :=
    (div_eq_iff hB.ne').mpr rfl
  change A * Real.exp (-‖v-u‖^2/(2*T)) *
      Real.exp (a + inner ℝ b (v-u) + d * ‖v-u‖^2) =
    A * Real.exp c * B / B * Real.exp (-‖v-(u + S • b)‖^2/(2*S))
  rw [hcancel, mul_assoc A, mul_assoc A, ← Real.exp_add, ← Real.exp_add, he]

end ExactFluid.QuadraticShift
end
