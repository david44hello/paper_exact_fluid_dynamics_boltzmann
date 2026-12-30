-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowSolverEquation
public import ExactFluid.PositiveSplit

@[expose] public section

noncomputable section
namespace ExactFluid

open ExactFluid.Graph ExactFluid.Manifold MeasureTheory Set
open ExactFluid.PositiveFlow.Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : ℝ}

/-- Reflection preserves interval integrability and reverses each
increment. This works for arbitrary integrable velocities. -/
theorem PositiveFlow.Model.IntegralCurve.reflect {v f : ℝ → E}
    (h : IntegralCurve T v f) :
    IntegralCurve T (fun t => v (T - t)) (fun t => -f (T - t)) := by
  intro t ht
  obtain ⟨hi, he⟩ := h T ⟨ht.1.trans ht.2, le_rfl⟩
  obtain ⟨hj, hj'⟩ := h (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have hseg := hi.symm.trans hj
  refine ⟨by simpa only [sub_self, sub_sub_cancel] using! (hseg.comp_sub_left T).neg, ?_⟩
  dsimp only
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_zero,
    ← intervalIntegral.integral_interval_sub_left hi hj, hj', he]
  abel

namespace OuterCutoff.SlowSolver

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {r : Rates} {A : E →L[ℝ] E} {πₛ : S →L[ℝ] E} {θ : E → ℝ}
variable {x : ℝ → Disk E r} {n : ℝ → S}

/-- Convert the increment convention to the one used by PositiveFlow. -/
theorem Equation.iff_integralCurve :
    Equation r A πₛ θ T x n ↔ IntegralCurve T (fun s => (x s).val) (rhs A πₛ θ x n) := by
  constructor
  · intro h t ht
    refine ⟨(h t ht).1, ?_⟩
    rw [(h t ht).2]
    abel
  · intro h t ht
    refine ⟨(h t ht).1, ?_⟩
    have he := (h t ht).2
    dsimp only at he
    rw [he]
    abel

/-- The physical slow equation from Model.Spectral.slow_eq. Neither a
bound nor time regularity of the full starred source enters this identity. -/
theorem Equation.reverse_iff :
    Equation r A πₛ θ T x (reverse T n) ↔
      let y := fun t => (x (T - t)).val
      IntegralCurve T y (fun t => A (y t) + θ (y t) • y t + πₛ (n t)) := by
  rw [Equation.iff_integralCurve]
  constructor
  · intro h
    simpa only [rhs, field, reverse, sub_sub_cancel, neg_sub, sub_neg_eq_add, add_comm]
      using h.reflect
  · intro h
    have hr := h.reflect
    simp only [sub_sub_cancel] at hr
    convert hr using 1
    funext s
    simp only [rhs, field, reverse]
    abel

end OuterCutoff.SlowSolver
end ExactFluid
