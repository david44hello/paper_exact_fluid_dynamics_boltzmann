-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PrimitiveBall
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (a : E) (hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) a) :
    ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ x y : E, ‖x-a‖ < r → ‖y-a‖ < r →
      ‖f x - f y - (x-y)‖ ≤ ε * ‖x-y‖ := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf
  intro ε hε
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (@hf ε hε)
  refine ⟨r, hr, ?_⟩
  intro x y hx hy
  have hxy : (x, y) ∈ Metric.ball (a, a) r := by
    simp only [Metric.mem_ball, dist_eq_norm]
    exact max_lt hx hy
  exact @h (x, y) hxy

end ExactFluid.PrimitiveBall
end
