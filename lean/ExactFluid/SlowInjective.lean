-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.SlowInjective
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]

theorem recover (J : E →L[ℝ] G) (hinj : Function.Injective J) :
    ∃ D : G →L[ℝ] E, ∀ x : E, D (J x) = x := by
  have hJ : Function.Injective J.toLinearMap := hinj
  have hker : J.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hJ
  obtain ⟨D, hD⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap hker
  refine ⟨D.toContinuousLinearMap, ?_⟩
  intro x
  change D (J.toLinearMap x) = x
  exact DFunLike.congr_fun hD x

end ExactFluid.SlowInjective
end
