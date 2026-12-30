-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.StarChart
public import ExactFluid.UniformGraph

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open SlowGas SplitProjection MemoryPDE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {q γ δ η : ℝ} {m : Maxwell} {M : Gas} {F : Flow E} {D : Split q m F}
  {R : R1 q} {hm : equilibrium q m M} {U : Box → E →ₗᵢ[ℝ] E}

/-- A physical system supplies the projected blocks and all the inputs
of the slow-solution construction on its own graph. -/
theorem Built.planar_data (W : Built R hm D U γ η δ)
    (sel : Modes.Selects q m γ D.i F.R)
    (hc : Continuous (fun a => (U a).toContinuousLinearMap))
    (hz : ∀ x, U 0 x = x) (ha : ∀ a b x, U (a+b) x = U a (U b x))
    (hs : ∀ a t x, F.R t (U a x) = U a (F.R t x))
    (hp : ∀ a y, D.src (shift a y) = U a (D.src y)) :
    ∃ Z : AtCutoff W.chart q m M γ, Z.S = F.R := by
  let := FiniteDimensional.completeSpace ℝ E
  have h₀ (x : E) : F.R 0 x = x := by rw [F.zero]; rfl
  have hg (s t : ℝ) (x : E) : F.R s (F.R t x) = F.R (s+t) x := by rw [F.group]; rfl
  obtain ⟨K,hK,hπ,hc'⟩ := equivariant_blocks F.R F.A h₀ hg F.continuous_R
    F.deriv_right (fun a => (U a).toContinuousLinearMap) hc hz ha (fun a => (U a).norm_map)
      (fun t a => hs a t) D.src hp
  have gen : StarChart.Generates (K.split 1 one_pos) W.equations.spectral.B := by
    intro x
    change HasDerivAt (fun t => K.S t x) _ 0
    rw [hK,W.equations.generator]
    simpa only [h₀] using F.deriv_right x 0
  have proj : StarChart.Projects (K.split 1 one_pos) q m W.equations.spectral.πs := by
    intro y _
    change K.total y = _
    rw [hπ,W.equations.projection]
  let I := StarChart.gasInputs W.chart R hm transition W.d W.equations.spectral K U
    W.equations.translations.include_map W.equations.translations.project
    gen hc' proj W.equations.fast W.covers
  have sel' : Modes.Selects q m γ W.chart.i K.S := by rw [hK]; exact sel
  exact ⟨K.atCutoff W.chart sel' I hc',hK⟩

end OuterCutoff

end ExactFluid
end
