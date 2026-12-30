-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitChange
public import ExactFluid.PhysicalWindows
public import ExactFluid.TrackingSpace

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SplitProjection
open SplitBridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : Maxwell} {q γ C T : ℝ} {L : Flow E} {D : Split q m L} {θ : ℝ → ℝ}

/-- The projected variation-of-constants law has identical physical
content in the adapted coordinates. -/
theorem Flow.Slow.change {x : E} {N g : ℝ → E} (h : L.Slow θ T x N g) (e : E ≃L[ℝ] E) :
    (L.change e).Slow θ T (e x) (fun s => e (N s)) (fun t => e (g t)) := by
  intro t ht
  obtain ⟨hi,he⟩ := h t ht
  obtain ⟨hi',he'⟩ := transport (f:=fun s => L.back θ s (N s))
    (g:=fun s => (L.change e).back θ s (e (N s))) e.toContinuousLinearMap ht.1 hi (by
      intro s _
      simp [Flow.back,Flow.change])
  refine ⟨hi',?_⟩
  dsimp only
  rw [he,← he']
  simp [Flow.out,Flow.change]

theorem change_propagation (h : PhysicalPropagation D γ C) (e : E ≃L[ℝ] E) :
    PhysicalPropagation (D.change e) γ C := by
  intro T θ x N g hT hu
  have hp := h hT hu
  have hs := hp.integrated.change e
  refine ⟨hs,hs.ode hT ?_,?_,?_,?_⟩
  · exact hu.1.integrable hT
  · simpa [Split.change,Split.data] using hp.slow
  · simpa only [Split.change_fast,Split.change_fastSrc] using hp.fast
  · simpa only [Split.change_fast] using hp.estimate

end SplitProjection

namespace TrackingSpace
open SplitProjection SplitBridge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : Maxwell} {M : Gas} {q γ C : ℝ} {L : Flow E} {D : Split q m L}

/-- Physical projection estimates give a linear response with uniform
constants in the same coordinates picked for the nonlinear construction. -/
theorem adapted_response (R : MemoryPDE.R1 q) (g : MemoryPDE.GainLarge q m)
    (hM : equilibrium q m M) (H : L.Estimates q m) (hγ : H.a < γ) (hC : 0 ≤ C)
    (hw : PhysicalPropagation D γ C) (stable : Manifold.Stable q M) (e : E ≃L[ℝ] E) :
    ∃ C₀ > (0:ℝ), ∃ τ > (0:ℝ), ∀ F, solution q F → dist (F 0) M < τ →
      Tracking.boundedResponse m q γ (D.change e).i (D.change e).data F State Path C₀
        (dist (F 0) M) := by
  have lin := solver_of_windows H R hM (windows_of_physical hw) hγ hC (cauchy R hM g)
  exact uniform_response R (MemoryPDE.frequency m) (H.pos.trans hγ).le hM (lin.change e) stable

end TrackingSpace

end ExactFluid
end
