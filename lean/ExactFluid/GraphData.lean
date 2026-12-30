-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PlanarChart
public import ExactFluid.LiftChange

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit SplitProjection SplitBridge OuterCutoff
open MemoryPDE (R1 GainLarge)

/-- A projection in real coordinates agrees with the complex Riesz
projection on Hilbert data. The maps for arbitrary polynomial data and
starred sources are part of the same Split. -/
def IsProjection {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} {m : Maxwell} {F : SplitProjection.Flow E} (T : Spectrum.Flow)
    (γ : ℝ) (D : Split q m F) : Prop :=
  ∃ (S : CFlow) (Q : Splitting S γ), (∀ t ≥ 0, ∀ u, S t u = T t u) ∧
    (∀ y, up (D.j (F.P y)) = Q.proj (up y)) ∧
    ∀ t ≥ 0, ∀ x, up (F.S t x) = T t (up x)

/-- A single system, including the same full-state section for all
claims. The graph parameterization, source projection, linear slow
evolution and actual positive nonlinear past are retained. -/
structure GraphData {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ} {m : Maxwell} {M : Gas} (R : R1 q) (hm : equilibrium q m M)
    (T : Spectrum.Flow) (γ η δ : ℝ) (F : SplitProjection.Flow E)
    (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E) where
  represents : Spectrum.representsSpace m T q γ D.i
  projection : IsProjection T γ D
  built : Built R hm D U γ η δ
  plane : SlowGas.AtCutoff built.chart q m M γ
  group : plane.S = F.R

namespace SplitBridge
variable {P : Evolution Spectrum.Space} {q γ a b μ : ℝ} {m : Maxwell}
    {Q : Splitting P.S γ} {F : SplitProjection.Flow (realSlow P.S γ)}
    {D : Split q m F}

theorem Matches.projects (h : Matches Q F) (hj : ∀ x, up (D.j x) = x)
    {T : Spectrum.Flow} (hT : ∀ t ≥ 0, ∀ x, P.S t x = T t x)
    (e : realSlow P.S γ ≃L[ℝ] realSlow P.S γ) :
    IsProjection T γ (D.change e) := by
  refine ⟨P.S,Q,hT,?_,?_⟩
  · intro y
    change up (D.j (e.symm (e (F.P y)))) = Q.proj (up y)
    rw [e.symm_apply_apply,hj,h.proj]
  · intro t ht x
    exact (h.restrict t ht x).trans (hT t ht _)

theorem Matches.adapted_commute (h : Matches Q F) (H : RealEstimates P Q m q a b)
    (hab : a < b) (hc : ShiftCommutes P.S) (d : AdaptedCoordinates Q μ)
    (u : Box) (t : ℝ) (x : realSlow P.S γ) :
    (F.change d.change).R t (d.T u x) = d.T u ((F.change d.change).R t x) := by
  rw [h.changed H d]
  exact (H.adaptedGroup_commutes d hab hc u t x).symm

end SplitBridge

end ExactFluid
end
