-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Assembly
public import ExactFluid.SlowGas

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ExactFluid.Manifold SlowGas
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equality of the two local parametrizations. The chart and graph must
use the same modified dynamics. Their continuations off the inner disk
play no role. -/
theorem same_graph (A : Chart E) (M : Gas) {h : E → Gas}
    (hgraph : ∃ g : Disk E A.r → Fast A.π, A.sys.Properties g ∧ h = extend g) :
    graphSet M A.i h A.r.δ = graphSet M A.i A.h A.r.δ := by
  obtain ⟨g,hg,rfl⟩ := hgraph
  have he : g = A.g :=
    A.props.unique (fun x => (hg.characterization _ _).mp rfl)
  subst g
  apply A.graphSet_eq
  intro x hx
  have h₀ := extend_disk A.g (A.pt x hx)
  exact h₀

/-- The rate in Theorem 2.1 belongs to a unique partner. On a chart
carrying a slow orbit from Proposition 2.9 the same orbit lies in the
manifold to which the tracking theorem applies. -/
theorem slow_on_same_graph [FiniteDimensional ℝ E]
    {q γ σ Cstar : ℝ} {m : Maxwell} {M : Gas}
    {A : Chart E} (L : AtCutoff A q m M γ) {h : E → Gas}
    (hgraph : ∃ g : Disk E A.r → Fast A.π, A.sys.Properties g ∧ h = extend g)
    (hm : equilibrium q m M) (hs : Modes.Slowest m σ Cstar)
    (hcut : σ < γ) {η : ℝ} (hη : 0 < η) :
    ∃ F : Orbit, Decays q σ M (graphSet M A.i h A.r.δ) F ∧
      (∀ t, ‖F t - M‖ < η) ∧ (∀ t, shift (Modes.quarter + Modes.quarter) (F t) ≠ F t) := by
  rw [same_graph A M hgraph]
  exact L.slow_solution hm hs hcut hη

end ExactFluid
end
