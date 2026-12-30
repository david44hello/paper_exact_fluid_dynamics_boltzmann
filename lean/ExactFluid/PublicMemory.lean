-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.VelocityRows
public import ExactFluid.MemoryTheorem

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open MemoryPDE

/-- The measurable representative is zero on the diagonal. The kernel
formula describes the singularity away from equal velocities. -/
theorem Physical.kernel_diagonal (m : Maxwell) (A B : ℝ) (v : Velocity) :
    Physical.kernel m A B v v = 0 := by
  simp [Physical.kernel, KernelGeometry.sep]

/-- Proposition 3.1 with restriction and preservation of common periods.
Use the velocity estimates, physical Grad formula, row estimates and
microscopic gap at this Maxwellian. -/
theorem Results.memory {q A B C d : ℝ} {m : Maxwell}
    (R : R1 q) (H : GainLarge q m) (hg : Physical.GradFormula m A B)
    (G : SpectralSplit.Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad m d) :
    ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧
      ∀ {I : Set ℝ} (W : Window I), ∃ fn : Functional I ε,
        FadingMemory q m I W ε C l fn ∧
        (∀ Λ : AddSubgroup Velocity, ∀ p x, ∀ (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
          periodicHistory Λ p → periodicField Λ x → periodicHistory Λ (fn p x hp hx)) ∧
        (∀ {J : Set ℝ} (W' : Window J) (f : Functional J ε), FadingMemory q m J W' ε C l f →
          ∀ incl : I ⊆ J, ∀ p x, ∀ (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
            ∃ hb : ‖restrictHistory incl p‖ ≤ ε,
              restrictHistory incl (f p x hp hx) = fn (restrictHistory incl p) x hb hx) := by
  let K := VelocityRows.rows hg G R
  exact proposition_3_1 R H K (VelocityRows.gap K hd gap)

end ExactFluid
end
