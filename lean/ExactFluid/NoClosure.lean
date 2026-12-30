-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.HighModes
public import ExactFluid.Cylinder
public import ExactFluid.Angular
public import ExactFluid.Frequency

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency

theorem spherical : angularBound := fun c p hc hp3 hp => Angular.I₁ c p hc hp hp3

theorem pushforward {ν ν' : ℝ → ℝ} {lo hi : ℝ} (h : Frequency ν ν' lo hi) :
    cylinderBound ν lo := by
  intro f hm hn hi
  exact Cylinder.radial_pushforward_le h.pos h.deriv h.low hm hn hi

open ExactFluid.Semigroup
namespace UnitGas

def ν := ExactFluid.Frequency.ν

theorem rate (v : Velocity) :
    collisionRate ExactFluid.Frequency.unitMaxwell.value v = ν ‖v‖ := by
  rw [← ExactFluid.Frequency.M_eq]
  exact ExactFluid.Frequency.collisionRate_eq v

theorem bounds :
    Frequency ν ExactFluid.Frequency.ν' ExactFluid.Frequency.lo ExactFluid.Frequency.hi :=
  ⟨ExactFluid.Frequency.lo_pos, ExactFluid.Frequency.hi_pos,
    fun r _ => (ExactFluid.Frequency.derivative r).2,
    fun _ hr => (ExactFluid.Frequency.bounds hr).1, fun _ hr => (ExactFluid.Frequency.bounds hr).2⟩

end UnitGas

/-- Theorem 4.1 with the two constants of the conjugated Grad kernel.
The cutoff depends only on these constants. The generator graph is expressed
in scaled velocity coordinates with the first axis along the wave vector. -/
theorem no_closure (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0:ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      (∀ z : ℂ, ∀ u : Y₀, modeGraph m k A B UnitGas.ν u (z • u) → u = 0) ∧
      ∀ T : ℝ → Module.End ℂ Y₀, generates m k A B UnitGas.ν T →
        (∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥) ∧
        ¬ ∃ V : Submodule ℂ Y₀, Module.finrank ℂ V = 5 ∧
          ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V :=
  large_wave_number hA.le hB.le UnitGas.bounds (pushforward UnitGas.bounds) spherical

end HighFrequency

end ExactFluid
end
