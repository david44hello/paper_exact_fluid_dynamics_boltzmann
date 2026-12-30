-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectrumSet
public import ExactFluid.CompactVelocity

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace FrequencySpectrum
open HighFrequency

/-- Consequence following Theorem 4.1. For large wave numbers the physical
spectrum equals both the intersection over compact perturbations and
the closure of the range of the collision and transport symbol. The
only spectral input is single-operator Riesz on the velocity Hilbert space. -/
theorem high_spectrum {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, SpectralSplit.Flights.Grad (Physical.kernel m A B) C)
    (hr : SpectralSplit.RieszReduction.SingleOperatorRiesz Y₀) :
    ∃ k₀ > (0:ℝ), ∀ m : Maxwell, ∀ k : Velocity, k₀ * m.mass ≤ ‖k‖ →
      spectralSet m k 0 = closure (range (symbol m k)) ∧
      essentialSet m k = spectralSet m k 0 ∧
      ∀ z : ℂ, ∀ u, Physical.boltzmannGraph m k u (z • u) → u = 0 := by
  obtain ⟨k₀,h₀,h⟩ := spectral_equality hA hB hg hr
  refine ⟨k₀,h₀,?_⟩
  intro m
  obtain ⟨K,hK⟩ := Physical.kernel_operator m hA hB
  obtain ⟨C,G⟩ := rows m
  exact h m K hK (compact_velocity hA hB hK G)

end FrequencySpectrum

end ExactFluid
end
