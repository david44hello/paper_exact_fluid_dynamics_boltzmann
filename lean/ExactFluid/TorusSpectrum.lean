-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectrumReverse
public import ExactFluid.EigenOrbit
public import ExactFluid.Content

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open Spectrum SpectralSplit ModeEnergy SlowGas SlowGas.Modes

/-- Embed a first-shell velocity mode as the same spatial eigenvector
used by the real group. This fixes the Fourier sign and the normalization
of the real part. -/
theorem first_wave {m : Maxwell} {T : Flow} {A B C : ℝ}
    (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (c : ℂ) (ψ : Profile) (h : SlowGas.Modes.Mode m (frequencyVector first) c ψ) :
    ∃ x : Space, actual m x =ᵐ[volume] (fun z => phase z.1 * ψ z.2) ∧
      ∀ t ≥ (0:ℝ), T t x = Complex.exp (c * (t:ℂ)) • x := by
  let D := ModeEnergy.data hT hg G
  let x := PlaneWave.vector h.1 first
  refine ⟨x,?_,?_⟩
  · filter_upwards [PlaneWave.displays h.1 first] with z hz
    rw [hz,phase_character]
  intro t ht
  rw [← Raw.agrees T ht]
  exact EigenOrbit.exponential D.evolution.S D.linear.1.zero
    (fun u hu v hv => D.linear.1.add u v hu hv) D.linear.1.continuous x c
    (PlaneWave.derivative hT hg G h) t ht

/-- The spectral assertion of Proposition 2.9, on the original complex
generator, including a nonempty range of admissible cutoffs and the
location and attainment of the minimum on the first shell. -/
theorem torus_minimum (m₀ : Maxwell) {A B d β : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered m₀) d)
    (kato : Branches.Kato) (hβ : 0 < β) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ m : Maxwell, m.temperature = m₀.temperature → ρ₀ ≤ m.mass →
      ∀ T : Flow, linearFlow m T →
      (∃ γ, Cstar/m.mass ≤ γ ∧ cut T (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        ∃ z, eigen T z ∧ z ≠ 0 ∧ z.re = -σ ∧
          ∀ w, eigen T w → w ≠ 0 → w.re ≤ z.re := by
  obtain ⟨C,G⟩ := rows (centered m₀)
  obtain ⟨ρ₀,c₀,Cstar,hρ,hc,hC,h⟩ := ExactFluid.content_of_chart hA hB
    (hg (centered m₀)) hd gap G kato hβ
  refine ⟨ρ₀,c₀,Cstar,hρ,hc,hC,?_⟩
  intro m ht hm T hT
  obtain ⟨D,H⟩ := rows m
  obtain ⟨hc',σ,hl,hu,hs,he,_⟩ := h m ht hm
  simp_rw [PlaneWave.cutoff hT hA hB (hg m) H,PlaneWave.spectrum hT hA hB (hg m) H]
  exact ⟨hc',σ,hl,hu,hs,he⟩

end ExactFluid
end
