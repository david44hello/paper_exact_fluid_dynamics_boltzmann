-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PlaneWave
public import ExactFluid.ModeLimit
public import ExactFluid.EvolutionData

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlaneWave
open SlowGas.Modes Spectrum SpectralSplit ModeEnergy ExactFluid.Semigroup

variable {m : Maxwell} {T : Flow} {k : Wave} {c : ℂ} {ψ : Profile} {A B C : ℝ}

theorem derivative (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (h : SlowGas.Modes.Mode m (frequencyVector k) c ψ) :
    HasDerivWithinAt (fun t => Raw.normalized T t (vector h.1 k))
      (c • vector h.1 k) (Ici 0) 0 := by
  let P := ModeEnergy.data hT hg G
  let x := vector h.1 k
  have hn (v : Velocity) : (exponent (rate m) k v).re ≤ 0 := by
    simpa [exponent] using (rate m).nonneg v
  have hd := ModeLimit.derivative _ hn x (c • x - P.K x) (eigen_identity hg G h)
    (fun t => P.U t x) (fun _ ht => flight h.1 k ht.le)
  have he := restore_derivative P _ _ hd
  rw [sub_add_cancel] at he
  exact he

theorem eigenvector (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (h : SlowGas.Modes.Mode m (frequencyVector k) c ψ) :
    eigen T c := by
  rw [← Raw.same_eigen]
  obtain ⟨hd,he⟩ := hasDerivWithinAt_iff_generator.mp (derivative hT hg G h)
  exact ⟨⟨_,hd⟩,nonzero h.1 k h.2.1,he⟩

/-- The point spectrum on the spatial torus coincides with that of the
Fourier direct sum used to identify the slowest nonconserved rate. -/
theorem spectrum (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (z : ℂ) : eigen T z ↔ Eigenvalue m z := by
  refine ⟨fourier_eigen hT hA hB hg G,?_⟩
  intro hz
  obtain ⟨k,ψ,h⟩ := (eigenvalue_iff _ _).mp hz
  exact eigenvector hT hg G h

theorem cutoff (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (bar γ : ℝ) : cut T bar γ ↔ Admissible m bar γ := by
  unfold cut Admissible
  simp_rw [spectrum hT hA hB hg G]
  simp only [Ne,neg_eq_iff_eq_neg]

end PlaneWave

end ExactFluid
end
