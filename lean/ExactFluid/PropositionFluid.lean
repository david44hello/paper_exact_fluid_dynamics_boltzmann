-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PhysicalRecovery
public import ExactFluid.SliceMap

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open Spectrum SpectralSplit ModeEnergy

theorem ModeEnergy.slices (k : Wave) : ∃ J, Slice k J :=
  SliceMap.exists_map _ (char_cont k) (Fluid.char_norm k)

/-- Proposition 2.7. The finite wave set is independent of the mean,
the weight and even the admissible cutoff. The inclusion can use any
Euclidean norm on the real root space. Its Fourier evolution, transport
domain and spectral bound are consequences of the characteristic flow.
Recovery includes the closed conservation law on every graph of
sufficiently small slope. -/
theorem slow_space_recovery (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszTheorem) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
      ∀ (T : Flow), linearFlow m T →
      ∀ (q bar γ : ℝ), 6 < q → bar < minRate m → cut T bar γ → γ ≤ cStar * ρ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (i : E →L[ℝ] Gas), Function.Injective i → representsSpace m T q γ i →
      Conservation.CollisionInvariants q → Conservation.CompanionBound q →
      Centered.Recovery q K i := by
  obtain ⟨cStar,hcStar,h⟩ := Centered.recover_modes n hA hB (hg _) hc gap
  refine ⟨cStar,hcStar,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro m ht hm T hT q bar γ hq hbar hcut hγ E _ _ _ i hi hrep
  obtain ⟨C,G⟩ := rows m
  obtain ⟨hf,⟨U⟩⟩ := ModeEnergy.model hT hA hB (hg m) G riesz (by linarith : 0 ≤ q)
    hbar hcut hrep ModeEnergy.slices
  obtain ⟨L,hL⟩ := decomposes_of_grad hA hB (hg m)
  exact hK m ht hm q γ i hq hγ hi (fun x k _ => U.modes one_pos hL x k)

end ExactFluid
end
