-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Assembly
public import ExactFluid.OuterCutoff

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open ExactFluid.Graph ExactFluid.Manifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas}

/-- The growth of the cutoff slope as the disk shrinks exactly cancels
the small factor in the response radius. -/
theorem Linear.factor (a : Linear) (l : ℝ≥0) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ((a.rates l hε hδ).factor : ℝ) =
      ε * (4 * a.C * (1 + a.C * (a.amplitude * l))) := by
  change 4 * (a.rates l hε hδ).fastGain = _
  rw [Rates.fastGain_eq]
  simp only [Linear.rates,div_mul_cancel₀ _ hδ.ne']
  ring

/-- Choose the size of the forcing before shrinking the disk. One slope
bound can meet both the contraction for tracking and the inversion of the
five fluid moments. All smaller positive radii are then allowed. -/
theorem simultaneous (a : Linear) (p : Profile) (hm : equilibrium q m M)
    (hs : SlowBound q m i) (R : MemoryPDE.R1 q) (P πₛ : Gas →L[ℝ] E)
    {η : ℝ} (hη : 0 < η) :
    ∃ l : ℝ≥0, LipschitzWith l p.value ∧ ∃ c > (0:ℝ), ∃ ε > (0:ℝ),
      ∃ δ₀ > (0:ℝ), ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ₀ →
      ∃ hε : 0 < ε, ((a.rates l hε hδ).factor : ℝ) ≤ η ∧
        Prepared (a.rates l hε hδ) M i P (Periodic.Q R (MemoryPDE.frequency m))
          (Periodic.J (MemoryPDE.frequency m)) πₛ (p.scaled a.amplitude δ) c := by
  obtain ⟨l,hl,c,hc,e,he,h⟩ := prepare_periodic a p hm hs R P πₛ
  let A := 4 * a.C * (1 + a.C * (a.amplitude * l))
  have hA : 0 < A := by
    have hC := a.Cpos
    have ha := a.κnn
    unfold A
    positivity
  let ε := min e (η/A)
  have hε : 0 < ε := lt_min he (div_pos hη hA)
  obtain ⟨δ₀,h₀,hd⟩ := h ε hε (min_le_left _ _)
  refine ⟨l,hl,c,hc,ε,hε,δ₀,h₀,fun δ hδ h' => ⟨hε,?_,hd δ hδ h'⟩⟩
  rw [Linear.factor]
  exact (le_div_iff₀ hA).mp (min_le_right _ _)

end OuterCutoff

end ExactFluid
end
