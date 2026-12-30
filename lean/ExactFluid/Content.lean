-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.KernelAdjoint
public import ExactFluid.PencilProof
public import ExactFluid.SpectralSplit
public import ExactFluid.SameGraph

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SlowGas SlowGas.Modes

/-- The self-adjoint conjugated hard-sphere operator satisfies the
hypotheses of Kato's local analytic theorem for the pencil with real
velocity perturbation. Restriction to the imaginary parameter axis
gives the desired five branches in the original profile space. -/
theorem Branches.hard_sphere {m : Maxwell} {A B d C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hG : Physical.GradFormula (centered m) A B)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered m) d)
    (G : SpectralSplit.Flights.Grad (Physical.kernel (centered m) A B) C)
    (kato : Branches.Kato) :
    Nonempty (Branches.AnalyticFamily m) := by
  obtain ⟨K,hK⟩ := Physical.kernel_operator (centered m) hA hB
  have hs := KernelAdjoint.symmetric _ G.measurable (Branches.physical_symmetry _ _ _)
    C G.rows K hK
  exact Branches.analytic_family kato hA hB hG (Branches.five _)
    (Branches.pencil hA hB hG hd gap hK hs)

/-- Proposition 2.9 with constants chosen before the mass, mean velocity
and cutoff. The local analytic family follows from the Grad
inputs and the self-adjoint analytic perturbation theorem. The graph inputs are explicit in AtCutoff. -/
theorem content_of_chart {m₀ : Maxwell} {A B d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hG : Physical.GradFormula (centered m₀) A B)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered m₀) d)
    {C : ℝ} (G : SpectralSplit.Flights.Grad (Physical.kernel (centered m₀) A B) C)
    (kato : Branches.Kato) {β : ℝ} (hβ : 0 < β) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ m : Maxwell, m.temperature = m₀.temperature → ρ₀ ≤ m.mass →
      (∃ γ, Cstar/m.mass ≤ γ ∧ Admissible m (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        (∃ z, Eigenvalue m z ∧ z ≠ 0 ∧ z.re = -σ ∧
          ∀ w, Eigenvalue m w → w ≠ 0 → w.re ≤ z.re) ∧
        ∀ γ, Cstar / m.mass ≤ γ → Admissible m (β*m.mass) γ →
        ∀ (q : ℝ) (M : Gas), equilibrium q m M →
        ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          (U : Chart E) (L : AtCutoff U q m M γ), HasSlowPlane q m σ U.i L.S ∧
          ∀ h : E → Gas, (∃ g : Manifold.Disk E U.r → Manifold.Fast U.π,
            U.sys.Properties g ∧ h = Manifold.extend g) →
          ∀ η > (0:ℝ), ∃ F : Orbit, solution q F ∧
            onGraph (graphSet M U.i h U.r.δ) F ∧ planar F ∧
            (∀ t, F t ≠ 0 ∧ F t ≠ M ∧ ‖F t - M‖ < η ∧ shift (quarter+quarter) (F t) ≠ F t) ∧
            ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ≥0,
              c * Real.exp (-σ*t) ≤ ‖F t - M‖ ∧ ‖F t - M‖ ≤ C * Real.exp (-σ*t) := by
  obtain ⟨branches⟩ := Branches.hard_sphere hA hB hG hd gap G kato
  obtain ⟨H⟩ := Branches.local_spectrum branches hA hB hG hd gap
  obtain ⟨ρ₀,c₀,Cs,hρ,hc,hC,hs⟩ := SlowGas.content_of_chart H hβ
  refine ⟨ρ₀,c₀,Cs,hρ,hc,hC,?_⟩
  intro m ht hm
  obtain ⟨hγ,σ,hl,hu,hslow,heig,h⟩ := hs m ht hm
  refine ⟨hγ,σ,hl,hu,hslow,heig,?_⟩
  intro γ hg had q M he E _ _ _ U L
  obtain ⟨hp, hf⟩ := h γ hg had q M he U L
  refine ⟨hp,?_⟩
  intro h' hg'
  rw [same_graph U M hg']
  exact hf

end ExactFluid
end
