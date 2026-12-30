-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.NonemptyCut
public import ExactFluid.FluidManifold

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit SplitProjection SplitBridge MemoryPDE SlowGas SlowGas.Modes

/-- A single manifold in the overlap of Propositions 2.7 and 2.9.
The theorem retains the full tracking assertion, moment inversion and
exact flux equation on the graph carrying the first-shell orbit. -/
theorem exact_system {n : Maxwell} {A B d q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered n) d)
    (R : R1 q) (g : GainLarge q n)
    (uniq : Manifold.FiniteUnique q)
    (near : ∀ m M, equilibrium q m M → MatchedMaxwell.Proposition14 q M)
    (kato : Branches.Kato) (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space)
    (brouwer : BrouwerFixedPoint) :
    ∃ ρ₀ c₀ Cstar β cStar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧ 0 < β ∧ 0 < cStar ∧
    ∀ m : Maxwell, m.mean = n.mean → m.temperature = n.temperature → ρ₀ ≤ m.mass →
      (∃ T, Spectrum.linearFlow m T) ∧ (∃ M, equilibrium q m M) ∧
      ∀ T, Spectrum.linearFlow m T →
      (∃ γ, Cstar/m.mass ≤ γ ∧ γ < cStar*m.mass ∧ Spectrum.cut T (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        (∃ z, Spectrum.eigen T z ∧ z ≠ 0 ∧ z.re = -σ ∧
          ∀ w, Spectrum.eigen T w → w ≠ 0 → w.re ≤ z.re) ∧
        ∃ K : Finset Wave, ∀ γ, Cstar/m.mass ≤ γ → γ ≤ cStar*m.mass →
          Spectrum.cut T (β*m.mass) γ → ∀ M, equilibrium q m M →
          ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
            (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F)
            (U : Box → E →ₗᵢ[ℝ] E) (J : Fields K →L[ℝ] E),
            Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧
            (∀ x k, Fluid.active q (D.i x) k → k ∈ K) ∧
            (∀ x, J (moments q K (D.i x)) = x) ∧ HasSlowPlane q m σ D.i F.R ∧
            ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ h : E → Gas,
              FluidGraph q M D.i D.data δ γ U h ∧
              closedLaw q (graphSet M D.i h δ) K J ∧
              ∀ ε > (0:ℝ), ∃ f : Orbit,
                Decays q σ M (graphSet M D.i h δ) f ∧ (∀ t, ‖f t - M‖ < ε) ∧
                (∀ t, shift (quarter+quarter) (f t) ≠ f t) := by
  have rz := rieszTheorem_of_singleOperatorRiesz riesz
  obtain ⟨s,hs,hfluid⟩ := proposition_2_7 n hA hB hg rows hd gap rz brouwer
  obtain ⟨ρ,c₀,Cstar,hρ,hc,hC,h⟩ := proposition_2_9 hA hB hg rows hd gap g kato
  obtain ⟨_,G₀⟩ := rows (centered n)
  obtain ⟨f⟩ := Branches.hard_sphere hA hB (hg _) hd gap G₀ kato
  obtain ⟨H⟩ := Branches.local_spectrum f hA hB (hg _) hd gap
  obtain ⟨b,_,hcut⟩ := MassCutoff.admissible_for_large_mass g H hC hs
  refine ⟨max ρ b,c₀,Cstar,_,s,hρ.trans_le (le_max_left _ _),hc,hC,MassCutoff.ratio_pos g,hs,?_⟩
  intro m hu ht hm
  obtain ⟨g',_,he,hT,hw⟩ := h m hu ht ((le_max_left _ _).trans hm)
  refine ⟨hT,(SlowGas.exists_unique_equilibrium q m).exists,?_⟩
  intro T hT
  obtain ⟨_,G⟩ := rows m
  obtain ⟨γ,hlo,hhi,had⟩ := hcut m hu ht ((le_max_right _ _).trans hm)
  rw [MassCutoff.ceilingRate_transport] at had
  obtain ⟨_,σ,h₁,h₂,hσ,hz,horb⟩ := hw T hT
  obtain ⟨K,hK⟩ := hfluid m.mass m.mass_pos
  refine ⟨⟨γ,hlo,hhi,(PlaneWave.cutoff hT hA hB (hg m) G _ _).mpr had⟩,σ,h₁,h₂,hσ,hz,K,?_⟩
  intro γ hγ hs' hcut M hM
  rw [← he] at hcut
  obtain ⟨E,_,_,_,F,D,U,J,hr,hk,_,hJ,η,hη,δ₀,h₀,hδ⟩ :=
    hK m ht rfl T hT R g' hM uniq (near _ _ hM) γ hcut hs'
  obtain ⟨W,_⟩ := hδ δ₀ h₀ le_rfl
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,J,hr,W.projection,hk,hJ,
    (horb γ hγ hcut W).1,δ₀,h₀,?_⟩
  intro δ hδ' hle
  obtain ⟨V,hV⟩ := hδ δ hδ' hle
  exact ⟨_,V.built.graph,hV,(horb γ hγ hcut V).2⟩

end ExactFluid
end
