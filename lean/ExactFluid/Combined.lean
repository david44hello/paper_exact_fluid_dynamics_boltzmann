-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FluidManifold

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit SplitBridge MemoryPDE SlowGas SlowGas.Modes SplitProjection

/-- The planar conclusion with the graph and the slow plane both
constructed. All weights here are at the same Maxwellian. -/
def RealizedPlane (q : ℝ) (m : Maxwell) (M : Gas) (T : Spectrum.Flow)
    (γ σ : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F)
    (U : Box → E →ₗᵢ[ℝ] E),
    Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧
    HasSlowPlane q m σ D.i F.R ∧
    ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ h : E → Gas,
      FluidGraph q M D.i D.data δ γ U h ∧
      ∀ ε > (0:ℝ), ∃ f : Orbit, Decays q σ M (graphSet M D.i h δ) f ∧
        (∀ t, ‖f t - M‖ < ε) ∧ (∀ t, shift (quarter + quarter) (f t) ≠ f t)

theorem ManifoldAt.plane {q γ σ Cstar : ℝ} {m : Maxwell} {M : Gas}
    {T : Spectrum.Flow} {R : R1 q} {hm : equilibrium q m M}
    (h : ManifoldAt R hm T γ) (hs : Slowest m σ Cstar) (hcut : σ < γ) :
    RealizedPlane q m M T γ σ := by
  obtain ⟨E,_,_,_,F,D,U,hr,hp,hg⟩ := h
  obtain ⟨δ₀,h₀,hd⟩ := hg 1 one_pos
  obtain ⟨W⟩ := hd δ₀ h₀ le_rfl
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,hr,hp,(W.slow hs hcut).1,δ₀,h₀,?_⟩
  intro δ hδ hle
  obtain ⟨W'⟩ := hd δ hδ hle
  exact ⟨_,W'.built.graph,(W'.slow hs hcut).2⟩

/-- The full existence assertion of Proposition 2.9. For every admissible
cutoff at or above the lower threshold the planar solution lies on a
nonnegative graph with the tracking property. For a cutoff and graph
with both this orbit and the closed fluid law see exact_system. -/
theorem planar_existence {n : Maxwell} {A B d q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered n) d)
    (R : R1 q) (g : GainLarge q n)
    (uniq : Manifold.FiniteUnique q)
    (near : ∀ m M, equilibrium q m M → MatchedMaxwell.Proposition14 q M)
    (kato : Branches.Kato) (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint) :
    ∃ ρ₀ c₀ Cstar β cStar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧ 0 < β ∧ 0 < cStar ∧
    ∀ m : Maxwell, m.mean = n.mean → m.temperature = n.temperature → ρ₀ ≤ m.mass →
      (∃ T, Spectrum.linearFlow m T) ∧
      ∀ T, Spectrum.linearFlow m T →
      (∃ γ, Cstar/m.mass ≤ γ ∧ γ < cStar*m.mass ∧ Spectrum.cut T (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        (∃ z, Spectrum.eigen T z ∧ z ≠ 0 ∧ z.re = -σ ∧
          ∀ w, Spectrum.eigen T w → w ≠ 0 → w.re ≤ z.re) ∧
        ∀ γ, Cstar/m.mass ≤ γ → Spectrum.cut T (β*m.mass) γ →
          ∀ M, equilibrium q m M → RealizedPlane q m M T γ σ := by
  obtain ⟨s,hs,_⟩ := proposition_2_7 n hA hB hg rows hd gap riesz brouwer
  obtain ⟨ρ,c₀,Cstar,hρ,hc,hC,h⟩ := proposition_2_9 hA hB hg rows hd gap g kato
  obtain ⟨_,G₀⟩ := rows (centered n)
  obtain ⟨f⟩ := Branches.hard_sphere hA hB (hg _) hd gap G₀ kato
  obtain ⟨H⟩ := Branches.local_spectrum f hA hB (hg _) hd gap
  obtain ⟨b,_,hcut⟩ := MassCutoff.admissible_for_large_mass g H hC hs
  refine ⟨max ρ b,c₀,Cstar,_,s,hρ.trans_le (le_max_left _ _),hc,hC,MassCutoff.ratio_pos g,hs,?_⟩
  intro m hu ht hm
  obtain ⟨g',_,he,hT,hw⟩ := h m hu ht ((le_max_left _ _).trans hm)
  refine ⟨hT,?_⟩
  intro T hT
  obtain ⟨_,G⟩ := rows m
  obtain ⟨γ,hlo,hhi,had⟩ := hcut m hu ht ((le_max_right _ _).trans hm)
  rw [MassCutoff.ceilingRate_transport] at had
  obtain ⟨_,σ,h₁,h₂,hσ,hz,_⟩ := hw T hT
  refine ⟨⟨γ,hlo,hhi,(PlaneWave.cutoff hT hA hB (hg m) G _ _).mpr had⟩,σ,h₁,h₂,hσ,hz,?_⟩
  intro γ hc' hγ M hM
  rw [← he] at hγ
  exact (manifold_at R g' hM uniq (near _ _ hM) (hg m) G riesz brouwer hT hγ).plane hσ
    (h₂.trans_le hc')

end ExactFluid
end
