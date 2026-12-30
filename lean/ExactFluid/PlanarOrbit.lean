-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ManifoldTheorem
public import ExactFluid.MassCutoff

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SlowGas SlowGas.Modes SplitProjection MemoryPDE SplitBridge SpectralSplit
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {q γ η δ σ Cstar : ℝ} {m : Maxwell} {M : Gas} {F : Flow E} {D : Split q m F}
    {R : R1 q} {hm : equilibrium q m M} {U : Box → E →ₗᵢ[ℝ] E} {T : Spectrum.Flow}

/-- The slow plane and the nonlinear orbit belong to the same graph
that supplies the positive tracking partner. -/
theorem GraphData.slow (W : GraphData R hm T γ η δ F D U)
    (hs : Slowest m σ Cstar) (hcut : σ < γ) :
    HasSlowPlane q m σ D.i F.R ∧
    ∀ ε > (0:ℝ), ∃ f : Orbit,
      Decays q σ M (graphSet M D.i (Manifold.extend W.built.g) δ) f ∧
      (∀ t, ‖f t - M‖ < ε) ∧ (∀ t, shift (quarter + quarter) (f t) ≠ f t) := by
  constructor
  · rw [← W.group]
    exact W.plane.contains hs hcut
  intro ε hε
  have hgraph : ∃ g : Manifold.Disk E W.built.chart.r → Manifold.Fast W.built.chart.π,
      W.built.chart.sys.Properties g ∧ Manifold.extend W.built.g = Manifold.extend g :=
    ⟨W.built.g,W.built.properties,rfl⟩
  have h := slow_on_same_graph W.plane hgraph hm hs hcut hε
  change ∃ f, Decays q σ M (graphSet M D.i (Manifold.extend W.built.g) W.built.r.δ) f ∧
    (∀ t, ‖f t - M‖ < ε) ∧ (∀ t, shift (quarter + quarter) (f t) ≠ f t) at h
  rw [W.built.radius] at h
  exact h

/-- Proposition 2.9. The rate is minus the largest real part of a
nonzero eigenvalue of the spatial generator. Both constants
and a proportional upper cutoff are fixed before the mass. -/
theorem proposition_2_9 {n : Maxwell} {A B d : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered n) d)
    (g : GainLarge q n) (kato : Branches.Kato) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ m : Maxwell, m.mean = n.mean → m.temperature = n.temperature → ρ₀ ≤ m.mass →
      ∃ g' : GainLarge q m, g'.η = g.η ∧ ceilingRate g' = ceilingRate g / n.mass * m.mass ∧
      (∃ T, Spectrum.linearFlow m T) ∧
      ∀ T, Spectrum.linearFlow m T →
        (∃ γ, Cstar/m.mass ≤ γ ∧ Spectrum.cut T (ceilingRate g') γ) ∧
        ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
          (∃ z, Spectrum.eigen T z ∧ z ≠ 0 ∧ z.re = -σ ∧
            ∀ w, Spectrum.eigen T w → w ≠ 0 → w.re ≤ z.re) ∧
          ∀ γ, Cstar/m.mass ≤ γ → Spectrum.cut T (ceilingRate g') γ →
          ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
            {M : Gas} {F : Flow E} {D : Split q m F} {R : R1 q} {hm : equilibrium q m M}
            {U : Box → E →ₗᵢ[ℝ] E} {η δ : ℝ} (W : GraphData R hm T γ η δ F D U),
            HasSlowPlane q m σ D.i F.R ∧ ∀ ε > (0:ℝ), ∃ f : Orbit,
              Decays q σ M (graphSet M D.i (Manifold.extend W.built.g) δ) f ∧
              (∀ t, ‖f t - M‖ < ε) ∧ (∀ t, shift (quarter + quarter) (f t) ≠ f t) := by
  obtain ⟨hβ,hu⟩ := MassCutoff.uniform_ceiling g
  obtain ⟨ρ₀,c₀,Cstar,hρ,hc,hC,h⟩ := torus_minimum n hA hB hg rows hd gap kato hβ
  refine ⟨ρ₀,c₀,Cstar,hρ,hc,hC,?_⟩
  intro m hmean ht hmass
  obtain ⟨g',he,_,hceil⟩ := hu m hmean ht
  refine ⟨g',he,hceil,SpectralExistence.exists_of_gradFormula hA hB (hg m),?_⟩
  intro T hT
  obtain ⟨hγ,σ,hlo,hhi,hs,heig⟩ := h m ht hmass T hT
  rw [hceil]
  refine ⟨hγ,σ,hlo,hhi,hs,heig,?_⟩
  intro γ hcut _ E _ _ _ M F D R hm U η δ W
  exact W.slow hs (hhi.trans_le hcut)

end ExactFluid
end
