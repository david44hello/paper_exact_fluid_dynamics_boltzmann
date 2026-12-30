-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PlanarLaw
public import ExactFluid.PublicResults

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open PlanarData

/-- Corollary 2.10. Assume the companion Theorem 1.5 for all p > 6, a Maxwellian
and its matched planar data. On any graph of Theorem 2.1 use the graph's
own tracking rate. Given a closed law, a single Lipschitz field on the
coordinate image drives every partner, with no size bound on the datum. -/
theorem Results.planar_on_graph {q : ℝ} (hq : 6 < q) (hc : ∀ p > (6:ℝ), companion p)
    {m : Maxwell} {M : Gas} (he : equilibrium q m M)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {γ δ : ℝ} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
    {U : Box → E →ₗᵢ[ℝ] E} {h : E → Gas} (H : FluidGraph q M i P δ γ U h) :
    (∀ f : Orbit, solution q f → planarDatum (f 0) → sameMoments q (f 0) m →
      ∃ s G, partner q γ (graphSet M i h δ) (tailOrbit f s) G ∧
        (∀ W, partner q γ (graphSet M i h δ) (tailOrbit f s) W → W = G) ∧ planar G) ∧
    ∀ (K : Finset Wave) (J : Fields K →L[ℝ] E), closedLaw q (graphSet M i h δ) K J →
      ∃ (V : E → E) (C : ℝ), 0 ≤ C ∧
        (∀ g ∈ graphSet M i h δ, V (J (moments q K g)) = J (flux q K g)) ∧
        (∀ x ∈ (fun g => J (moments q K g)) '' graphSet M i h δ,
          ∀ y ∈ (fun g => J (moments q K g)) '' graphSet M i h δ, ‖V x - V y‖ ≤ C * ‖x-y‖) ∧
        ∀ (f : Orbit) (s : ℝ≥0) (G : Orbit),
          partner q γ (graphSet M i h δ) (tailOrbit f s) G → fluidODE q K J V G := by
  constructor
  · intro f hf hp hm
    obtain ⟨_,N,info⟩ := PlanarLaw.prescribed (hc q hq) hf hp (m.mass_pos.trans_eq hm.1.symm)
    obtain ⟨_,hN⟩ := PlanarLaw.match_unique info.moments info.eq hm he
    subst N
    exact info.track i P δ γ U h H
  · intro K J hl
    obtain ⟨R,V,C,hC,hR,_,hV,hL,hode⟩ := hl
    refine ⟨V,C,hC,?_,hL,fun _ _ G hG => hode G hG.1 hG.2.1⟩
    intro g hg
    rw [hV,hR g hg]

open SpectralSplit SplitBridge MemoryPDE

/-- Corollary 2.10 with both constructions. Use the companion estimates and
planar theorem at q > 6, finite uniqueness, stability at the matched gas,
positive Grad coefficients with global identity and rows, the centered
unit-mass gap, Riesz and Brouwer. For a solution with planar initial data
and matching totals, track it from some time on each given graph.
The second clause constructs graphs, partners and a closed law together. -/
theorem Results.planar {q A B c : ℝ} {m : Maxwell} {M : Gas}
    (R : R1 q) (g : GainLarge q m) (he : equilibrium q m M)
    (hu : Manifold.FiniteUnique q) (hn : MatchedMaxwell.Proposition14 q M)
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ n, Physical.GradFormula n A B)
    (rows : ∀ n, ∃ C, Flights.Grad (Physical.kernel n A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit m) c)
    (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space) (brouwer : BrouwerFixedPoint)
    (hp : companion q) (f : Orbit) (hf : solution q f) (hplan : planarDatum (f 0))
    (hm : sameMoments q (f 0) m) :
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (δ γ : ℝ) (U : Box → E →ₗᵢ[ℝ] E)
      (h : E → Gas), FluidGraph q M i P δ γ U h →
      ∃ s G, partner q γ (graphSet M i h δ) (tailOrbit f s) G ∧
        (∀ W, partner q γ (graphSet M i h δ) (tailOrbit f s) W → W = G) ∧ planar G) ∧
    ∃ (K : Finset Wave) (b : ℝ), 0 < b ∧ (∃ T, Spectrum.linearFlow m T) ∧
      ∀ T, Spectrum.linearFlow m T → ∀ γ > (0:ℝ), γ < b →
      Spectrum.cut T (ceilingRate g) γ ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
        (U : Box → E →ₗᵢ[ℝ] E) (J : Fields K →L[ℝ] E), Results.Coordinates q m T γ i P ∧
        ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ h s G, FluidGraph q M i P δ γ U h ∧
          closedLaw q (graphSet M i h δ) K J ∧ partner q γ (graphSet M i h δ) (tailOrbit f s) G ∧
          (∀ W, partner q γ (graphSet M i h δ) (tailOrbit f s) W → W = G) ∧ planar G ∧
          ∃ V : E → E, fluidODE q K J V G ∧
            ∀ u ∈ graphSet M i h δ, V (J (moments q K u)) = J (flux q K u) := by
  obtain ⟨cap,_,build⟩ := corollary_2_10 m hA hB hg rows hc gap
    (rieszTheorem_of_singleOperatorRiesz riesz) brouwer
  obtain ⟨K,hK⟩ := build m.mass m.mass_pos
  have H := (hK R hp hu f hf hplan hm.1 (MatchedMaxwell.temp_eq hm)).2 hm he g hn
  obtain ⟨b,hb,hb'⟩ := H.interval
  refine ⟨H.track,K,b,hb,H.flow,?_⟩
  intro T hT γ hγ hlt
  obtain ⟨had,hcap⟩ := hb' T hT γ hγ hlt
  obtain ⟨E,_,_,_,F,D,U,J,η,C,hη,_,hr,proj,_,family⟩ := H.fluid_family hT had hcap
  obtain ⟨δ₀,h₀,disks⟩ := family η hη le_rfl
  refine ⟨had,E,inferInstance,inferInstance,inferInstance,D.i,D.data,U,J,
    Results.coordinates hr proj,δ₀,h₀,?_⟩
  intro δ hd hle
  obtain ⟨⟨W⟩,all⟩ := disks δ hd hle
  obtain ⟨s,G,⟨track,uniq,plane⟩,_,law,_,V,_,_,ode,_,fluxes,_⟩ := all W
  exact ⟨_,s,G,W.built.graph,law,track,uniq,plane,V,ode,fluxes⟩

end ExactFluid
end
