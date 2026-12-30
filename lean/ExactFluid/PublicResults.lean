-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.ExactSystem
public import ExactFluid.Combined

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Results
open SpectralSplit SplitProjection SplitBridge MemoryPDE SlowGas SlowGas.Modes

theorem coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q γ : ℝ} {m : Maxwell} {T : Spectrum.Flow} {F : Flow E} {D : Split q m F}
    (hr : Spectrum.representsSpace m T q γ D.i) (hp : IsProjection T γ D) :
    Coordinates q m T γ D.i D.data := by
  obtain ⟨S,Q,ht,he,_⟩ := hp
  refine ⟨D.data_i,hr,S,Q,ht,?_⟩
  intro f y hy
  rw [D.data_agree hy,← he]
  filter_upwards [state_density (D.same (F.P y)),up_ae (D.j (F.P y))] with z hz hw
  rw [hz,Spectrum.actual,hw,Complex.ofReal_mul]
  rfl

/-- Theorem 2.1 in state and spectral coordinates. -/
theorem manifold {q A B C : ℝ} {m : Maxwell} {M : Gas}
    (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M)
    (uniq : Manifold.FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space) (brouwer : BrouwerFixedPoint) :
    0 < ceilingRate g ∧ (∃ T, Spectrum.linearFlow m T) ∧ ∀ T, Spectrum.linearFlow m T →
      (∀ ε > (0:ℝ), ∃ γ, γ < ε ∧ Spectrum.cut T (ceilingRate g) γ) ∧
      ∀ γ, Spectrum.cut T (ceilingRate g) γ →
        (∀ z : ℂ, Spectrum.eigen T z → -γ < z.re → -z.re < γ) ∧
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
          (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
          (U : Box → E →ₗᵢ[ℝ] E), Coordinates q m T γ i P ∧
          (∀ a x, shift a (i x) = i (U a x)) ∧ (∀ a f, P (shift a f) = U a (P f)) ∧
          ∀ η > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
            ∃ h : E → Gas, FluidGraph q M i P δ γ U h ∧
              ∀ x y, ‖h x - h y‖ ≤ η * ‖x - y‖ := by
  obtain ⟨hg',he,h⟩ := manifold_nonempty R g hm uniq near hA hB hg G riesz brouwer
  refine ⟨hg',he,?_⟩
  intro T hT
  obtain ⟨_,hn,hcut⟩ := h T hT
  refine ⟨hn,?_⟩
  intro γ hc
  obtain ⟨hrate,E,_,_,_,F,D,U,hr,hp,hg⟩ := hcut γ hc
  obtain ⟨d,hd,hgraphs⟩ := hg 1 one_pos
  obtain ⟨exampleGraph⟩ := hgraphs d hd le_rfl
  have sym := exampleGraph.built.equations.translations
  refine ⟨hrate,E,inferInstance,inferInstance,inferInstance,D.i,D.data,U,coordinates hr hp,
    sym.include_map,sym.project,?_⟩
  intro η hη
  obtain ⟨δ₀,h₀,hδ⟩ := hg η hη
  refine ⟨δ₀,h₀,?_⟩
  intro δ hd hle
  obtain ⟨W⟩ := hδ δ hd hle
  refine ⟨_,W.built.graph,?_⟩
  intro x y
  simpa only [dist_eq_norm] using (W.built.lip.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right W.built.slope dist_nonneg)

/-- Proposition 2.7 with the same positive graph and fixed-rate partner. -/
theorem fluid (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space) (brouwer : BrouwerFixedPoint) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
      ∀ (T : Spectrum.Flow), Spectrum.linearFlow m T →
      ∀ {q : ℝ} {M : Gas} (_ : R1 q) (g : GainLarge q m) (_ : equilibrium q m M),
        Manifold.FiniteUnique q → MatchedMaxwell.Proposition14 q M →
      ∀ γ, Spectrum.cut T (ceilingRate g) γ → γ ≤ cStar * ρ →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
        (U : Box → E →ₗᵢ[ℝ] E) (J : Fields K →L[ℝ] E),
        Coordinates q m T γ i P ∧ (∀ x k, Fluid.active q (i x) k → k ∈ K) ∧
        Function.Injective (fun x => moments q K (i x)) ∧
        (∀ x, J (moments q K (i x)) = x) ∧
        ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
          ∃ h : E → Gas, FluidGraph q M i P δ γ U h ∧ closedLaw q (graphSet M i h δ) K J := by
  obtain ⟨s,hs,h⟩ := proposition_2_7 n hA hB hg rows hc gap
    (rieszTheorem_of_singleOperatorRiesz riesz) brouwer
  refine ⟨s,hs,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro m ht hm T hT q M R g he hu hn γ hcut hγ
  obtain ⟨E,_,_,_,F,D,U,J,hr,hk,hi,hJ,_,_,δ₀,h₀,hδ⟩ :=
    hK m ht hm T hT R g he hu hn γ hcut hγ
  obtain ⟨W,_⟩ := hδ δ₀ h₀ le_rfl
  refine ⟨E,inferInstance,inferInstance,inferInstance,D.i,D.data,U,J,coordinates hr W.projection,
    hk,hi,hJ,δ₀,h₀,?_⟩
  intro δ hd hle
  obtain ⟨V,hV⟩ := hδ δ hd hle
  exact ⟨_,V.built.graph,hV⟩

/-- Proposition 2.9 with the slow orbit and the locally invariant graph
constructed together for every admissible cutoff above the threshold. -/
theorem slow {n : Maxwell} {A B d q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered n) d)
    (R : R1 q) (g : GainLarge q n)
    (uniq : Manifold.FiniteUnique q)
    (near : ∀ m M, equilibrium q m M → MatchedMaxwell.Proposition14 q M)
    (kato : Branches.Kato) (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space)
    (brouwer : BrouwerFixedPoint) :
    ∃ ρ₀ c₀ Cstar β : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧ 0 < β ∧
    ∀ m : Maxwell, m.mean = n.mean → m.temperature = n.temperature → ρ₀ ≤ m.mass →
      (∃ T, Spectrum.linearFlow m T) ∧ ∀ T, Spectrum.linearFlow m T →
      (∃ γ, Cstar/m.mass ≤ γ ∧ Spectrum.cut T (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        (∃ z, Spectrum.eigen T z ∧ z ≠ 0 ∧ z.re = -σ ∧
          ∀ w, Spectrum.eigen T w → w ≠ 0 → w.re ≤ z.re) ∧
        ∀ γ, Cstar/m.mass ≤ γ → Spectrum.cut T (β*m.mass) γ →
        ∀ M, equilibrium q m M →
          ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
            (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
            (U : Box → E →ₗᵢ[ℝ] E) (S : ℝ → E →L[ℝ] E),
            Coordinates q m T γ i P ∧ HasSlowPlane q m σ i S ∧
            ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ h : E → Gas,
              FluidGraph q M i P δ γ U h ∧
              ∀ ε > (0:ℝ), ∃ f : Orbit, Decays q σ M (graphSet M i h δ) f ∧
                (∀ t, ‖f t - M‖ < ε) ∧ (∀ t, shift (quarter+quarter) (f t) ≠ f t) := by
  obtain ⟨ρ,c₀,Cstar,β,_,hρ,hc,hC,hβ,_,h⟩ := planar_existence hA hB hg rows
    hd gap R g uniq near kato (rieszTheorem_of_singleOperatorRiesz riesz) brouwer
  refine ⟨ρ,c₀,Cstar,β,hρ,hc,hC,hβ,?_⟩
  intro m hu ht hm
  obtain ⟨he,hT⟩ := h m hu ht hm
  refine ⟨he,?_⟩
  intro T hlin
  obtain ⟨⟨γ,hl,_,hcut⟩,σ,hlo,hhi,hσ,hz,hg⟩ := hT T hlin
  refine ⟨⟨γ,hl,hcut⟩,σ,hlo,hhi,hσ,hz,?_⟩
  intro γ h₁ h₂ M hM
  obtain ⟨E,_,_,_,F,D,U,hr,hp,hplane,hgraph⟩ := hg γ h₁ h₂ M hM
  exact ⟨E,inferInstance,inferInstance,inferInstance,D.i,D.data,U,F.R,coordinates hr hp,hplane,hgraph⟩

end Results

end ExactFluid
end
