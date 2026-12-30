-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Invariant
public import ExactFluid.FluidLaw

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlanarData

theorem all_times {q : ℝ} {u : Gas} (hp : planarDatum u) {F : Orbit} (hf : solution q F)
    (h0 : F 0 = u) (hu : ∀ G, solution q G → G 0 = u → G = F) : planar F := by
  intro a ha t
  have he : translate a F 0 = u := by
    change shift a (F 0) = _
    rw [h0,hp a ha]
  exact congrFun (hu (translate a F) (hf.shifted a) he) t

/-- Corollary 2.10 with arbitrary-size data. The final implication applies
the common conservation law whenever the chosen graph has fluid coordinates. -/
theorem corollary {q : ℝ} (hq : 6 < q) (R1 : ∀ p > (6:ℝ), companion p) (u : Gas) (hn : nonnegative u)
    (hp : planarDatum u) (hm : 0 < totalMass q u) :
    ∃ (F : Orbit) (m : Maxwell) (M : Gas), solution q F ∧ F 0 = u ∧ sameMoments q u m ∧
      equilibrium q m M ∧ planar F ∧ (∀ G, solution q G → G 0 = u → G = F) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (δ γ : ℝ) (A : Box → E →ₗᵢ[ℝ] E)
        (h : E → Gas), FluidGraph q M i P δ γ A h →
        ∃ s : ℝ≥0, ∃ G : Orbit, partner q γ (graphSet M i h δ) (tailOrbit F s) G ∧
          (∀ J, partner q γ (graphSet M i h δ) (tailOrbit F s) J → J = G) ∧ planar G ∧
          ∀ (K : Finset Wave) (D : Fields K →L[ℝ] E), closedLaw q (graphSet M i h δ) K D →
            ∃ (V : E → E) (C : ℝ), 0 ≤ C ∧ fluidODE q K D V G ∧
              (∀ t, V (D (moments q K (G t))) = D (flux q K (G t))) ∧
              (∀ t s, ‖V (D (moments q K (G t))) - V (D (moments q K (G s)))‖ ≤
                C * ‖D (moments q K (G t)) - D (moments q K (G s))‖) := by
  obtain ⟨F,m,M,hF,h0,hmatch,heq,hdec,hu⟩ := R1 q hq u hn hp hm
  have hplan := all_times hp hF h0 hu
  refine ⟨F,m,M,hF,h0,hmatch,heq,hplan,hu,?_⟩
  intro E _ _ i P δ γ A h hg
  obtain ⟨s,G,hG,huniq,hpl⟩ := hg.planar_partner hF hplan hdec
  refine ⟨s,G,hG,huniq,hpl,?_⟩
  intro K D hl
  obtain ⟨R,V,C,hC,hR,_,hV,hL,hs⟩ := hl
  refine ⟨V,C,hC,hs G hG.1 hG.2.1,?_,?_⟩
  · intro t
    rw [hV,hR _ (hG.2.1 t)]
  · intro t s
    exact hL _ ⟨_,hG.2.1 t,rfl⟩ _ ⟨_,hG.2.1 s,rfl⟩

end PlanarData

end ExactFluid
end
