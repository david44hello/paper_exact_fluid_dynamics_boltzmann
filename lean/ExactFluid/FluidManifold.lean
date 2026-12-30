-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PlanarOrbit
public import ExactFluid.PrimitiveLaw

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit MemoryPDE SplitProjection SplitBridge

/-- Recover the positive bilinear formulation from the signed estimate
and the first-moment estimate for the loss. -/
theorem companion_bound {q : ℝ} (R : R1 q) : Conservation.CompanionBound q := by
  let L := PositiveFlow.Model.lossEstimate R
  refine ⟨R.C + 3*L.C,by have := R.pos; have := L.pos; positivity,?_⟩
  intro g h A B hg hh hA hB h₁ h₂
  let f := fun w => |g w|
  let u := fun w => |h w|
  have hf : Weighted q A f := ⟨hg.abs,by simpa [f,poly] using h₁⟩
  have hu : Weighted q B u := ⟨hh.abs,by simpa [u,poly] using h₂⟩
  filter_upwards [R.bound hf hu,L.bound hA hB hf hu,L.bound hB hA hu hf] with v hq hv hw
  have hq' := (mul_le_mul_of_nonneg_right (le_abs_self _) (poly_pos q v).le).trans hq.2
  have hv' := (mul_le_mul_of_nonneg_right (le_abs_self _) (poly_pos q v).le).trans hv
  have hw' := (mul_le_mul_of_nonneg_right (le_abs_self _) (poly_pos q v).le).trans hw
  unfold PositiveFlow.Model.lossOp poly at hv' hw'
  unfold collision poly at hq'
  change bracket v ^ q * (gain f u v + f v * collisionRate u v + u v * collisionRate f v) ≤ _
  linarith only [hq',hv',hw']

/-- The quantitative form of Proposition 2.7. The chart is chosen
after the left inverse of the velocity moments. Recovery and the
closed conservation equations hold on the very graph of Theorem 2.1,
with the same cut and tracking rate. -/
theorem proposition_2_7 (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
      ∀ (T : Spectrum.Flow), Spectrum.linearFlow m T →
      ∀ {q : ℝ} {M : Gas} (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M),
        Manifold.FiniteUnique q → MatchedMaxwell.Proposition14 q M →
      ∀ γ, Spectrum.cut T (ceilingRate g) γ → γ ≤ cStar * ρ →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F)
        (U : Box → E →ₗᵢ[ℝ] E) (J : Fields K →L[ℝ] E),
        Spectrum.representsSpace m T q γ D.i ∧
        (∀ x k, Fluid.active q (D.i x) k → k ∈ K) ∧
        Function.Injective (fun x => moments q K (D.i x)) ∧
        (∀ x, J (moments q K (D.i x)) = x) ∧
        ∃ η > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
          ∃ W : GraphData R hm T γ η δ F D U,
            closedLaw q (graphSet M D.i (Manifold.extend W.built.g) δ) K J := by
  obtain ⟨s,hs,h⟩ := slow_space_recovery n hA hB hg rows hc gap riesz
  refine ⟨s,hs,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro m ht hmass T hT q M R g hm hu hn γ hcut hγ
  obtain ⟨_,G⟩ := rows m
  obtain ⟨E,_,_,_,F,D,U,hr,_,hgraph⟩ := manifold_at R g hm hu hn (hg m) G riesz brouwer hT hcut
  obtain ⟨hk,hinj,J,η,hη,hJ,hrec⟩ := hK m ht hmass T hT q _ _ R.exponent (ceiling_lt g)
    hcut hγ D.i (Function.LeftInverse.injective D.data_i) hr
    (StarChart.Scattering.invariants R.exponent) (companion_bound R)
  obtain ⟨δ₀,h₀,hδ⟩ := hgraph η hη
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,J,hr,hk,hinj,hJ,η,hη,δ₀,h₀,?_⟩
  intro δ hd hle
  obtain ⟨W⟩ := hδ δ hd hle
  refine ⟨W,hrec _ _ _ ?_⟩
  intro x _ y _
  simpa only [dist_eq_norm] using (W.built.lip.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right W.built.slope dist_nonneg)

end ExactFluid
end
