-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.BuildGraph
public import ExactFluid.SpectralExistence

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit SplitProjection SplitBridge OuterCutoff
open MemoryPDE (R1 GainLarge)

/-- All data fixed before the choice of graph radius. In particular
the Euclidean norm, projection and tracking rate are independent of the
accuracy requested of the tangent approximation. -/
def ManifoldAt {q : ℝ} {m : Maxwell} {M : Gas} (R : R1 q) (hm : equilibrium q m M)
    (T : Spectrum.Flow) (γ : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E),
    Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧
    ∀ η > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
      Nonempty (GraphData R hm T γ η δ F D U)

variable {q : ℝ} {m : Maxwell} {M : Gas} {A B C γ : ℝ}

theorem manifold_at (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M)
    (uniq : Manifold.FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint)
    {T : Spectrum.Flow} (hT : Spectrum.linearFlow m T) (hc : Spectrum.cut T (ceilingRate g) γ) :
    ManifoldAt R hm T γ := by
  let P := ModeEnergy.data hT hg G
  obtain ⟨a,b,ha,hag,hgb,hb,Q,F,D,H,hL,⟨J,hJ⟩,hi,hj,hrep,_,_,
    ⟨fd,Z,_,rep⟩,hw⟩ := physical_split hT hg G riesz R g hc
  have hre : Spectrum.representsSpace m T q γ D.i := by
    change Spectrum.representsSpace m (Raw.normalized T) q γ D.i at hrep
    unfold Spectrum.representsSpace at hrep ⊢
    rwa [Raw.same_generators] at hrep
  obtain ⟨μ,haμ,hμ⟩ := exists_between hag
  let d := H.adapted (hag.trans hgb) P.shift_commutes haμ
  have ht (t : ℝ) (h : 0 ≤ t) (x : Spectrum.Space) : P.evolution.S t x = T t x :=
    congrArg (fun U : Module.End ℂ Spectrum.Space => U x) (Raw.agrees T h)
  have ho : FirstShellOrbits m (flow P.evolution.S) :=
    (show FirstShellOrbits m T from first_wave hT hg G).of_agrees ht
  have hsp : Spectrum.representsSpace m T q γ (D.change d.change).i := by
    have hh := represents_change hrep d
    change Spectrum.representsSpace m (Raw.normalized T) q γ _ at hh
    unfold Spectrum.representsSpace at hh ⊢
    rwa [Raw.same_generators] at hh
  obtain ⟨C',hC',hprop⟩ := hw γ ⟨hag,hgb⟩
  refine ⟨realSlow P.evolution.S γ,inferInstance,inferInstance,H.finite,F.change d.change,
    D.change d.change,d.T,hsp,hL.projects hj ht d.change,?_⟩
  intro η hη
  exact construct (P:=P.evolution) (γ:=γ) (Q:=Q) (F:=F) (D:=D) R g hm uniq near (brouwer _) rfl P.linear ht ho P.shift_commutes
    H hL J hJ hi hj hre rep hC' hprop (hag.trans hgb) haμ hμ d hη

/-- Theorem 2.1 on the fixed polynomial space. The cutoff depends only
on the Maxwellian and the velocity estimate. The rate in part (iii)
is γ itself, strictly greater than every slow eigenvalue's decay rate. -/
theorem theorem_2_1 (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M)
    (uniq : Manifold.FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint) :
    0 < ceilingRate g ∧
      (∃ T, Spectrum.linearFlow m T) ∧
      ∀ T, Spectrum.linearFlow m T → ∀ γ, Spectrum.cut T (ceilingRate g) γ →
      (∀ z : ℂ, Spectrum.eigen T z → -γ < z.re → -z.re < γ) ∧
      ManifoldAt R hm T γ :=
  ⟨ceiling_pos g,SpectralExistence.exists_of_gradFormula hA hB hg,fun _ hT _ hc =>
    ⟨fun _ _ h => by linarith,manifold_at R g hm uniq near hg G riesz brouwer hT hc⟩⟩

end ExactFluid
end
