-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Remark 2.8 for the spectral split and the full graph disk.
module
public import ExactFluid.SmallRegimeMoments
public import ExactFluid.SmallRegimeRates
public import ExactFluid.SmallRegimeTracking

@[expose] public section
noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology SpectralSplit SplitProjection SplitBridge
open MemoryPDE (R1 GainLarge)
open MaxwellResidual MatchedMaxwell SlowGas.Modes
open scoped ENNReal NNReal RealInnerProductSpace

namespace SmallRegime

variable {q γ η δ : ℝ} {m : Maxwell} {M : Gas} {R : R1 q} {hm : equilibrium q m M}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Flow E} {D : Split q m F} {U : Box → E →ₗᵢ[ℝ] E} {T : Spectrum.Flow}
    {K : Finset Wave}

/-- All radii use the very same split, Euclidean norm and translations. -/
def Family (R : R1 q) (hm : equilibrium q m M) (T : Spectrum.Flow) (γ : ℝ)
    {F : Flow E} (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E) : Prop :=
  ∀ η > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
    Nonempty (GraphData R hm T γ η δ F D U)

/-- Small mass or small product. The five moments give all the coordinates.
The radius d works simultaneously for every graph of this split, with no
slope restriction. The last clause supplies actual graphs at all smaller
construction radii, including the closed law and tracking. -/
structure Conserved (R : R1 q) (hm : equilibrium q m M) (T : Spectrum.Flow)
    (γ : ℝ) {F : Flow E} (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E) (K : Finset Wave) : Prop where
  support : ∀ k, (∃ x, Fluid.active q (D.i x) k) ↔ k = 0
  rank : Module.finrank ℝ E = 5
  tangent_space : D.i.range = (tangent R.exponent m).range
  projection_eq : D.i.comp D.data = projection R.exponent m M
  kernel : ∀ g, D.data g = 0 ↔ totals q g = 0
  coordinates : Function.Bijective (fun x => totals q (D.i x))
  disks : ∃ (J : Gas → Gas) (d C : ℝ) (L : Fields K →L[ℝ] E),
    0 < d ∧ 0 < C ∧ J M = M ∧ HasStrictFDerivAt (fun x => J (M + D.i x)) D.i 0 ∧
    (∀ x, L (moments q K (D.i x)) = x) ∧
    (∀ {η δ : ℝ}, δ ≤ d → ∀ W : GraphData R hm T γ η δ F D U,
      WholeDisk q M D.i D.data (Manifold.extend W.built.g) δ J C ∧
      closedLaw q (graphSet M D.i (Manifold.extend W.built.g) δ) K L) ∧
    ∀ η > (0:ℝ), ∃ δ₀ > (0:ℝ), δ₀ ≤ d ∧ ∀ δ > (0:ℝ), δ ≤ δ₀ →
      ∃ W : GraphData R hm T γ η δ F D U,
        WholeDisk q M D.i D.data (Manifold.extend W.built.g) δ J C ∧
        closedLaw q (graphSet M D.i (Manifold.extend W.built.g) δ) K L ∧
        (∀ v ∈ graphSet M D.i (Manifold.extend W.built.g) δ, ∃ n, equilibrium q n v) ∧
        (∀ G : Orbit, solution q G → G 0 ∈ graphSet M D.i (Manifold.extend W.built.g) δ →
          G = fun _ => G 0) ∧
        (∃ r > (0:ℝ), ∀ X : Orbit, solution q X → dist (X 0) M < r →
          ∃ v ∈ graphSet M D.i (Manifold.extend W.built.g) δ, Matches q (X 0) v ∧
            tracks γ X (fun _ => v) ∧
            ∀ Y, partner q γ (graphSet M D.i (Manifold.extend W.built.g) δ) X Y ↔
              Y = fun _ => v)

/-- This implication only uses a single trial graph to identify the
tangent. Its unspecified neighborhood of equilibria is never used as
a radius for the final graph. -/
theorem conserved_of_injective (hu : Manifold.FiniteUnique q)
    (build : Family R hm T γ D U) (recov : Centered.Recovery q K D.i)
    (projected : ∀ g, totals q (D.i (D.data g)) = totals q g)
    (hinj : Function.Injective (fun x => totals q (D.i x)))
    (hzero : ∀ k, k ≠ 0 → ∀ x, ¬ Fluid.active q (D.i x) k) :
    Conserved R hm T γ D U K := by
  have hq := R.exponent
  have hker (g : Gas) : D.data g = 0 ↔ totals q g = 0 := by
    rw [← projected g]
    have h0 : totals q (D.i 0) = 0 := by rw [map_zero,← momentMap_apply hq,map_zero]
    exact ⟨fun he => by rw [he,h0],fun he => hinj (he.trans h0.symm)⟩
  have hf := fun g => (hker g).mp
  have hsurj : Function.Surjective (fun x => totals q (D.i x)) := by
    intro v
    obtain ⟨p,hp⟩ := (moment_bijective hq hm).surjective v
    refine ⟨D.data (tangent hq m p),?_⟩
    dsimp only
    rw [projected,← momentMap_apply hq]
    exact hp
  obtain ⟨r,hr,hg⟩ := build 1 one_pos
  obtain ⟨W⟩ := hg r hr le_rfl
  obtain ⟨c,hrc⟩ := realizes_of_injective hq hm W.built.graph D.data_i hinj
  obtain ⟨he,ht,hdim⟩ := conserved_space hq hm hrc hf
  refine ⟨?_,hdim,ht,he,hker,⟨hinj,hsurj⟩,?_⟩
  · intro k
    constructor
    · rintro ⟨x,hx⟩
      exact by_contra fun hk => hzero k hk x hx
    · rintro rfl
      obtain ⟨x,hx⟩ := hsurj (fun _ => 1)
      refine ⟨x,?_⟩
      intro h
      have hh := ModeEnergy.inactive_moment (g:=D.i x) (k:=0) hq (fun h' => h' h) 0
      rw [ModeEnergy.zero_moment,show totals q (D.i x) = _ from hx] at hh
      simp at hh
  obtain ⟨J,d,C,hd,hC,h0,hder,hs⟩ := uniform_disk R hm hrc hf
  obtain ⟨_,_,L,ε,hε,hL,hlaw⟩ := recov
  let b := min d (ε / (2*C))
  have hb : 0 < b := lt_min hd (by positivity)
  have all {η δ : ℝ} (hδ : δ ≤ b) (W : GraphData R hm T γ η δ F D U) :
      WholeDisk q M D.i D.data (Manifold.extend W.built.g) δ J C ∧
      closedLaw q (graphSet M D.i (Manifold.extend W.built.g) δ) K L := by
    have H := hs (hδ.trans (min_le_left _ _)) W.built
    refine ⟨H,hlaw _ _ _ ?_⟩
    intro x hx y hy
    rw [Metric.mem_ball,dist_zero_right] at hx hy
    have hsmall := (le_div_iff₀' (by positivity : 0 < 2*C)).mp
      (hδ.trans (min_le_right _ _))
    apply (H.difference _ hx _ hy).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith
  refine ⟨J,b,C,L,hb,hC,h0,hder,hL,@all,?_⟩
  intro η hη
  obtain ⟨a,ha,hg⟩ := build η hη
  refine ⟨min a b,lt_min ha hb,min_le_right _ _,?_⟩
  intro δ hδ hle
  obtain ⟨W'⟩ := hg δ hδ (hle.trans (min_le_left _ _))
  obtain ⟨H,hl⟩ := all (hle.trans (min_le_right _ _)) W'
  exact ⟨W',H,hl,H.equilibria,fun _ => H.constant hu,H.tracking R hu W'.built.graph⟩

end SmallRegime

open SmallRegime

/-- Remark 2.8. All constants are chosen at a reference temperature.
The same cStar works for Proposition 2.7, both wave-number thresholds
and both conserved regimes. The graph witnesses retain Theorem 2.1. -/
theorem remark_2_8 (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (centered n) c)
    (riesz : RieszTheorem) (kato : Branches.Kato) (brouwer : BrouwerFixedPoint) :
    ∃ (H : LocalSpectrum n) (cStar cIn cOut α ρ₁ u a b : ℝ),
    0 < cStar ∧ 0 < cIn ∧ 0 < cOut ∧ 0 < α ∧ 0 < ρ₁ ∧ 0 < u ∧ 0 < a ∧ 0 < b ∧
    ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
    ∀ m : Maxwell, m.temperature = n.temperature → m.mass = ρ →
    (∃ T, Spectrum.linearFlow m T) ∧
    ∀ T, Spectrum.linearFlow m T → RateBounds m T u a b ∧
    ∀ {q : ℝ} {M : Gas} (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M),
      Manifold.FiniteUnique q → MatchedMaxwell.Proposition14 q M →
    ∀ γ, Spectrum.cut T (ceilingRate g) γ → γ ≤ cStar * ρ →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E),
      Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧
      Family R hm T γ D U ∧ Centered.Recovery q K D.i ∧
      (∀ u, totals q (D.i (D.data u)) = totals q u) ∧
      (∀ k, (∃ x, Fluid.active q (D.i x) k) ↔
        ∃ z, HasMode m (frequencyVector k) z ∧ -z.re < γ) ∧
      WaveBounds q γ ρ cIn cOut D.i ∧
      (∀ k : Wave, k ≠ 0 → ∀ z, HasMode m (frequencyVector k) z → -z.re < γ →
        Spectrum.eigen T z ∧ ‖frequencyVector k‖ / ρ < H.δ ∧
        ∃ j, z / ρ + offset m (frequencyVector k) = H.branch j (‖frequencyVector k‖ / ρ)) ∧
      ((γ*ρ ≤ α ∨ ρ ≤ ρ₁) → Conserved R hm T γ D U K) := by
  obtain ⟨H,d,cIn,cOut,u,a,b,hd,hi,ho,hu',ha,hb,hspec⟩ :=
    spectral_range n hA hB hg rows hc gap riesz kato
  obtain ⟨s,α,ρ₁,hs,hα,hρ₁,hsmall⟩ := small_cut H
  obtain ⟨e,he,hrec⟩ := slow_space_recovery n hA hB hg rows hc gap riesz
  refine ⟨H,min d (min s e),cIn,cOut,α,ρ₁,u,a,b,
    lt_min hd (lt_min hs he),hi,ho,hα,hρ₁,hu',ha,hb,?_⟩
  intro ρ hρ
  obtain ⟨K,hK⟩ := hrec ρ hρ
  refine ⟨K,?_⟩
  intro m ht hmρ
  refine ⟨SpectralExistence.exists_of_gradFormula hA hB (hg m),?_⟩
  intro T hT
  obtain ⟨hrates,hwave⟩ := hspec m ht T hT
  refine ⟨hrates,?_⟩
  intro q M R g hm hu hn γ hcut hγ
  subst ρ
  have hd' := hγ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m.mass_pos.le)
  have hse := hγ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m.mass_pos.le)
  have hs' := hse.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m.mass_pos.le)
  have he' := hse.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m.mass_pos.le)
  obtain ⟨_,G⟩ := rows m
  obtain ⟨E,_,_,_,F,D,U,hr,hp,hbuild⟩ := manifold_at R g hm hu hn (hg m) G riesz brouwer hT hcut
  have hq := R.exponent
  have hbar := ceiling_lt g
  have recov := hK m ht rfl T hT q _ _ hq hbar hcut he' D.i
    (Function.LeftInverse.injective D.data_i) hr (StarChart.Scattering.invariants hq)
    (companion_bound R)
  have projected := projected_totals hT hA hB (hg m) G riesz hbar hcut hp hq
  obtain ⟨supp,bounds,hbranch⟩ := hwave (q:=q) (by linarith) hbar hcut hd' hr
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,hr,hp,hbuild,recov,
    projected,supp,bounds,hbranch,?_⟩
  intro hregime
  have hz := hsmall m ht γ hcut.1 hs' hregime
  have hinj := ModeEnergy.totals_injective hT hA hB (hg m) G riesz hq hbar hcut hr recov hz
  apply conserved_of_injective hu hbuild recov projected hinj
  intro k hk x hx
  obtain ⟨z,hz',hfast⟩ := (supp k).mp ⟨x,hx⟩
  exact (hz k hk z hz').not_gt hfast

end ExactFluid
end

