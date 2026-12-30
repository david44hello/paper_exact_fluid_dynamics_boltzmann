-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PlanarLawCut
public import ExactFluid.PlanarData

@[expose] public section

/-!
# Corollary 2.10

Planar tracking and exact fluid
coordinates on the same manifold for a prescribed large solution.
-/

noncomputable section
namespace ExactFluid
open MeasureTheory Set
open scoped NNReal
open SpectralSplit MemoryPDE SplitProjection SplitBridge PlanarData

namespace PlanarLaw

variable {q γ : ℝ} {M : Gas} {f : Orbit}

/-- The time is measured from entry. Uniqueness ranges over all solutions
on the graph satisfying the tracking bound, including nonplanar candidates. -/
def Partner (q γ : ℝ) (S : Set Gas) (f : Orbit) (s : ℝ≥0) (G : Orbit) : Prop :=
  partner q γ S (tailOrbit f s) G ∧
  (∀ H, partner q γ S (tailOrbit f s) H → H = G) ∧ planar G

/-- The tracking conclusion for any manifold of Theorem 2.1. Here the
tracking rate need not coincide with the spectral cutoff. -/
def TracksOnAll (q : ℝ) (M : Gas) (f : Orbit) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (δ rate : ℝ) (U : Box → E →ₗᵢ[ℝ] E)
    (h : E → Gas), FluidGraph q M i P δ rate U h →
    ∃ s G, Partner q rate (graphSet M i h δ) f s G

theorem tracksOnAll (hf : solution q f) (hp : planar f) (hr : relaxes f M) :
    TracksOnAll q M f := by
  intro E _ _ i P δ rate U h H
  exact H.planar_partner hf hp hr

variable {m n : Maxwell} {N : Gas}

/-- Equality of the five initial totals pins down the Maxwellian completely. -/
theorem match_unique {u : Gas} (hm : sameMoments q u m) (he : equilibrium q m M)
    (hn : sameMoments q u n) (hf : equilibrium q n N) : m = n ∧ M = N := by
  have hmass := hm.1.symm.trans hn.1
  have hmean := (MatchedMaxwell.mean_eq hm).symm.trans (MatchedMaxwell.mean_eq hn)
  have htemp := (MatchedMaxwell.temp_eq hm).symm.trans (MatchedMaxwell.temp_eq hn)
  have hmn : m = n := by
    cases m
    cases n
    simp only at hmass hmean htemp
    subst_vars
    rfl
  subst n
  exact ⟨rfl,(SlowGas.exists_unique_equilibrium q m).unique he hf⟩

/-- All claims refer to the orbit supplied by the caller. -/
structure Matched (q : ℝ) (f : Orbit) (m : Maxwell) (M : Gas) : Prop where
  moments : sameMoments q (f 0) m
  eq : equilibrium q m M
  unique : ∀ H, solution q H → H 0 = f 0 → H = f
  plane : planar f
  decay : relaxes f M
  track : TracksOnAll q M f

/-- Theorem 1.5 at just the prescribed weight suffices. This is the
fixed-exponent argument of `PlanarData.corollary` with its orbit identified
by uniqueness. Neither a small datum nor a cut is needed. -/
theorem prescribed (hcomp : companion q) (hf : solution q f) (hp : planarDatum (f 0))
    (hm : 0 < totalMass q (f 0)) : ∃ m M, Matched q f m M := by
  obtain ⟨F,m,M,hF,h0,hmatch,heq,hr,hu⟩ := hcomp (f 0) (hf.1 0) hp hm
  have he := hu f hf rfl
  subst F
  have hplan := all_times hp hf rfl hu
  exact ⟨m,M,hmatch,heq,hu,hplan,hr,tracksOnAll hf hplan hr⟩

/-- Direct interface to the existing all-exponent statement. Its partner
on every graph is retained. The decay estimate, elided in that statement,
is transported using uniqueness of both the orbit and its matching gas. -/
theorem prescribed_of_corollary (hq : 6 < q) (all : ∀ p > (6:ℝ), companion p)
    (hf : solution q f) (hp : planarDatum (f 0)) (hm : 0 < totalMass q (f 0)) :
    ∃ m M, Matched q f m M := by
  obtain ⟨F,m,M,_,_,hmom,heq,hplan,hu,ht⟩ :=
    PlanarData.corollary hq all (f 0) (hf.1 0) hp hm
  have he := hu f hf rfl
  subst F
  obtain ⟨H,n,N,hH,h0,hn,hN,hr,_⟩ := all q hq (f 0) (hf.1 0) hp hm
  have hHf := hu H hH h0
  have hMN := (match_unique hmom heq hn hN).2
  subst H N
  refine ⟨m,M,hmom,heq,hu,hplan,hr,?_⟩
  intro E _ _ i P δ rate U h H
  obtain ⟨s,G,hG,hunique,hpl,_⟩ := ht i P δ rate U h H
  exact ⟨s,G,hG,hunique,hpl⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set Gas} {K : Finset Wave} {J : Fields K →L[ℝ] E}

/-- Finite support and the chosen real linear combinations of the five
moments. The left inverse acts on the actual slow inclusion. -/
def Coordinates (q : ℝ) (K : Finset Wave) (i : E →L[ℝ] Gas) (J : Fields K →L[ℝ] E) : Prop :=
  (∀ x k, Fluid.active q (i x) k → k ∈ K) ∧
  Function.Injective (fun x => moments q K (i x)) ∧
  ∀ x, J (moments q K (i x)) = x

/-- The exact autonomous field is single-valued on the entire coordinate
image. The same field drives the selected partner and every solution in S.
Values off this image need not be unique. -/
def Law (q : ℝ) (S : Set Gas) (K : Finset Wave) (J : Fields K →L[ℝ] E) (G : Orbit) : Prop :=
  closedLaw q S K J ∧
  Set.InjOn (fun g => J (moments q K g)) S ∧
  ∃ (V : E → E) (C : ℝ), 0 ≤ C ∧
    fluidODE q K J V G ∧
    (∀ t, V (J (moments q K (G t))) = J (flux q K (G t))) ∧
    (∀ g ∈ S, V (J (moments q K g)) = J (flux q K g)) ∧
    (∀ x ∈ (fun g => J (moments q K g)) '' S,
      ∀ y ∈ (fun g => J (moments q K g)) '' S, ‖V x - V y‖ ≤ C * ‖x-y‖) ∧
    (∀ H, solution q H → onGraph S H → fluidODE q K J V H) ∧
    ∀ W : E → E, (∀ g ∈ S, W (J (moments q K g)) = J (flux q K g)) →
      Set.EqOn W V ((fun g => J (moments q K g)) '' S)

theorem Partner.law {s : ℝ≥0} {G : Orbit} (h : Partner q γ S f s G)
    (hl : closedLaw q S K J) : Law q S K J G := by
  refine ⟨hl,?_⟩
  obtain ⟨R,V,C,hC,hR,_,hV,hL,hode⟩ := hl
  have hv (g : Gas) (hg : g ∈ S) : V (J (moments q K g)) = J (flux q K g) := by
    rw [hV,hR g hg]
  refine ⟨?_,V,C,hC,hode G h.1.1 h.1.2.1,fun t => hv _ (h.1.2.1 t),hv,hL,hode,?_⟩
  · intro g hg u hu he
    exact (hR g hg).symm.trans ((congrArg R he).trans (hR u hu))
  · rintro W hw _ ⟨g,hg,rfl⟩
    exact (hw g hg).trans (hv g hg).symm

variable {T : Spectrum.Flow} {R : R1 q} {hm : equilibrium q m M} {cap η δ₀ : ℝ}

/-- For a fixed cut the slow coordinates, embedding, projection, shifts
and slope are fixed before the radius. The graph W, entry time s and
partner G are chosen for every radius in (0,δ₀]. A single J then serves
all of them in the fluid range. -/
def Family (R : R1 q) (hm : equilibrium q m M) (T : Spectrum.Flow) (γ cap : ℝ)
    (K : Finset Wave) (f : Orbit) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E)
    (η δ₀ : ℝ) (W : ∀ δ : Ioc (0:ℝ) δ₀, GraphData R hm T γ η δ.val F D U)
    (s : Ioc (0:ℝ) δ₀ → ℝ≥0) (G : Ioc (0:ℝ) δ₀ → Orbit),
    0 < η ∧ 0 < δ₀ ∧ Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧
    (∀ δ, Partner q γ (graphSet M D.i (Manifold.extend (W δ).built.g) δ.val) f (s δ) (G δ)) ∧
    (γ ≤ cap → ∃ J : Fields K →L[ℝ] E, Coordinates q K D.i J ∧
      ∀ δ, Law q (graphSet M D.i (Manifold.extend (W δ).built.g) δ.val) K J (G δ))

/-- A single selected graph, entry time and orbit. The optional implication
can choose coordinates but cannot replace any of those three witnesses. -/
def Single (R : R1 q) (hm : equilibrium q m M) (T : Spectrum.Flow) (γ cap : ℝ)
    (K : Finset Wave) (f : Orbit) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E)
    (η δ : ℝ) (W : GraphData R hm T γ η δ F D U) (s : ℝ≥0) (G : Orbit),
    0 < η ∧ 0 < δ ∧ Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧
    FluidGraph q M D.i D.data δ γ U (Manifold.extend W.built.g) ∧
    Partner q γ (graphSet M D.i (Manifold.extend W.built.g) δ) f s G ∧
    (γ ≤ cap → ∃ J : Fields K →L[ℝ] E, Coordinates q K D.i J ∧
      Law q (graphSet M D.i (Manifold.extend W.built.g) δ) K J G)

theorem Family.single (h : Family R hm T γ cap K f) : Single R hm T γ cap K f := by
  obtain ⟨E,_,_,_,F,D,U,η,δ₀,W,s,G,hη,h₀,hr,hp,ht,hl⟩ := h
  let d : Ioc (0:ℝ) δ₀ := ⟨δ₀,h₀,le_rfl⟩
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,η,δ₀,W d,s d,G d,
    hη,h₀,hr,hp,(W d).built.graph,ht d,?_⟩
  intro hγ
  obtain ⟨J,hJ,hLaw⟩ := hl hγ
  exact ⟨J,hJ,hLaw d⟩

/-- Choose the partners before using the optional fluid conclusion. -/
theorem family_of_graphs [FiniteDimensional ℝ E] {F : Flow E} {D : Split q m F}
    {U : Box → E →ₗᵢ[ℝ] E} (hη : 0 < η) (h₀ : 0 < δ₀)
    (W : ∀ δ : Ioc (0:ℝ) δ₀, GraphData R hm T γ η δ.val F D U)
    (ht : TracksOnAll q M f)
    (hl : γ ≤ cap → ∃ J : Fields K →L[ℝ] E, Coordinates q K D.i J ∧
      ∀ δ, closedLaw q (graphSet M D.i (Manifold.extend (W δ).built.g) δ.val) K J) :
    Family R hm T γ cap K f := by
  let d : Ioc (0:ℝ) δ₀ := ⟨δ₀,h₀,le_rfl⟩
  choose s G hG using fun δ : Ioc (0:ℝ) δ₀ => ht D.i D.data δ.val γ U _ (W δ).built.graph
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,η,δ₀,W,s,G,
    hη,h₀,(W d).represents,(W d).projection,hG,?_⟩
  intro hγ
  obtain ⟨J,hJ,hLaw⟩ := hl hγ
  exact ⟨J,hJ,fun δ => (hG δ).law (hLaw δ)⟩

/-- Above the fluid threshold Theorem 2.1 alone supplies the family. -/
private theorem above_cap (ha : ManifoldAt R hm T γ) (ht : TracksOnAll q M f) (h : ¬ γ ≤ cap) :
    Family R hm T γ cap K f := by
  obtain ⟨E,_,_,_,F,D,U,_,_,hgraph⟩ := ha
  obtain ⟨δ₀,h₀,hδ⟩ := hgraph 1 one_pos
  let W := fun δ : Ioc (0:ℝ) δ₀ => Classical.choice (hδ δ.val δ.property.1 δ.property.2)
  exact family_of_graphs one_pos h₀ W ht (fun hs => (h hs).elim)

/-- The full cutoff range, plus explicit nonemptiness of the part where
the conservation law applies. The tracking rate in these families is γ. -/
structure Integrated (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M)
    (cap : ℝ) (K : Finset Wave) (f : Orbit) : Prop where
  track : TracksOnAll q M f
  ceiling : 0 < ceilingRate g
  flow : ∃ T, Spectrum.linearFlow m T
  interval : ∃ ε > (0:ℝ), ∀ T, Spectrum.linearFlow m T → ∀ γ > (0:ℝ), γ < ε →
    Spectrum.cut T (ceilingRate g) γ ∧ γ ≤ cap
  at_cut : ∀ T, Spectrum.linearFlow m T → ∀ γ, Spectrum.cut T (ceilingRate g) γ →
    (∀ z, Spectrum.eigen T z → -γ < z.re → -z.re < γ) ∧
    ManifoldAt R hm T γ ∧ Family R hm T γ cap K f ∧ Single R hm T γ cap K f

/-- A uniform construction at a given temperature and mass. The step
supplying tracking for the prescribed solution is separate so it can
also use the all-exponent interface to Theorem 1.5. -/
private def Construction (n : Maxwell) (ρ cap : ℝ) (K : Finset Wave) : Prop :=
  ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
  ∀ {q : ℝ} {M : Gas} (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M),
    Manifold.FiniteUnique q → MatchedMaxwell.Proposition14 q M →
    ∀ f, TracksOnAll q M f → Integrated R g hm cap K f

private theorem construct (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      Construction n ρ (cStar * ρ) K := by
  obtain ⟨cStar,hs,hρK⟩ := proposition_2_7 n hA hB hg rows hc gap riesz brouwer
  refine ⟨cStar,hs,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := hρK ρ hρ
  refine ⟨K,?_⟩
  intro m ht hmass q M R g hm hu hn f htrack
  obtain ⟨C,G⟩ := rows m
  obtain ⟨hbar,hflow,hcut⟩ := theorem_2_1 R g hm hu hn hA hB (hg m) G riesz brouwer
  have hgap : ModeEnergy.Grad (Centered.unit m) c := by
    rw [Centered.unit_eq_of_temperature ht]
    exact gap
  refine ⟨htrack,hbar,hflow,small_cuts hA hB hg G hc hgap hbar (mul_pos hs hρ),?_⟩
  intro T hT γ hadm
  obtain ⟨hr,ha⟩ := hcut T hT γ hadm
  have family : Family R hm T γ (cStar * ρ) K f := by
    by_cases hγ : γ ≤ cStar * ρ
    · obtain ⟨E,_,_,_,F,D,U,J,_,hsupp,hinj,hleft,η,hη,δ₀,h₀,hδ⟩ :=
        hK m ht hmass T hT R g hm hu hn γ hadm hγ
      choose W hLaw using fun δ : Ioc (0:ℝ) δ₀ => hδ δ.val δ.property.1 δ.property.2
      exact family_of_graphs hη h₀ W htrack (fun _ => ⟨J,⟨hsupp,hinj,hleft⟩,hLaw⟩)
    · exact above_cap ha htrack hγ
  exact ⟨hr,ha,family,family.single⟩

/-- Supply the gain and stability inputs just for the matched Maxwellian.
The match and tracking on any supplied manifold are independent of
those inputs. -/
def Conclusion (R : R1 q) (f : Orbit) (cap : ℝ) (K : Finset Wave) : Prop :=
  (∃ m M, Matched q f m M) ∧
  ∀ {m : Maxwell} {M : Gas}, sameMoments q (f 0) m →
    ∀ (hm : equilibrium q m M) (g : GainLarge q m),
    MatchedMaxwell.Proposition14 q M → Integrated R g hm cap K f

private theorem finish {ρ : ℝ} (H : Construction n ρ cap K) (R : R1 q)
    (hu : Manifold.FiniteUnique q) (hρ : totalMass q (f 0) = ρ)
    (ht : MatchedMaxwell.temp (MatchedMaxwell.totals q (f 0)) = n.temperature)
    (h : ∃ m M, Matched q f m M) : Conclusion R f cap K := by
  refine ⟨h,?_⟩
  intro m M hmatch hm g hn
  obtain ⟨m',M',info⟩ := h
  obtain ⟨_,hgas⟩ := match_unique info.moments info.eq hmatch hm
  subst M'
  exact H m ((MatchedMaxwell.temp_eq hmatch).symm.trans ht) (hmatch.1.symm.trans hρ)
    R g hm hu hn f info.track

/-- Uniform Lipschitz recovery of the entire kinetic state from the
reduced coordinates, on the whole graph. -/
def Recovers (q : ℝ) (S : Set Gas) (K : Finset Wave) (J : Fields K →L[ℝ] E) (C : ℝ) : Prop :=
  ∀ g ∈ S, ∀ u ∈ S, ‖g-u‖ ≤ C * ‖J (moments q K g) - J (moments q K u)‖

def Slope (h : E → Gas) (δ η : ℝ) : Prop :=
  ∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ, ‖h x - h y‖ ≤ η * ‖x-y‖

/-- The finite wave set of Proposition 2.7 works for another choice of slow
coordinates as well, since both inclusions represent the same real span.
Choose a left inverse and a slope bound before seeing a section or radius. -/
theorem Family.recovery [FiniteDimensional ℝ E] (H : Family R hm T γ cap K f)
    (hγ : γ ≤ cap) (i : E →L[ℝ] Gas) (hi : Function.Injective i)
    (hr : Spectrum.representsSpace m T q γ i) :
    ∃ (J : Fields K →L[ℝ] E) (η C : ℝ), 0 < η ∧ 0 < C ∧ Coordinates q K i J ∧
      ∀ (N : Gas) (h : E → Gas) (δ : ℝ), Slope h δ η →
        closedLaw q (graphSet N i h δ) K J ∧ Recovers q (graphSet N i h δ) K J C := by
  obtain ⟨E₀,_,_,_,F,D,_,_,_,_,_,_,_,_,hr₀,_,_,hfluid⟩ := H
  obtain ⟨_,⟨hsupp,hinj,_⟩,_⟩ := hfluid hγ
  have lift (x : E) : ∃ y : E₀, i x = D.i y := by
    obtain ⟨u,hu,hx⟩ := hr.1 x
    obtain ⟨y,hy⟩ := hr₀.2 u hu
    exact ⟨y,Centered.density_ext q (hx.trans hy.symm)⟩
  have hK (x : E) (k : Wave) (hk : Fluid.active q (i x) k) : k ∈ K := by
    obtain ⟨y,hy⟩ := lift x
    exact hsupp y k (hy ▸ hk)
  have hmom : Function.Injective (fun x => moments q K (i x)) := by
    intro x y he
    obtain ⟨a,ha⟩ := lift x
    obtain ⟨b,hb⟩ := lift y
    change moments q K (i x) = moments q K (i y) at he
    rw [ha,hb] at he
    exact hi (ha.trans ((congrArg D.i (hinj he)).trans hb.symm))
  obtain ⟨⟨L,hL⟩,⟨Φ,hΦ⟩⟩ := Fluid.moment_maps q R.exponent K
  have hli : Function.Injective (L.comp i) := by
    intro x y hxy
    apply hmom
    simpa only [ContinuousLinearMap.comp_apply,hL] using hxy
  obtain ⟨J,hJ,hlaw⟩ := fluid_coordinates q K i L Φ hL hΦ hli
    (Conservation.solution_conserves R.exponent (StarChart.Scattering.invariants R.exponent)
      (companion_bound R) K)
  let η := 1 / (2 * (1 + ‖J‖ * ‖L‖))
  have hη : 0 < η := by unfold η; positivity
  have hb : ‖J‖ * ‖L‖ * η ≤ 1/2 := by
    unfold η
    field_simp
    linarith
  refine ⟨J,η,2*(‖i‖+η),hη,by positivity,⟨hK,hmom,?_⟩,?_⟩
  · intro x
    rw [← hL]
    exact hJ x
  · intro N h δ hh
    refine ⟨hlaw N h δ η hη.le hh hb,?_⟩
    intro g hg u hu
    simpa only [hL] using (inverse_graph N i h L J δ η hJ hη.le hh hb g hg u hu).1

variable {g : GainLarge q m}

/-- Caller-supplied manifold form of Corollary 2.10. Tracking uses the
given rate, which can differ from γ. For the fluid clause the only size
test is the slope on the disk, with a threshold fixed before the disk. -/
theorem Integrated.on_manifold [FiniteDimensional ℝ E] (H : Integrated R g hm cap K f)
    (hT : Spectrum.linearFlow m T) (hc : Spectrum.cut T (ceilingRate g) γ)
    (i : E →L[ℝ] Gas) (hi : Function.Injective i) (hr : Spectrum.representsSpace m T q γ i) :
    ∃ η > (0:ℝ), ∀ (P : Gas →L[ℝ] E) (δ rate : ℝ) (U : Box → E →ₗᵢ[ℝ] E) (h : E → Gas),
      FluidGraph q M i P δ rate U h →
      ∃ s G, Partner q rate (graphSet M i h δ) f s G ∧
        (γ ≤ cap → Slope h δ η → ∃ (J : Fields K →L[ℝ] E) (C : ℝ),
          0 < C ∧ Coordinates q K i J ∧ Recovers q (graphSet M i h δ) K J C ∧
          Law q (graphSet M i h δ) K J G) := by
  by_cases hγ : γ ≤ cap
  · obtain ⟨J,η,C,hη,hC,hJ,hh⟩ := (H.at_cut T hT γ hc).2.2.1.recovery hγ i hi hr
    refine ⟨η,hη,?_⟩
    intro P δ rate U h hg
    obtain ⟨s,G,hG⟩ := H.track i P δ rate U h hg
    refine ⟨s,G,hG,fun _ hs => ?_⟩
    obtain ⟨hl,hrec⟩ := hh M h δ hs
    exact ⟨J,C,hC,hJ,hrec,hG.law hl⟩
  · refine ⟨1,one_pos,?_⟩
    intro P δ rate U h hg
    obtain ⟨s,G,hG⟩ := H.track i P δ rate U h hg
    exact ⟨s,G,hG,fun hsmall => (hγ hsmall).elim⟩

/-- The actual construction discharges the slope test on every graph
built with a sufficiently small requested slope. One coordinate map and
one inverse bound work simultaneously for all these radii and sections. -/
theorem Integrated.on_split [FiniteDimensional ℝ E] (H : Integrated R g hm cap K f)
    (hT : Spectrum.linearFlow m T) (hc : Spectrum.cut T (ceilingRate g) γ)
    (hγ : γ ≤ cap) {F : Flow E} (D : Split q m F) (hr : Spectrum.representsSpace m T q γ D.i) :
    ∃ (J : Fields K →L[ℝ] E) (η C : ℝ), 0 < η ∧ 0 < C ∧ Coordinates q K D.i J ∧
      ∀ {U : Box → E →ₗᵢ[ℝ] E} {ε δ : ℝ}, ε ≤ η → ∀ W : GraphData R hm T γ ε δ F D U,
      ∃ s G, Partner q γ (graphSet M D.i (Manifold.extend W.built.g) δ) f s G ∧
        Recovers q (graphSet M D.i (Manifold.extend W.built.g) δ) K J C ∧
        Law q (graphSet M D.i (Manifold.extend W.built.g) δ) K J G := by
  obtain ⟨J,η,C,hη,hC,hJ,hh⟩ := (H.at_cut T hT γ hc).2.2.1.recovery hγ D.i
    (Function.LeftInverse.injective D.data_i) hr
  refine ⟨J,η,C,hη,hC,hJ,?_⟩
  intro U ε δ hε W
  obtain ⟨s,G,hG⟩ := H.track D.i D.data δ γ U _ W.built.graph
  obtain ⟨hl,hrec⟩ := hh M (Manifold.extend W.built.g) δ (by
    intro x _ y _
    simpa only [dist_eq_norm] using (W.built.lip.dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (W.built.slope.trans hε) dist_nonneg))
  exact ⟨s,G,hG,hrec,hG.law hl⟩

/-- In the fluid regime the split, left inverse, slope threshold and
recovery constant can all be fixed before requesting any smaller slope.
For each such request and every sufficiently small radius the graphs
exist, and the assertion holds for every output of the construction. -/
def FluidFamily (R : R1 q) (hm : equilibrium q m M) (T : Spectrum.Flow) (γ : ℝ)
    (K : Finset Wave) (f : Orbit) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (F : Flow E) (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E)
    (J : Fields K →L[ℝ] E) (η C : ℝ), 0 < η ∧ 0 < C ∧
    Spectrum.representsSpace m T q γ D.i ∧ IsProjection T γ D ∧ Coordinates q K D.i J ∧
    ∀ ε > (0:ℝ), ε ≤ η → ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
      Nonempty (GraphData R hm T γ ε δ F D U) ∧
      ∀ W : GraphData R hm T γ ε δ F D U, ∃ s G,
        Partner q γ (graphSet M D.i (Manifold.extend W.built.g) δ) f s G ∧
        Recovers q (graphSet M D.i (Manifold.extend W.built.g) δ) K J C ∧
        Law q (graphSet M D.i (Manifold.extend W.built.g) δ) K J G

theorem Integrated.fluid_family (H : Integrated R g hm cap K f)
    (hT : Spectrum.linearFlow m T) (hc : Spectrum.cut T (ceilingRate g) γ)
    (hγ : γ ≤ cap) : FluidFamily R hm T γ K f := by
  obtain ⟨E,_,_,_,F,D,U,hr,hp,hbuild⟩ := (H.at_cut T hT γ hc).2.1
  obtain ⟨J,η,C,hη,hC,hJ,hall⟩ := H.on_split hT hc hγ D hr
  refine ⟨E,inferInstance,inferInstance,inferInstance,F,D,U,J,η,C,hη,hC,hr,hp,hJ,?_⟩
  intro ε hε hle
  obtain ⟨δ₀,h₀,hδ⟩ := hbuild ε hε
  exact ⟨δ₀,h₀,fun δ hd hd' => ⟨hδ δ hd hd',hall hle⟩⟩

/-- Even without specifying a flow or a cutoff, there is a genuine
interval of fluid families for the prescribed solution. -/
theorem Integrated.exists_fluid (H : Integrated R g hm cap K f) :
    ∃ T, Spectrum.linearFlow m T ∧ ∃ b > (0:ℝ), ∀ γ > (0:ℝ), γ < b →
      Spectrum.cut T (ceilingRate g) γ ∧ γ ≤ cap ∧ FluidFamily R hm T γ K f := by
  obtain ⟨T,hT⟩ := H.flow
  obtain ⟨b,hb,h⟩ := H.interval
  refine ⟨T,hT,b,hb,?_⟩
  intro γ hγ hlt
  obtain ⟨hc,hs⟩ := h T hT γ hγ hlt
  exact ⟨hc,hs,H.fluid_family hT hc hs⟩

end PlanarLaw

open PlanarLaw

/-- Corollary 2.10, with the planar theorem assumed only at q. Fix the
temperature first, then the coefficient, then the mass and finite wave
set. Neither the mean velocity, the weight nor the initial size enters
the choice of K. The datum of the prescribed solution is f 0. -/
theorem corollary_2_10 (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {q : ℝ} (R : R1 q), companion q → Manifold.FiniteUnique q →
      ∀ f : Orbit, solution q f → planarDatum (f 0) → totalMass q (f 0) = ρ →
        MatchedMaxwell.temp (MatchedMaxwell.totals q (f 0)) = n.temperature →
        Conclusion R f (cStar * ρ) K := by
  obtain ⟨s,hs,h⟩ := PlanarLaw.construct n hA hB hg rows hc gap riesz brouwer
  refine ⟨s,hs,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro q R hcomp hu f hf hp hm ht
  exact PlanarLaw.finish hK R hu hm ht (prescribed hcomp hf hp (hρ.trans_eq hm.symm))

/-- Direct application of `PlanarData.corollary` when Theorem 1.5 is
available in its original all-exponent form. All kinetic estimates
for the manifold still concern just the requested q. -/
theorem corollary_2_10_of_all_exponents (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint)
    (all : ∀ p > (6:ℝ), companion p) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {q : ℝ} (R : R1 q), Manifold.FiniteUnique q →
      ∀ f : Orbit, solution q f → planarDatum (f 0) → totalMass q (f 0) = ρ →
        MatchedMaxwell.temp (MatchedMaxwell.totals q (f 0)) = n.temperature →
        Conclusion R f (cStar * ρ) K := by
  obtain ⟨s,hs,h⟩ := PlanarLaw.construct n hA hB hg rows hc gap riesz brouwer
  refine ⟨s,hs,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro q R hu f hf hp hm ht
  exact PlanarLaw.finish hK R hu hm ht
    (prescribed_of_corollary R.exponent all hf hp (hρ.trans_eq hm.symm))

/-- Single-graph formulation with the Maxwellian of the datum specified
as in the paper. All hypotheses precede the selected graph and partner. -/
theorem corollary_2_10_single (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszTheorem) (brouwer : BrouwerFixedPoint) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ m : Maxwell, m.temperature = n.temperature → m.mass = ρ →
      ∀ {q : ℝ} {M : Gas} (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M),
        companion q → Manifold.FiniteUnique q → MatchedMaxwell.Proposition14 q M →
      ∀ f : Orbit, solution q f → planarDatum (f 0) → sameMoments q (f 0) m →
      ∀ T, Spectrum.linearFlow m T → ∀ γ, Spectrum.cut T (ceilingRate g) γ →
        Single R hm T γ (cStar * ρ) K f := by
  obtain ⟨s,hs,h⟩ := corollary_2_10 n hA hB hg rows hc gap riesz brouwer
  refine ⟨s,hs,fun ρ hρ => ?_⟩
  obtain ⟨K,hK⟩ := h ρ hρ
  refine ⟨K,?_⟩
  intro m ht hmass q M R g hm hcomp hu hn f hf hp hmatch T hT γ hγ
  have hresult := hK R hcomp hu f hf hp (hmatch.1.trans hmass)
    ((MatchedMaxwell.temp_eq hmatch).trans ht)
  have full := hresult.2 hmatch hm g hn
  exact (full.at_cut T hT γ hγ).2.2.2


end ExactFluid
end
