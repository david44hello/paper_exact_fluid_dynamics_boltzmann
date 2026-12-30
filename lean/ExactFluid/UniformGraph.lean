-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ForcedSystem
public import ExactFluid.GraphChart
public import ExactFluid.ProjectionShift

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open ExactFluid.Manifold ExactFluid.Graph SplitProjection SplitBridge MemoryPDE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q γ a C η : ℝ} {m : Maxwell} {M : Gas} {F : Flow E}

/-- The witnesses of the manifold construction, retained for the
nonlinear orbit of Proposition 2.9. All projections, source terms and
growth rates refer to one graph system. -/
structure Built (R : R1 q) (hm : equilibrium q m M)
    (D : Split q m F) (U : Box → E →ₗᵢ[ℝ] E) (γ η δ : ℝ) where
  r : Rates
  d : Damping (E:=E) (transition.scaled (r.γ+2) r.δ) r.δ (r.γ+2) r.K
  equations : Equations R hm D.data_i D.src F.A U r (transition.scaled (r.γ+2) r.δ) d
  radius : r.δ = δ
  rate : r.ν = γ
  eps : 0 < r.ε
  small : r.Small
  slope : (r.factor : ℝ) ≤ η
  g : Disk E r → Fast D.data
  properties : equations.L.Properties g
  graph : FluidGraph q M D.i D.data δ γ U (extend g)
  lip : LipschitzWith r.factor (extend g)

variable {D : Split q m F} {U : Box → E →ₗᵢ[ℝ] E} {R : R1 q} {hm : equilibrium q m M} {δ : ℝ}

def Built.chart (W : Built R hm D U γ η δ) : SlowGas.Chart E :=
  W.equations.chart W.small W.properties

theorem Built.covers (W : Built R hm D U γ η δ) : W.chart.Covers M := by
  apply W.equations.covers W.small W.properties
  rw [W.radius,W.rate]
  exact W.graph

theorem commutes_generator (F : Flow E) (T : E →ₗᵢ[ℝ] E)
    (h : ∀ t x, F.R t (T x) = T (F.R t x)) (x : E) :
    F.A (T x) = T (F.A x) := by
  have hh (z : E) : HasDerivAt (fun t => F.R t z) (F.A z) 0 := by
    simpa only [F.zero,ContinuousLinearMap.id_apply] using F.deriv_right z 0
  have he : (fun t => F.R t (T x)) = T.toContinuousLinearMap ∘ (fun t => F.R t x) :=
    funext (fun t => h t x)
  have h₁ := hh (T x)
  rw [he] at h₁
  exact h₁.unique (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hh x))

/-- The nonlinear construction from the linear split and the projected
equations. In particular no bound on the proposed graph, prescribed
source equation or positive evolution remains to be verified. -/
theorem uniform_graph_at [FiniteDimensional ℝ E] [CompleteSpace E]
    (R : R1 q) (G : GainLarge q m) (hm : equilibrium q m M)
    (uniq : FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (brouwer : Positive.Brouwer E 1)
    (hslow : SlowBound q m D.i) (ha : 0 < a) {μ : ℝ} (h₁ : a < μ) (h₂ : μ < γ)
    (had : ∀ x, -a * ‖x‖^2 ≤ inner ℝ (F.A x) x)
    (hC : 0 ≤ C) (hp : PhysicalPropagation D γ C)
    (meas : ∀ {s : Rates} (A : PositiveFlow.Model q m M D.i D.data s), A.Projectable D.src)
    (lift : LiftCurves (M:=M) R D) (U : Box → E →ₗᵢ[ℝ] E)
    (hi : ∀ c x, shift c (D.i x) = D.i (U c x))
    (hdata : ∀ c f, D.data (shift c f) = U c (D.data f))
    (hsrc : ∀ c f, D.src (shift c f) = U c (D.src f))
    (hcomm : ∀ c t x, F.R t (U c x) = U c (F.R t x))
    {C₀ τ₀ : ℝ} (hC₀ : 0 < C₀) (hτ₀ : 0 < τ₀)
    (linear : ∀ f, solution q f → dist (f 0) M < τ₀ →
      Tracking.boundedResponse m q γ D.i D.data f TrackingSpace.State TrackingSpace.Path C₀
        (dist (f 0) M))
    (hη : 0 < η) :
    ∃ K > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ W : Built R hm D U γ η δ,
      W.r.γ = a ∧ W.r.μ = μ ∧ W.r.C = K := by
  let K := max 1 (max ‖D.src‖ (C * FastSolver.factor D))
  let l : Linear := ⟨K,a,μ,γ,one_pos.trans_le (le_max_left _ _),ha.le,h₁,h₂⟩
  have he := forced_system R G hm l had (le_max_of_le_right (le_max_left _ _)) hC
    (le_max_of_le_right (le_max_right _ _)) hp meas lift U hi hdata hsrc
    (fun c => commutes_generator F (U c) (hcomm c))
  obtain ⟨δ₀,h₀,h⟩ := kinetic_graph R G hm D.data_i uniq near brouwer hslow D.src F.A U
    l he hC₀ hτ₀ linear hη
  refine ⟨K,l.Cpos,δ₀,h₀,?_⟩
  intro δ hδ hd
  obtain ⟨r,θ,d,Z,f,hr,hg,ha',hm',hk',hε,rfl,hs,hf,hgraph,hl,g,hp',rfl⟩ := h δ hδ hd
  exact ⟨⟨r,d,Z,hr,hg,hε,hs,hf,g,hp',hgraph,hl⟩,ha',hm',hk'⟩

theorem uniform_graph [FiniteDimensional ℝ E] [CompleteSpace E]
    (R : R1 q) (G : GainLarge q m) (hm : equilibrium q m M)
    (uniq : FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (brouwer : Positive.Brouwer E 1)
    (hslow : SlowBound q m D.i) (ha : 0 < a) (hag : a < γ)
    (had : ∀ x, -a * ‖x‖^2 ≤ inner ℝ (F.A x) x)
    (hC : 0 ≤ C) (hp : PhysicalPropagation D γ C)
    (meas : ∀ {s : Rates} (A : PositiveFlow.Model q m M D.i D.data s), A.Projectable D.src)
    (lift : LiftCurves (M:=M) R D) (U : Box → E →ₗᵢ[ℝ] E)
    (hi : ∀ c x, shift c (D.i x) = D.i (U c x))
    (hdata : ∀ c f, D.data (shift c f) = U c (D.data f))
    (hsrc : ∀ c f, D.src (shift c f) = U c (D.src f))
    (hcomm : ∀ c t x, F.R t (U c x) = U c (F.R t x))
    {C₀ τ₀ : ℝ} (hC₀ : 0 < C₀) (hτ₀ : 0 < τ₀)
    (linear : ∀ f, solution q f → dist (f 0) M < τ₀ →
      Tracking.boundedResponse m q γ D.i D.data f TrackingSpace.State TrackingSpace.Path C₀
        (dist (f 0) M))
    (hη : 0 < η) :
    ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → Nonempty (Built R hm D U γ η δ) := by
  obtain ⟨μ,h₁,h₂⟩ := exists_between hag
  obtain ⟨_,_,δ₀,h₀,h⟩ := uniform_graph_at R G hm uniq near brouwer hslow ha h₁ h₂
    had hC hp meas lift U hi hdata hsrc hcomm hC₀ hτ₀ linear hη
  exact ⟨δ₀,h₀,fun δ hd hδ => ⟨(h δ hd hδ).choose⟩⟩

end OuterCutoff

end ExactFluid
end
