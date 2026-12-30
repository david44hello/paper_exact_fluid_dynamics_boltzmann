-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.AnnulusPhysical
public import ExactFluid.UniformGraph

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff

open MeasureTheory Set ExactFluid.Graph ExactFluid.Manifold PositiveFlow
open scoped NNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas} {P π : Gas →L[ℝ] E}
  {U : Box → E →ₗᵢ[ℝ] E} {B : E →L[ℝ] E}
  {R : MemoryPDE.R1 q} {hm : equilibrium q m M} {hi : ∀ x, P (i x) = x}
  {r : Rates} {θ : E → ℝ} {d : Damping θ r.δ (r.γ+2) r.K}

/-- The physical model whose spectral projection is stored in the equations. -/
abbrev Equations.model (_D : Equations R hm hi π B U r θ d) :=
  Model.gas (r := r) R hm hi θ (r.γ+2) d.range d.off d.on d.lip

/-- Use the graph's actual starred source budget, including the factor δ. -/
def SizeBounds.toSizes {A : Model q m M i P r} {b z t : ℝ}
    (h : SizeBounds r M i P A.Q A.J π A.κ b z t) : A.Sizes π b z where
  tail := t
  tail_nn := h.tail_nn
  budget := r.ε * r.δ
  budget_nn := mul_nonneg r.εnn r.δpos.le
  rho_le := h.rho_le
  source_le := h.source_le
  small := h.small
  fast_le := h.fast_le
  start_le := h.start_le
  box := h.box

/-- Apply immediately after choosing the finite equations in kinetic_graph.
The existing outer radius is 6 (‖i‖ + 1) δ. No further shrinkage is needed. -/
theorem Equations.annular_growth [CompleteSpace E] (D : Equations R hm hi π B U r θ d)
    {c : ℝ} (h : Prepared r M i P ((Model.quadratic R).lift m) (Model.inclusion m) π θ c) :
    ∃ s : D.model.Sizes D.spectral.πs (outerRadius i r.δ) (c*r.δ),
      s.budget = r.ε * r.δ ∧ D.model.AnnularGrowth := by
  obtain ⟨t,ht⟩ := h.outer
  rw [← D.projection] at ht
  let s := SizeBounds.toSizes (A := D.model) ht
  exact ⟨s,rfl,D.spectral.annular_growth s⟩

/-- Uniform Lemma 2.4(ii) using precisely the preparation and finite equations
of kinetic_graph. Choose the cutoff Lipschitz constant and c first, then ε,
then any sufficiently small δ. No trajectory enters these choices. -/
theorem FiniteEquations.annular_growth [CompleteSpace E] {a : Linear}
    (eqs : FiniteEquations R hm hi π B U a) (dec : SlowBound q m i) :
    ∃ l : ℝ≥0, LipschitzWith l transition.value ∧ ∃ c > (0:ℝ), ∃ e > (0:ℝ),
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ e → ∃ δ₀ > (0:ℝ),
        ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ₀ →
          let r := a.rates l hε hδ
          let θ : E → ℝ := transition.scaled (r.γ+2) r.δ
          ∃ (d : Damping θ r.δ (r.γ+2) r.K) (D : Equations R hm hi π B U r θ d)
            (s : D.model.Sizes D.spectral.πs (outerRadius i r.δ) (c*r.δ)),
            s.budget = r.ε * r.δ ∧ D.model.AnnularGrowth := by
  have hv := dec.velocityDecay (by linarith [R.exponent])
  obtain ⟨l,hl,c,hc,e,he,hprep⟩ := prepare a transition hm hv P
    ((Model.quadratic R).lift m) (Model.inclusion m) π
  refine ⟨l,hl,c,hc,e,he,?_⟩
  intro ε hε hεe
  obtain ⟨δ₀,h₀,hp⟩ := hprep ε hε hεe
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ hd
  let r := a.rates l hε hδ
  have h := hp δ hδ hd
  obtain ⟨D⟩ := eqs r rfl rfl rfl rfl h.damping h.graph h.small h.outer.choose_spec.small
  exact ⟨h.damping,D,D.annular_growth h⟩

/-- The final graph record need not retain the intermediate size witnesses.
For a fixed split and fast rate a common threshold works for every such
record. Here the scalar source tolerance is chosen from the projection
norm alone, independently of the graph's contraction parameter. -/
theorem Built.annular_growth [CompleteSpace E] {F : SplitProjection.Flow E}
    {S : SplitProjection.Split q m F} (R : MemoryPDE.R1 q) (hm : equilibrium q m M)
    (dec : SlowBound q m S.i) (γ : ℝ) :
    ∃ δ₀ > (0:ℝ), ∀ {U : Box → E →ₗᵢ[ℝ] E} {η δ : ℝ}
      (W : Built R hm S U γ η δ), δ ≤ δ₀ → W.equations.model.AnnularGrowth := by
  let Q := (Model.quadratic R).lift m
  let J := Model.inclusion m
  let H := 4 * (‖S.i‖ + 1)
  have hv := dec.velocityDecay (by linarith [R.exponent])
  obtain ⟨b,hb,hπ⟩ := Model.scale_small ‖S.src‖ (by norm_num : (0:ℝ) < 2)
  obtain ⟨δ₀,h₀,hsmall⟩ := bounds_small hm hv Q J (γ+2) 0
    (show 0 ≤ H by unfold H; positivity) hb
  refine ⟨δ₀,h₀,?_⟩
  intro U η δ W hd
  have hδ := W.r.δpos
  obtain ⟨k,hk,ht,hs,_⟩ := (hsmall W.r.δ hδ (W.radius.le.trans hd)).data
  apply W.equations.spectral.annular_growth_of_source
  intro g hx hz
  have hf : ‖g-M‖ ≤ H * W.r.δ := (Model.annulus_bound hx hz).trans (by
    unfold H
    linarith only [hδ])
  have hx' : ‖S.data (g-M)‖ ≤ H * W.r.δ := hx.trans
    (mul_le_mul_of_nonneg_right (by unfold H; linarith [norm_nonneg S.i]) hδ.le)
  have hρ := (ht.size _ hx').trans (mul_le_mul_of_nonneg_left hx' hk.le)
  have ha := W.d.range (S.data (g-M))
  have hκ : W.r.γ + 2 ≤ γ + 2 :=
    add_le_add_left (W.r.gap.le.trans (W.r.fast.trans W.rate.le)) _
  have hn : ‖W.equations.model.source (g-M)‖ ≤ b * W.r.δ :=
    (source_norm Q J ⟨ha.1,ha.2.trans hκ⟩ hf hρ).trans hs
  rw [W.equations.projection]
  refine (S.src.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hπ b hb.le le_rfl) hδ.le

end ExactFluid.OuterCutoff
end

