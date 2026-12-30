-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverEstimate

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver

open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph ExactFluid.Manifold SplitProjection
open PositiveFlow.Model (reverse)
open Real (exp)
open scoped RealInnerProductSpace NNReal

variable {q T U R t : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : SplitProjection.Flow E} {D : SplitProjection.Split q m F} {r : Rates}
variable {A : Model q m M D.i D.data r}
variable {a a' k : ℝ → ℝ} {n n' : ℝ → Gas} {z w : ℝ → Fast D.data}

open LinearSource (Equation Setup)
open scoped Topology
variable {C V η : ℝ} {x : Gas} {N g : ℝ → Gas}

/-- The Y variation-of-constants identity is needed only for solutions
with bounded velocity support of both the datum and the source. -/
structure Agreement (q : ℝ) (m : Maxwell) (F : SplitProjection.Flow E) : Prop where
  cutoff : ∀ {T k x} {N g : ℝ → Gas} (j : ℕ), 0 ≤ T →
    Equation q m univ T k (cut x j) (fun s => cut (N s) j) g →
    ∃ (a : Y) (p y : ℝ → Y), stateInY q m (cut x j) a ∧
      (∀ s ∈ Icc 0 T, sourceInY q m (cut (N s) j) (p s)) ∧
      (∀ t ∈ Icc 0 T, stateInY q m (g t) (y t)) ∧ F.MildY k T a p y

theorem cut_rep {p : LinearSource.Rep} {B : ℝ} (h : LinearSource.Source q m T N p B)
    (j : ℕ) :
    ∃ f, LinearSource.Source q m T (fun s => cut (N s) j) f B := by
  refine ⟨(Prod.snd ⁻¹' patch j).indicator p,
    h.meas.indicator (measurable_snd (patch_meas _)), h.nn,
    fun t ht => (cut_le _ _).trans (h.bd t ht),fun t ht => ?_⟩
  filter_upwards [cut_eq (N t) j,h.rep t ht] with z hz hw
  by_cases ha : z ∈ patch j <;> simp [ha,density,hz,hw]

/-- Solve the truncated equations and apply convergence of the actual
solutions. Even after passage to an arbitrary cofinal sequence, the whole
sequence converges boundedly on each slice. -/
theorem Agreement.cutoffs (YF : Agreement q m F) (H : Setup q m V η)
    (ht : 0 ≤ T) (e : Equation q m univ T k x N g) :
    Nonempty (Cutoffs q m F k T x N g) := by
  obtain ⟨p,_,B,_,hp,_⟩ := e.2
  choose f hf using cut_rep hp
  have ex (j : ℕ) : ∃ u, Equation q m univ T k (cut x j) (fun s => cut (N s) j) u := by
    obtain ⟨u,hu,_⟩ := H.transport ht e.1 (cut x j) (hf j)
    exact ⟨u,hu⟩
  choose u hu using ex
  have hx : ∀ᵐ z, Tendsto (fun j => density q (cut x j) z) atTop (𝓝 (density q x z)) := by
    filter_upwards [(cut_limit x).ae] with z hz
    exact hz.div_const _
  obtain ⟨⟨L,hL⟩,hl⟩ := H.bounded_convergence (X := cut x)
    (P := fun j s => cut (N s) j) e hu (cut_le x) hf hx (fun s _ => (cut_limit (N s)).ae)
  refine ⟨⟨u,fun j => YF.cutoff j ht (hu j),fun t htm l hcof =>
    ⟨id,⟨L,fun j => hL _ _ htm⟩,?_⟩⟩⟩
  filter_upwards [hl t htm] with z hz
  have hz' : Tendsto (fun j => u j t z) atTop (𝓝 (g t z)) := by
    have hpos := Real.rpow_pos_of_pos (bracket_pos z.2) q
    simpa only [density,div_mul_cancel₀ _ hpos.ne'] using hz.mul_const (bracket z.2 ^ q)
  exact hz'.comp hcof

end ExactFluid.FastSolver
end
