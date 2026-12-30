-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.OuterCutoff
public import ExactFluid.StarChartConservation
public import ExactFluid.StarChartCommutes

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart
open MeasureTheory Set Filter Topology PositiveFlow PositiveFlow.Model
open SlowGas (shiftL Blocks)
open scoped NNReal RealInnerProductSpace

/-!
Use `gasInputs` for `PositiveFlow.Model.gas` with the scaled profile of
the outer-cutoff graph. For an arbitrary model use `inputs` or `atCutoff`
with `(A := A)` specifying the chart.
The group can be identified by its derivative at zero, or by
`group_generates` if it is given as `group H.B`. The only compatibility of
the block sum with the full starred projection is on the subspace of
sources whose five conserved moments vanish.
-/

variable {q : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : SlowGas.Chart E} {G : Model q m M A.i A.π A.r}
variable (H : Spectral G A.sys) (K : Blocks E) (U : Box → E →ₗᵢ[ℝ] E)
variable (hi : ∀ a x, shift a (A.i x) = A.i (U a x))
    (hp : ∀ a y, A.π (shift a y) = U a (A.π y))
    (gen : Generates (K.split 1 one_pos) H.B)
    (hc : ∀ a j y, K.project j (shiftL a y) = U a (K.project j y))

/-- The group commutation follows from lifting and projecting the
translated constant paths. The two block sums commute term by term. -/
def action : A.Action (K.split 1 one_pos) where
  U a := (U a).toContinuousLinearMap
  norm a := (U a).norm_map
  embed a x := (hi a x).symm
  proj := hp
  group := by
    intro a t x
    rw [gen.eq_group]
    exact group_commutes (generator_shift H (U := (U a).toContinuousLinearMap)
      (a := a) (fun y => (hi a y).symm)) t x
  all := by
    intro a y
    have add (v : Gas) : K.total v = ∑ j, K.project j v :=
      map_sum (ContinuousLinearMap.apply ℝ E v) K.project Finset.univ
    change K.total (shiftL a y) = U a (K.total y)
    rw [add,add,map_sum]
    exact Finset.sum_congr rfl fun j _ => hc a j y
  fast := K.fast_equivariant (fun a => (U a).toContinuousLinearMap) hc 1

variable (hq : 6 < q)
    (proj : Projects (K.split 1 one_pos) q m H.πs)
    (radial : ∀ x y, ‖x‖ ≤ ‖y‖ → G.θ x ≤ G.θ y)
    (fin : A.sys.ForcedFast) (covers : A.Covers M)

/-- All inputs at the reference split for `Blocks.inputs`. The Maxwellian,
physical state, slow coordinates and system are those of the same model. -/
def inputs : A.Inputs q m M G.Q (K.split 1 one_pos) where
  collision := G.collisionLaw
  inner := inner H
  linear := linear H hq gen proj
  action := action H K U hi hp gen hc
  commutes := commutes H (action H K U hi hp gen hc) radial fin
  covers := covers

/-- Select the first shell once and split the fixed blocks at each rate. -/
def atCutoff {γ : ℝ} (sel : SlowGas.Modes.Selects q m γ A.i K.S) :
    SlowGas.AtCutoff A q m M γ :=
  K.atCutoff A sel (inputs H K U hi hp gen hc hq proj radial fin covers) hc

/-- Specialization to the actual gas of the outer-cutoff graph. The
quadratic map in the result is exactly the operator of `GraphBounds`.
The scalar profile supplies radial monotonicity, including for
`OuterCutoff.transition`. No equation symmetry is required as input. -/
def gasInputs (A : SlowGas.Chart E) (R : MemoryPDE.R1 q) (hm : equilibrium q m M)
    (p : OuterCutoff.Profile)
    (d : OuterCutoff.Damping (E := E) (p.scaled (A.r.γ+2) A.r.δ) A.r.δ (A.r.γ+2) A.r.K)
    (H : Spectral (Model.gas R hm A.left (p.scaled (A.r.γ+2) A.r.δ) (A.r.γ+2)
      d.range d.off d.on d.lip) A.sys)
    (K : Blocks E) (U : Box → E →ₗᵢ[ℝ] E)
    (hi : ∀ a x, shift a (A.i x) = A.i (U a x))
    (hp : ∀ a y, A.π (shift a y) = U a (A.π y))
    (gen : Generates (K.split 1 one_pos) H.B)
    (hc : ∀ a j y, K.project j (shiftL a y) = U a (K.project j y))
    (proj : Projects (K.split 1 one_pos) q m H.πs)
    (fin : A.sys.ForcedFast) (covers : A.Covers M) :
    A.Inputs q m M ((Model.quadratic R).lift m) (K.split 1 one_pos) := by
  refine inputs (A := A) H K U hi hp gen hc R.exponent proj ?_ fin covers
  intro x y h
  exact mul_le_mul_of_nonneg_left (p.mono (div_le_div_of_nonneg_right h A.r.δpos.le))
    ((d.range 0).1.trans (d.range 0).2)

end ExactFluid.StarChart
end
