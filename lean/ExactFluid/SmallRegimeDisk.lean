-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. A uniform Maxwellian section over the entire construction disk.
module
public import ExactFluid.MaxwellianRegime
public import ExactFluid.ManifoldTheorem

@[expose] public section
noncomputable section
namespace ExactFluid.SmallRegime
open MeasureTheory Set Filter Topology MaxwellResidual MatchedMaxwell ExactFluid.Manifold
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q δ γ η C : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas}
  {P : Gas →L[ℝ] E} {h : E → Gas} {J : Gas → Gas}

/-- The bounds needed for a stationary past are separate bounds on
the two components. A single ambient ball would lose part of the disk. -/
theorem equilibrium_section {r : Graph.Rates} {S : Type} [NormedAddCommGroup S]
    {L : Dynamics r P S} {g : Disk E r → Fast P}
    {hi : ∀ x, P (i x) = x} (hg : L.Properties g) (sp : Splits q M hi L)
    {v : Gas} {n : Maxwell} (hv : equilibrium q n v)
    (hx : ‖P (v-M)‖ < r.δ) (hz : ‖v-M-i (P (v-M))‖ ≤ r.δ) :
    v - M - i (P (v-M)) = extend g (P (v-M)) := by
  have hp : L.Past ⟨fun _ => clip r (P (v-M)), fun _ => residual hi (v-M)⟩ := by
    intro T hT
    exact segment_of_signed sp (equilibrium_signed hv) (T:=⟨T,hT⟩)
      (fun _ _ => hx) (fun _ _ => hz)
  exact congrArg Subtype.val (hg.equilibrium _ _ hp).symm

/-- The reference map J and the constant are common to all sufficiently
small disks of the fixed split. The coordinates are those of the constructed
graph, including its original norm. -/
structure WholeDisk (q : ℝ) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (h : E → Gas) (δ : ℝ) (J : Gas → Gas) (C : ℝ) : Prop where
  section_eq : ∀ x, ‖x‖ < δ → J (M + i x) = M + i x + h x
  spec : ∀ x, ‖x‖ < δ → ∀ v, J (M + i x) = v ↔ Matches q (M + i x) v
  coordinate : ∀ x, ‖x‖ < δ → P (J (M + i x) - M) = x
  residual : ∀ x, ‖x‖ < δ → J (M + i x) - M - i (P (J (M + i x) - M)) = h x
  bound : ∀ x, ‖x‖ < δ → ‖h x‖ ≤ C * ‖x‖^2
  difference : ∀ x, ‖x‖ < δ → ∀ y, ‖y‖ < δ →
    ‖h x - h y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x-y‖

namespace WholeDisk
variable (H : WholeDisk q M i P h δ J C)
include H

theorem matched (x : E) (hx : ‖x‖ < δ) :
    Matches q (M + i x) (M + i x + h x) :=
  (H.spec x hx _).mp (H.section_eq x hx)

theorem unique (x : E) (hx : ‖x‖ < δ) (v : Gas) :
    Matches q (M + i x) v ↔ v = M + i x + h x := by
  rw [← H.spec x hx,H.section_eq x hx,eq_comm]

theorem graph_eq : graphSet M i h δ = {v | ∃ x, ‖x‖ < δ ∧ Matches q (M + i x) v} := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact ⟨x,hx,H.matched x hx⟩
  · rintro ⟨x,hx,hm⟩
    exact ⟨x,by rwa [Metric.mem_ball,dist_zero_right],((H.unique x hx v).mp hm).symm⟩

theorem equilibria (v : Gas) (hv : v ∈ graphSet M i h δ) : ∃ n, equilibrium q n v := by
  rw [H.graph_eq] at hv
  obtain ⟨_,_,n,_,hn⟩ := hv
  exact ⟨n,hn⟩

theorem stationary (v : Gas) (hv : v ∈ graphSet M i h δ) :
    solution q (fun _ => v) := by
  obtain ⟨n,hn⟩ := H.equilibria _ hv
  exact ⟨fun _ => (Lp.coeFn_nonneg _).mpr (equilibrium_nonneg hn),
    fun _ => ⟨‖v‖,fun _ _ => le_rfl⟩,equilibrium_signed hn⟩

theorem constant (hu : FiniteUnique q) {G : Orbit} (hG : solution q G)
    (hv : G 0 ∈ graphSet M i h δ) : G = fun _ => G 0 :=
  solution_unique hu hG (H.stationary _ hv) rfl

end WholeDisk

open SplitProjection MemoryPDE OuterCutoff
variable {F : Flow E} {D : Split q m F} {R : R1 q} {hm : equilibrium q m M}
    {U : Box → E →ₗᵢ[ℝ] E}

/-- The derivative of the moment match identifies the full ambient
projection, and hence the dimension, in the conserved regime. -/
theorem conserved_space (hq : 6 < q) (hM : equilibrium q m M)
    {c : Thermal.Coefficients E} (hr : c.realizes m q D.i)
    (hf : ∀ g, D.data g = 0 → totals q g = 0) :
    D.i.comp D.data = projection hq m M ∧
    D.i.range = (tangent hq m).range ∧ Module.finrank ℝ E = 5 := by
  have he := conserved_projection hq hM hr D.data_i hf
  have hrange : D.i.range = (projection hq m M).range := by
    rw [← he]
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨D.i x,congrArg D.i (D.data_i x)⟩
    · rintro ⟨g,rfl⟩
      exact ⟨D.data g,rfl⟩
  refine ⟨he,hrange.trans (projection_range hq hM),?_⟩
  have hi := LinearMap.finrank_range_of_inj (f:=D.i.toLinearMap)
    (Function.LeftInverse.injective D.data_i)
  exact hi.symm.trans ((congrArg (fun V : Submodule ℝ Gas => Module.finrank ℝ V) hrange).trans
    (projection_rank hq hM))

/-- The radius is chosen before the slope, transition, and graph. Every
construction for this split with radius at most d has the same section
on its entire disk. -/
theorem uniform_disk (R : R1 q) (hm : equilibrium q m M)
    {c : Thermal.Coefficients E} (hr : c.realizes m q D.i)
    (hf : ∀ g, D.data g = 0 → totals q g = 0) :
    ∃ (J : Gas → Gas) (d C : ℝ), 0 < d ∧ 0 < C ∧ J M = M ∧
      HasStrictFDerivAt (fun x => J (M + D.i x)) D.i 0 ∧
      ∀ {U : Box → E →ₗᵢ[ℝ] E} {γ η δ : ℝ}, δ ≤ d →
      ∀ W : Built R hm D U γ η δ, WholeDisk q M D.i D.data (extend W.g) δ J C := by
  obtain ⟨J,r,B,K,L⟩ := MaxwellResidual.local_map R.exponent hm
  let C := B * ‖D.i‖^2 + 1
  have hB := L.constant_pos
  have hC : 0 < C := by unfold C; positivity
  have hnear : ∀ᶠ x in 𝓝 (0:E), M + D.i x ∈ Metric.ball M r := by
    have hc : ContinuousAt (fun x => M + D.i x) 0 :=
      continuousAt_const.add D.i.continuous.continuousAt
    apply hc.preimage_mem_nhds
    simpa using Metric.ball_mem_nhds M L.radius_pos
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff_ball.mp
    (hnear.and (L.conserved hm hr D.data_i hf))
  refine ⟨J,min d (1/C),C,lt_min hd (by positivity),hC,L.center,
    L.slow_derivative hm hr,?_⟩
  intro U γ η δ hδ W
  have inside (x : E) (hx : ‖x‖ < δ) : x ∈ Metric.ball (0:E) d := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.trans_le (hδ.trans (min_le_left _ _))
  have leC : B * ‖D.i‖^2 ≤ C := le_add_of_nonneg_right zero_le_one
  have hres (x : E) (hx : ‖x‖ < δ) :
      J (M + D.i x) - M - D.i (D.data (J (M + D.i x) - M)) = extend W.g x ∧
      ‖extend W.g x‖ ≤ C * ‖x‖^2 := by
    obtain ⟨_,⟨n,_,hn⟩,hp,he⟩ := hs x (inside x hx)
    change ‖J (M + D.i x) - M - D.i (D.data (J (M + D.i x) - M))‖ ≤ _ at he
    have hb := he.trans (mul_le_mul_of_nonneg_right leC (sq_nonneg _))
    have hh : C * ‖x‖ ≤ 1 := (le_div_iff₀' hC).mp
      (hx.le.trans (hδ.trans (min_le_right _ _)))
    have hz : C * ‖x‖^2 ≤ δ := by
      rw [sq,← mul_assoc]
      exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans hx.le
    have heq := equilibrium_section W.properties W.equations.spectral.split.reduction.splits hn
      (by rw [W.radius,hp]; exact hx) (by rw [W.radius]; exact hb.trans hz)
    rw [hp] at heq hb ⊢
    exact ⟨heq,heq ▸ hb⟩
  have hcoord (x : E) (hx : ‖x‖ < δ) := (hs x (inside x hx)).2.2.1
  have hsec (x : E) (hx : ‖x‖ < δ) : J (M + D.i x) = M + D.i x + extend W.g x := by
    rw [← (hres x hx).1,hcoord x hx]
    abel
  refine ⟨hsec,fun x hx => L.spec _ (hs x (inside x hx)).1,
    hcoord,fun x hx => (hres x hx).1,fun x hx => (hres x hx).2,?_⟩
  intro x hx y hy
  have h := L.error _ (hs x (inside x hx)).1 _ (hs y (inside y hy)).1
  have hp := conserved_projection R.exponent hm hr D.data_i hf
  rw [hsec x hx,hsec y hy,← hp,ContinuousLinearMap.comp_apply,add_sub_add_left_eq_sub,
    map_sub,D.data_i,D.data_i,map_sub] at h
  rw [show M + D.i x + extend W.g x - (M + D.i y + extend W.g y) -
    (D.i x - D.i y) = extend W.g x - extend W.g y by abel] at h
  simp only [dist_eq_norm,add_sub_cancel_left,add_sub_add_left_eq_sub,← map_sub] at h
  apply h.trans
  calc
    _ ≤ B * (‖D.i‖ * ‖x‖ + ‖D.i‖ * ‖y‖) * (‖D.i‖ * ‖x-y‖) := by
      gcongr <;> apply ContinuousLinearMap.le_opNorm
    _ = B * ‖D.i‖^2 * (‖x‖ + ‖y‖) * ‖x-y‖ := by ring
    _ ≤ _ := by gcongr

end ExactFluid.SmallRegime
end
