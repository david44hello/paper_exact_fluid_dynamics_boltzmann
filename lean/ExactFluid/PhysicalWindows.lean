-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingSplit
public import ExactFluid.KineticProjection

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace TrackingSpace
open SplitBridge SplitProjection
variable {m : Maxwell} {q γ C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E} {D : Split q m L} {N u : Orbit}

theorem to_window (hu : Mild m q N u) (hb : LocalBound u) (hn : ∃ B, ∀ t, ‖N t‖ ≤ B)
    {T : ℝ} (_hT : 0 ≤ T) :
    LinearSource.Equation q m univ T 0 (u 0) (realTime N) (realTime u) := by
  obtain ⟨f,n,hf,hN,he⟩ := hu
  obtain ⟨B,hB⟩ := hn
  obtain ⟨U,hU⟩ := hb T.toNNReal
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ z, f t z = density q (realTime u t) z := by
    have h := hf.2 t.toNNReal
    rwa [Real.coe_toNNReal _ ht.1] at h
  have hs : LinearSource.Source q m T (realTime N) (Function.uncurry n) B := by
    refine ⟨hN.1,(norm_nonneg _).trans (hB 0),fun t _ => hB _,?_⟩
    intro t ht
    have h := hN.2 t.toNNReal
    rw [Real.coe_toNNReal _ ht.1] at h
    filter_upwards [h] with z hz
    exact hz.trans (mul_comm _ _)
  have hbound : LinearSource.Bound q 0 T (Function.uncurry f) U := by
    refine ⟨hf.1,(norm_nonneg _).trans (hU 0 zero_le),?_⟩
    intro s h
    filter_upwards [hm s h,Conservation.density_bound q (realTime u s)] with z hz hv
    simp only [Memory.weight,neg_zero,zero_mul,Real.exp_zero,one_mul,Function.uncurry_apply_pair,hz]
    exact hv.trans (hU _ (Real.toNNReal_mono h.2))
  refine ⟨⟨measurable_const,fun _ _ => le_rfl,0,fun _ _ => le_rfl⟩,
    _,_,B,U,hs,hbound,hm,?_⟩
  have hzero := hf.2 0
  filter_upwards [he,hzero] with z hz h₀
  intro t ht
  have ht' := hz t.toNNReal
  rw [Real.coe_toNNReal _ ht.1] at ht'
  have heq : LinearSource.rhs m 0 univ (Function.uncurry f) (Function.uncurry n) z =
      (Tracking.linearRhs m f + trace n) z := by
    funext s
    simp only [LinearSource.rhs,LinearSource.line,Pi.add_apply,LinearSource.applyK,indicator_univ,
      LinearSource.K,Pi.zero_apply,add_zero,Function.uncurry_apply_pair,SlowGas.flow,
      Tracking.linearRhs,trace]
    ring
  rw [heq,← h₀]
  exact ht'

theorem windows_of_physical (hw : PhysicalPropagation D γ C) : Windows D γ C := by
  intro N u hu hb hn T hT
  have h := hw hT (to_window hu hb hn hT)
  exact ⟨h.integrated,h.estimate⟩

theorem LinearSolver.change {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
    (s : LinearSolver m q γ i P C) (e : E ≃L[ℝ] E) :
    LinearSolver m q γ (i.comp e.symm.toContinuousLinearMap) (e.toContinuousLinearMap.comp P) C := by
  have hf : Tracking.fast (i.comp e.symm.toContinuousLinearMap) (e.toContinuousLinearMap.comp P) =
      Tracking.fast i P := by
    funext x
    simp [Tracking.fast]
  constructor
  · exact s.nonneg
  · rw [hf]
    exact s.exists_bound
  · intro N u v hu hv
    rw [hf]
    exact s.unique hu hv

end TrackingSpace

end ExactFluid
end
