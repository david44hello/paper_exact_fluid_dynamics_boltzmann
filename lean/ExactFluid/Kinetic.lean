-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Basic

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

theorem shift_dist (a : Box) (f g : Gas) :
    dist (shift a f) (shift a g) = dist f g := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact Lp.norm_compMeasurePreserving _ _

theorem shift_add (a b : Box) (f : Gas) :
    shift a (shift b f) = shift (b + a) f := by
  unfold shift
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : origin b ∘ origin a = origin (b + a) := by
    funext z
    simp [origin, add_assoc]
  exact congrArg (fun h : {g : Phase → Phase // MeasurePreserving g volume volume} =>
    Lp.compMeasurePreserving h.val h.property f)
    (show (⟨origin b ∘ origin a, (origin_preserves b).comp (origin_preserves a)⟩ :
        {g : Phase → Phase // MeasurePreserving g volume volume}) =
      ⟨origin (b+a), origin_preserves (b+a)⟩ from Subtype.ext he)

theorem shift_zero (f : Gas) : shift 0 f = f := by
  unfold shift
  have he : origin 0 = id := by funext z; simp [origin]
  exact (congrArg (fun h : {g : Phase → Phase // MeasurePreserving g volume volume} =>
    Lp.compMeasurePreserving h.val h.property f)
    (show (⟨origin 0, origin_preserves 0⟩ : {g : Phase → Phase // MeasurePreserving g volume volume}) =
      ⟨id, MeasurePreserving.id _⟩ from Subtype.ext he)).trans (Lp.compMeasurePreserving_id_apply f)

theorem solution.restart {q : ℝ} {F : Orbit} (h : solution q F) (s : ℝ≥0) :
    solution q (tailOrbit F s) := by
  refine ⟨fun t => h.1 _, fun T => ?_, fun u a => ?_⟩
  · obtain ⟨C, hC⟩ := h.2.1 (s + T)
    exact ⟨C, fun t ht => hC _ (add_le_add_right ht _)⟩
  · rw [show tailOrbit (tailOrbit F s) u = tailOrbit F (s + u) by
      funext t; simp [tailOrbit, add_assoc]]
    exact h.2.2 _ _

theorem solution.shifted {q : ℝ} {F : Orbit} (h : solution q F) (a : Box) :
    solution q (translate a F) := by
  refine ⟨fun t => ?_, fun T => ?_, fun u b => ?_⟩
  · have hp := origin_preserves a
    have hh := hp.quasiMeasurePreserving.ae (h.1 t)
    filter_upwards [Lp.coeFn_compMeasurePreserving (F t) hp, hh] with z hz hz'
    exact le_trans hz' hz.ge
  · obtain ⟨C, hC⟩ := h.2.1 T
    exact ⟨C, fun t ht => (Lp.norm_compMeasurePreserving _ _).trans_le (hC t ht)⟩
  · rw [show translate b (tailOrbit (translate a F) u) = translate (a+b) (tailOrbit F u) by
      funext t; exact shift_add b a _]
    exact h.2.2 _ _

end ExactFluid
end
