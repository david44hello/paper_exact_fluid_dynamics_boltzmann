-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ChangeWindows
public import ExactFluid.RealBlocks
public import ExactFluid.KineticGraph

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SplitBridge
open SpectralSplit SplitProjection Spectrum
variable {P : Evolution Space} {q γ a b μ : ℝ} {m : Maxwell}
    {Q : Splitting P.S γ} {L : SplitProjection.Flow (realSlow P.S γ)}
    {D : Split q m L}

/-- The slow group in the integral source law and the one acting
on generalized eigenvectors coincide at every real time. -/
theorem Matches.group (h : Matches Q L) (H : RealEstimates P Q m q a b) :
    L.R = H.slowGroup.S := by
  have hv (t : ℝ) (ht : 0 ≤ t) (x : realSlow P.S γ) :
      L.R t x = H.slowGroup.S t x :=
    Subtype.ext ((h.intertwine ht x).trans (H.restricted_forward ht x).symm)
  funext t
  apply ContinuousLinearMap.ext
  intro x
  rcases le_or_gt 0 t with ht|ht
  · exact hv t ht x
  calc
    _ = L.R t (H.slowGroup.S (-t) (H.slowGroup.S t x)) := by
      rw [← H.slowGroup.add,neg_add_cancel,H.slowGroup.zero]
    _ = H.slowGroup.S t x := by
      rw [← hv _ (neg_pos.mpr ht).le,← ContinuousLinearMap.comp_apply,← L.group,
        add_neg_cancel,L.zero]
      rfl

theorem Matches.changed (h : Matches Q L) (H : RealEstimates P Q m q a b)
    (d : AdaptedCoordinates Q μ) : (L.change d.change).R = (H.adaptedGroup d).S := by
  funext t
  apply ContinuousLinearMap.ext
  intro x
  change d.change (L.R t (d.change.symm x)) = _
  rw [h.group H]
  rfl

theorem Matches.generator_eq (h : Matches Q L) (H : RealEstimates P Q m q a b)
    (d : AdaptedCoordinates Q μ) : (L.change d.change).A = d.A := by
  apply ContinuousLinearMap.ext
  intro x
  have hd := (L.change d.change).deriv_right x 0
  rw [show (L.change d.change).R 0 = _ from (L.change d.change).zero,
    ContinuousLinearMap.id_apply,h.changed H d] at hd
  exact hd.unique ((H.adaptedGroup d).gen x)

theorem Matches.selection (h : Matches Q L) (H : RealEstimates P Q m q a b)
    (hi : ∀ e, density q (D.i e) =ᵐ[volume] physical m e)
    (d : AdaptedCoordinates Q μ) (ho : FirstShellOrbits m (flow P.S)) :
    SlowGas.Modes.Selects q m γ (D.change d.change).i (L.change d.change).R := by
  rw [h.changed H d]
  exact H.adapted_selects d (fun _ => hi _) ho

theorem slow_bound (hX : P.X = kineticX) (H : RealEstimates P Q m q a b)
    (hi : ∀ e, density q (D.i e) =ᵐ[volume] physical m e)
    (d : AdaptedCoordinates Q μ) :
    OuterCutoff.SlowBound q m (D.change d.change).i := by
  obtain ⟨A,hA,h⟩ := H.regular
  rw [hX] at h
  refine ⟨A * ‖d.change.symm.toContinuousLinearMap‖, by positivity, ?_⟩
  intro x
  let y := d.change.symm x
  have hb := (Xball_iff m _ _).mp (h y (mem_realSlow.mp y.property).1)
  filter_upwards [hi y,hb] with z he hh
  change |density q (D.i y) z| * _ ≤ _
  rw [he,mul_comm,physical,MemoryPDE.Xweight,mul_assoc A]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans
    (hh.trans (mul_le_mul_of_nonneg_left (d.change.symm.toContinuousLinearMap.le_opNorm x) hA))

theorem represents_change (hi : representsSpace m (flow P.S) q γ D.i)
    (d : AdaptedCoordinates Q μ) :
    representsSpace m (flow P.S) q γ (D.change d.change).i := by
  refine ⟨fun _ => hi.1 _,?_⟩
  intro f hf
  obtain ⟨x,hx⟩ := hi.2 f hf
  refine ⟨d.change x,?_⟩
  change density q (D.i (d.change.symm (d.change x))) =ᵐ[volume] f
  rwa [d.change.symm_apply_apply]

end SplitBridge

end ExactFluid
end
