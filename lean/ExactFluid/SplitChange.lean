-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitProjection

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SplitProjection

variable {q : ℝ} {m : Maxwell} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Flow E) (e : E ≃L[ℝ] E)

/-- Change only the Euclidean coordinates in the projected system.
No kinetic norm, datum, or starred source is rescaled. -/
def Flow.change : Flow E where
  P := e.toContinuousLinearMap.comp L.P
  S := L.S
  U := L.U
  K := L.K
  R t := e.arrowCongr e (L.R t)
  A := e.arrowCongr e L.A
  zero := by
    ext x
    simp [L.zero]
  group t s := by
    ext x
    simp [L.group]
  deriv t := by
    have hd := (e.arrowCongr e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (L.deriv t)
    have he : e.arrowCongr e (L.A.comp (L.R t)) =
        (e.arrowCongr e L.A).comp (e.arrowCongr e (L.R t)) := by
      ext x
      simp
    rw [← he]
    exact hd
  intertwine t ht x := by simp [L.intertwine t ht]
  start := L.start
  add := L.add
  cont := L.cont
  integ := L.integ
  duhamel := L.duhamel

variable {L} (D : Split q m L)

def Split.change (e : E ≃L[ℝ] E) : Split q m (L.change e) where
  i := D.i.comp e.symm.toContinuousLinearMap
  j := D.j.comp e.symm.toContinuousLinearMap
  same x := D.same _
  retract x := by
    change e (L.P (D.j (e.symm x))) = x
    rw [D.retract,e.apply_symm_apply]
  invariant t ht x := by
    change L.S t (D.j (e.symm x)) = D.j (e.symm (e.arrowCongr e (L.R t) x))
    simp [D.invariant t ht]
  src := e.toContinuousLinearMap.comp D.src
  agree h := congrArg e (D.agree h)
  limit h := (e.continuous.tendsto _).comp (D.limit h)

theorem Split.change_data (e : E ≃L[ℝ] E) :
    (D.change e).data = e.toContinuousLinearMap.comp D.data := rfl

@[simp] theorem Split.change_fast (e : E ≃L[ℝ] E) : (D.change e).fast = D.fast := by
  ext x
  simp [Split.fast,change,Split.data]

@[simp] theorem Split.change_fastSrc (e : E ≃L[ℝ] E) :
    (D.change e).fastSrc = D.fastSrc := by
  ext x
  simp [Split.fastSrc,change]

theorem Flow.deriv_right (L : Flow E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => L.R s x) (L.R t (L.A x)) t := by
  have hd := (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt 0 (L.deriv 0)
  have hz : HasDerivAt (fun s => L.R s x) (L.A x) 0 := by
    simpa [Function.comp_def,L.zero] using hd
  have h := (L.R t).hasFDerivAt.comp_hasDerivAt 0 hz
  rw [← sub_self t] at h
  have h' (r : ℝ) : L.R t (L.R r x) = L.R (t+r) x := by rw [L.group]; rfl
  simpa only [Function.comp_def,h',add_sub_cancel] using h.comp_sub_const t t

end SplitProjection

end ExactFluid
end
