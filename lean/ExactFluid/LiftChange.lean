-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowLift
public import ExactFluid.ForcedSystem

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SplitBridge
open SplitProjection SpectralSplit PositiveFlow
variable {m : Maxwell} {q γ : ℝ} {M : Gas} {P : Evolution Spectrum.Space}
  {Q : Splitting P.S γ} {F : Flow (realSlow P.S γ)} {D : Split q m F}

/-- In the adapted coordinates the homogeneous curves lift to exactly
the original transport solutions. Variation of constants now works with
measurable, integrable forcing on every finite window. -/
theorem Matches.lift_curves (h : Matches Q F) (R : MemoryPDE.R1 q)
    (hm : equilibrium q m M) (hj : ∀ x, up (D.j x) = x)
    (hS : Spectrum.linearFlow m (flow P.S))
    (e : realSlow P.S γ ≃L[ℝ] realSlow P.S γ) :
    OuterCutoff.LiftCurves (M := M) R (D.change e) := by
  let := finite_real Q
  intro r θ d T x w ht hx hw
  let U := Model.gas (r:=r) R hm D.data_i θ (r.γ+2) d.range d.off d.on d.lip
  let V := Model.gas (r:=r) R hm (D.change e).data_i θ (r.γ+2) d.range d.off d.on d.lip
  have hom (y : realSlow P.S γ) :
      Transport q m 0 T (fun t => (D.change e).i ((F.change e).R t y))
        (fun t => V.linear ((D.change e).i ((F.change e).R t y))) := by
    have he : (fun t => (D.change e).i ((F.change e).R t y)) =
        fun t => D.i (F.R t (e.symm y)) := by
      funext t
      change D.i (e.symm (e (F.R t (e.symm y)))) = _
      rw [e.symm_apply_apply]
    simp_rw [show ∀ t, (D.change e).i ((F.change e).R t y) = D.i (F.R t (e.symm y))
      from fun t => congrFun he t]
    exact Model.SlowLift.homogeneous D U R h hj hS (e.symm y)
  exact Model.SlowLift.of_homogeneous V hom ht hx hw

end SplitBridge

end ExactFluid
end
