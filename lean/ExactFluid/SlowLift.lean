-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowLiftTransport

@[expose] public section
noncomputable section
namespace ExactFluid.PositiveFlow.Model.SlowLift
open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold SplitProjection SpectralSplit
open scoped NNReal ENNReal RealInnerProductSpace

variable {q T a b γ : ℝ} {m : Maxwell} {M : Gas} {r : Rates}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Flow E} {i : E →L[ℝ] Gas} {p : Gas →L[ℝ] E}
variable {A : Model q m M i p r}

/-! ## Lift of forced slow trajectories (Lemma 2.3)

`Transport` requests jointly measurable representatives at **every** time.
The forcing is taken measurable on the window. -/

def linearMap (A : Model q m M i p r) : Gas →L[ℝ] Gas := A.Q M + A.Q.flip M

theorem measured_coeff (L : Flow E) (l : E →L[ℝ] ℝ) {w : ℝ → E}
    (hw : StronglyMeasurable ((Icc 0 T).indicator w)) :
    Measurable ((Icc 0 T).indicator (fun t => l (L.R (-t) (w t)))) := by
  let u := (Icc 0 T).indicator w
  have h : Continuous (fun v : ℝ × E => l (L.R (-v.1) v.2)) :=
    l.continuous.comp ((L.continuous_R.comp continuous_fst.neg).clm_apply continuous_snd)
  have he : (Icc 0 T).indicator (fun t => l (L.R (-t) (w t))) =
      fun t => l (L.R (-t) (u t)) := by
    funext t
    by_cases ht : t ∈ Icc 0 T <;> simp [ht,u]
  rw [he]
  exact (h.comp_stronglyMeasurable (stronglyMeasurable_id.prodMk hw)).measurable

theorem of_homogeneous [FiniteDimensional ℝ E] (A : Model q m M i p r)
    (hom : ∀ y : E, Transport q m 0 T (fun t => i (L.R t y))
      (fun t => A.linear (i (L.R t y))))
    {x w : ℝ → E} (ht : 0 ≤ T)
    (hx : IntegralCurve T x (fun t => L.A (x t) + w t))
    (hw : StronglyMeasurable ((Icc 0 T).indicator w)) :
    Transport q m 0 T (fun t => i (x t)) (fun t => A.linear (i (x t)) + A.J (i (w t))) := by
  let e := Module.finBasis ℝ E
  let c := fun j t => coord e j (L.R (-t) (x t))
  let d := fun j t => coord e j (L.R (-t) (w t))
  let u := fun j t => i (L.R t (e j))
  have hu (t : ℝ) : ∑ j, c j t • u j t = i (x t) := by
    simpa only [map_sum,map_smul] using congrArg i (rebuild e L t (x t))
  have hv (t : ℝ) : ∑ j, d j t • u j t = i (w t) := by
    simpa only [map_sum,map_smul] using congrArg i (rebuild e L t (w t))
  have hh := transport_sum Finset.univ (fun j t => c j t • u j t)
    (fun j t => c j t • linearMap A (u j t) + d j t • A.J (u j t))
    (fun j => transport_mul A ht (coordinates e ht hx (coord e j))
      (measured_coeff L (coord e j) hw) (hom (e j)))
  simp only [hu,Finset.sum_add_distrib,← map_smul,← map_sum,hv] at hh
  exact hh

section Actual
variable {P : Evolution Spectrum.Space} {Q : Splitting P.S γ}
  {F : Flow (realSlow P.S γ)} (D : SplitProjection.Split q m F)
  (U : Model q m M D.i D.data r) (B : MemoryPDE.R1 q)
  (hL : SplitBridge.Matches Q F) (hj : ∀ e, SplitBridge.up (D.j e) = e)
  (hS : Spectrum.linearFlow m (SpectralSplit.flow P.S))
  {x w : ℝ → realSlow P.S γ}

include B hL hj hS

/-- Exact positive transport on the real slow subspace. The source is
measurable on the window and need not be bounded. -/
theorem lift (ht : 0 ≤ T)
    (hx : IntegralCurve T x (fun t => F.A (x t) + w t))
    (hw : StronglyMeasurable ((Icc 0 T).indicator w)) :
    Transport q m 0 T (fun t => D.i (x t))
      (fun t => U.linear (D.i (x t)) + U.J (D.i (w t))) := by
  let := finite_real Q
  exact of_homogeneous U (homogeneous D U B hL hj hS) ht hx hw

end Actual

end ExactFluid.PositiveFlow.Model.SlowLift
