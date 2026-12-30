-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveSplit
public import ExactFluid.SplitPropagation

@[expose] public section
noncomputable section
namespace ExactFluid.PositiveFlow.Model.SlowLift
open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold SplitProjection
open SlowGas (flow Rep)
open scoped NNReal ENNReal RealInnerProductSpace

variable {q T a b γ : ℝ} {m : Maxwell} {M : Gas} {r : Rates}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Flow E} {i : E →L[ℝ] Gas} {p : Gas →L[ℝ] E}
variable {A : Model q m M i p r}

/-! Scalar calculus on closed windows. The velocities need only be integrable.
We multiply the primitives, so even their exceptional time values cause no
change to the endpoint identities. -/

theorem curve_mul {f g F G : ℝ → ℝ} (ht : 0 ≤ T)
    (hf : IntegralCurve T f F) (hg : IntegralCurve T g G) :
    IntegralCurve T (fun t => f t * g t) (fun t => F t * g t + f t * G t) := by
  intro t h
  have hF := (hf t h).1
  have hG := (hg t h).1
  have sub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le h.1]
    exact Icc_subset_Icc_right h.2
  refine ⟨(hF.mul_continuousOn ((Spectral.continuous ht hg).mono sub)).add
    (hG.continuousOn_mul ((Spectral.continuous ht hf).mono sub)), ?_⟩
  let u := fun s => f 0 + ∫ r in (0:ℝ)..s, F r
  let v := fun s => g 0 + ∫ r in (0:ℝ)..s, G r
  have ac (x : ℝ) (W : ℝ → ℝ) (hw : IntervalIntegrable W volume 0 t) :
      AbsolutelyContinuousOnInterval (fun s => x + ∫ r in (0:ℝ)..s, W r) 0 t := by
    have h0 : AbsolutelyContinuousOnInterval (fun _ => x) 0 t :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    exact h0.add (hw.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hi : (∫ s in (0:ℝ)..t, F s * g s + f s * G s) = u t * v t - u 0 * v 0 := by
    rw [← (ac (f 0) F hF).integral_deriv_mul_eq_sub (ac (g 0) G hG)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hF.ae_hasDerivAt_integral, hG.ae_hasDerivAt_integral] with s hs hs' hm
    have hst := uIoc_subset_uIcc hm
    have hu : HasDerivAt u (F s) s := (hs hst 0 (by simp)).const_add _
    have hv : HasDerivAt v (G s) s := (hs' hst 0 (by simp)).const_add _
    change _ = deriv u s * v s + u s * deriv v s
    rw [hu.deriv,hv.deriv,show f s = u s from (hf s (sub hst)).2,
      show g s = v s from (hg s (sub hst)).2]
  dsimp only
  rw [hi,show f t = u t from (hf t h).2,show g t = v t from (hg t h).2,
    show u 0 = f 0 by simp [u], show v 0 = g 0 by simp [v],add_sub_cancel]

theorem curve_sum {ι : Type} (s : Finset ι) (f F : ι → ℝ → ℝ)
    (h : ∀ j, IntegralCurve T (f j) (F j)) :
    IntegralCurve T (fun t => ∑ j ∈ s, f j t) (fun t => ∑ j ∈ s, F j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t _; simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    intro t ht
    obtain ⟨hi,he⟩ := h j t ht
    obtain ⟨hi',he'⟩ := ih t ht
    refine ⟨hi.add hi',?_⟩
    dsimp only at he' ⊢
    rw [intervalIntegral.integral_add hi hi',he,he']
    abel

theorem scalar_curve [CompleteSpace E] {x X : ℝ → E} (hx : IntegralCurve T x X)
    (l : E →L[ℝ] ℝ) :
    IntegralCurve T (fun t => l (x t)) (fun t => l (X t)) := by
  intro t ht
  obtain ⟨hi,he⟩ := SplitProjection.transport l ht.1 (hx t ht).1
    (g := fun s => l (X s)) (fun _ _ => rfl)
  refine ⟨hi,?_⟩
  dsimp only
  rw [(hx t ht).2,map_add,he]

theorem group_deriv (L : Flow E) (x : E) (t : ℝ) :
    HasDerivAt (fun s => L.R s x) (L.R t (L.A x)) t := by
  have h0 : HasDerivAt (fun s => L.R s x) (L.A x) 0 := by
    simpa only [L.zero,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_zero,add_zero,zero_add] using (L.deriv 0).clm_apply (hasDerivAt_const (0:ℝ) x)
  have h := (L.R t).hasFDerivAt.comp_hasDerivAt 0 h0
  rw [← sub_self t] at h
  have he (s : ℝ) : L.R t (L.R (s-t) x) = L.R s x := by
    rw [← ContinuousLinearMap.comp_apply, ← L.group, add_sub_cancel]
  simpa only [Function.comp_def, he] using h.comp_sub_const t t

theorem inverse_curve (L : Flow E) (l : E →L[ℝ] ℝ) (x : E) :
    IntegralCurve T (fun s => l (L.R (-s) x))
      (fun s => -l (L.R (-s) (L.A x))) := by
  intro t _
  have hc : Continuous (fun s => -l (L.R (-s) (L.A x))) :=
    (l.continuous.comp ((L.continuous_R.comp continuous_neg).clm_apply continuous_const)).neg
  have hi := hc.intervalIntegrable (μ := volume) 0 t
  refine ⟨hi,?_⟩
  have hd (s : ℝ) : HasDerivAt (fun u => l (L.R (-u) x)) (-l (L.R (-s) (L.A x))) s := by
    have h := (group_deriv L x (-s)).scomp s (hasDerivAt_id' s).neg
    simpa only [Function.comp_def,neg_smul,one_smul,map_neg] using
      l.hasFDerivAt.comp_hasDerivAt s h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi,add_sub_cancel]

section Basis
variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι]
  (e : Module.Basis ι ℝ E)

def coord (j : ι) := (e.coord j).toContinuousLinearMap

theorem reconstruct (y : E) : ∑ j, coord e j y • e j = y :=
  e.sum_repr y

theorem row (l : E →L[ℝ] ℝ) (y : E) : ∑ j, l (e j) * coord e j y = l y := by
  have h := congrArg l (reconstruct e y)
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using h

include e in
/-- Variation of coordinates in the inverse slow group. -/
theorem coordinates (ht : 0 ≤ T) {x w : ℝ → E}
    (hx : IntegralCurve T x (fun t => L.A (x t) + w t)) (l : E →L[ℝ] ℝ) :
    IntegralCurve T (fun t => l (L.R (-t) (x t))) (fun t => l (L.R (-t) (w t))) := by
  let := FiniteDimensional.completeSpace ℝ E
  have h := curve_sum Finset.univ _ _ (fun j =>
    curve_mul ht (inverse_curve L l (e j)) (scalar_curve hx (coord e j)))
  refine Spectral.integral_congr ht ?_ ?_ h
  · intro t _
    exact row e (l.comp (L.R (-t))) (x t)
  · intro t _
    dsimp only
    simp only [neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    rw [show ∑ j, l (L.R (-t) (L.A (e j))) * coord e j (x t) =
      l (L.R (-t) (L.A (x t))) from row e ((l.comp (L.R (-t))).comp L.A) (x t),
      show ∑ j, l (L.R (-t) (e j)) * coord e j (L.A (x t) + w t) =
      l (L.R (-t) (L.A (x t) + w t)) from row e (l.comp (L.R (-t))) _,
      map_add,map_add,neg_add_cancel_left]

theorem rebuild (L : Flow E) (t : ℝ) (y : E) :
    ∑ j, coord e j (L.R (-t) y) • L.R t (e j) = y := by
  simp only [← map_smul,← map_sum,reconstruct]
  simpa only [neg_neg] using L.inv (-t) y

end Basis

end ExactFluid.PositiveFlow.Model.SlowLift
