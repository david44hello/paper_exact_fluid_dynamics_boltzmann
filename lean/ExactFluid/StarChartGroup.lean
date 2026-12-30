-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveSplit

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart
open MeasureTheory Set Filter Topology PositiveFlow.Model
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ : ℝ}
variable {D : Slow.Projected σ Gas E} {B : E →L[ℝ] E}

/-- The pointwise generator identification also works for a change of
coordinates on the actual restricted group. -/
def Generates (D : Slow.Projected σ Gas E) (B : E →L[ℝ] E) : Prop :=
  ∀ x, HasDerivAt (fun t => D.S t x) (B x) 0

/-- Differentiate a moving vector using only the generator at zero. -/
theorem Generates.apply_deriv (h : Generates D B) {f : ℝ → E} {v : E} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => D.S s (f s)) (B (D.S t (f t)) + D.S t v) t := by
  have hs : Tendsto (fun r : ℝ => D.S (t+r)) (𝓝[≠] 0) (𝓝 (D.S t)) := by
    have ht : Tendsto (fun r : ℝ => t+r) (𝓝[≠] 0) (𝓝 (t+0)) :=
      tendsto_const_nhds.add nhdsWithin_le_nhds
    rw [add_zero] at ht
    exact (D.continuous.tendsto t).comp ht
  have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hv := (hc.tendsto (D.S t,v)).comp
    (hs.prodMk_nhds (hasDerivAt_iff_tendsto_slope_zero.mp hf))
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (h (D.S t (f t)))
  refine hasDerivAt_iff_tendsto_slope_zero.mpr
    ((hd.add hv).congr' ?_)
  filter_upwards with r
  simp only [Function.comp_apply,zero_add, D.at_zero, D.group, add_comm r t, map_smul, map_sub, ← smul_add]
  congr 1
  abel

variable [CompleteSpace E]

/-- The continuous Duhamel curve solves the prescribed-source integral
equation, including at both endpoints of the finite window. -/
theorem Generates.integralCurve (h : Generates D B) {T : ℝ} {x w : ℝ → E}
    (hx : ContinuousOn x (Icc 0 T)) (hw : ContinuousOn w (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, x t = D.S t (x 0) +
      ∫ s in Ioc (0:ℝ) t, D.S (t-s) (w s)) :
    IntegralCurve T x (fun t => B (x t) + w t) := by
  let k := fun s => D.S (-s) (w s)
  let u := fun t => x 0 + ∫ s in (0:ℝ)..t, k s
  have ck : ContinuousOn k (Icc 0 T) :=
    (D.continuous.comp continuous_neg).continuousOn.clm_apply hw
  have ik (t : ℝ) (ht : t ∈ Icc 0 T) : IntervalIntegrable k volume 0 t :=
    (ck.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have factor (t : ℝ) (ht : t ∈ Icc 0 T) : x t = D.S t (u t) := by
    unfold u
    rw [he t ht, map_add,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ (ik t ht),
      intervalIntegral.integral_of_le ht.1]
    simp only [k, D.group, sub_eq_add_neg]
  intro t ht
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi : IntervalIntegrable (fun s => B (x s) + w s) volume 0 t :=
    (((B.continuous.comp_continuousOn hx).add hw).mono sub).intervalIntegrable_of_Icc ht.1
  refine ⟨hi, ?_⟩
  rw [← sub_eq_iff_eq_add', eq_comm]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hx.mono sub) _ hi
  intro s hs
  have hm := sub (Ioo_subset_Icc_self hs)
  have hn : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
  have du : HasDerivAt u (k s) s :=
    (intervalIntegral.integral_hasDerivAt_right (ik s hm)
      ((ck.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
        ⟨hs.1,hs.2.trans_le ht.2⟩) (ck.continuousAt hn)).const_add _
  have hd := (h.apply_deriv du).congr_of_eventuallyEq
    (show x =ᶠ[𝓝 s] (fun a => D.S a (u a)) from eventually_of_mem hn factor)
  rw [← factor s hm, show D.S s (k s) = w s by simp only [k, D.group, add_neg_cancel, D.at_zero]] at hd
  exact hd

/-- The actual group of the bounded slow generator. -/
def group (B : E →L[ℝ] E) (t : ℝ) := NormedSpace.exp (t • B)

theorem group_continuous (B : E →L[ℝ] E) : Continuous (group B) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const B t).continuousAt

omit [CompleteSpace E] in
theorem group_zero (B : E →L[ℝ] E) (x : E) : group B 0 x = x := by
  rw [group,zero_smul,NormedSpace.exp_zero]
  rfl

theorem group_add (B : E →L[ℝ] E) (t s : ℝ) (x : E) :
    group B t (group B s x) = group B (t+s) x := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  unfold group
  rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left t).smul_right s)]
  rfl

theorem group_generates (he : D.S = group B) : Generates D B := by
  intro x
  rw [he]
  have hd := (hasDerivAt_exp_smul_const B (0:ℝ)).clm_apply (hasDerivAt_const (0:ℝ) x)
  simpa only [group,zero_smul,NormedSpace.exp_zero,one_mul,map_zero,zero_add,add_zero] using hd

omit [CompleteSpace E] in
theorem group_commutes {U : E →L[ℝ] E} (hu : ∀ x, B (U x) = U (B x)) (t : ℝ) (x : E) :
    group B t (U x) = U (group B t x) := by
  have hc : Commute B U := ContinuousLinearMap.ext hu
  exact DFunLike.congr_fun ((hc.smul_left t).exp_left.eq) x

/-- Pointwise generator identification suffices to identify the whole
group, even when it is given by a spectral restriction in other coordinates. -/
theorem Generates.eq_group (h : Generates D B) : D.S = group B := by
  funext t
  ext x
  have hd (s : ℝ) : HasDerivAt (fun r => group B (-r) (D.S r x)) 0 s := by
    have hs : HasDerivAt (fun r => D.S r x) (B (D.S s x)) s := by
      simpa only [map_zero,add_zero] using h.apply_deriv (hasDerivAt_const s x)
    have he := (hasDerivAt_exp_smul_const B (-s)).scomp s (hasDerivAt_id' s).neg
    have he' : HasDerivAt (fun r => group B (-r)) (-(group B (-s) * B)) s := by
      simpa only [group,Function.comp_def,neg_smul,one_smul] using he
    apply (he'.clm_apply hs).congr_deriv
    exact neg_add_cancel _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero, neg_zero, group_zero, D.at_zero] at he
  have hv := congrArg (group B t) (sub_eq_zero.mp he.symm)
  rwa [group_add, add_neg_cancel,group_zero] at hv

end ExactFluid.StarChart
end
