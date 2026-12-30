-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearSetup

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Integrated equation along the characteristics

The exponential integrating factor uses the primitive of the bounded
measurable damping coefficient. No time derivative of θ is taken.
-/
variable {θ : ℝ → ℝ} {f g n : Rep} {x : Gas} {S : Set Velocity}

theorem Damping.integrable (h : Damping T θ) (hT : 0 ≤ T) :
    IntervalIntegrable θ volume 0 T := by
  obtain ⟨M,hM⟩ := h.bounded
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  apply (integrableOn_const (C := M) (by finiteness)).mono'
    h.meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nn s ⟨hs.1.le,hs.2⟩)]
  exact hM s ⟨hs.1.le,hs.2⟩

private theorem exp_ac {u : ℝ → ℝ} (h : AbsolutelyContinuousOnInterval u 0 T) :
    AbsolutelyContinuousOnInterval (fun s => Real.exp (u s)) 0 T := by
  have he : ContDiff ℝ 1 Real.exp := by fun_prop
  have hc := isCompact_uIcc.image_of_continuousOn h.continuousOn
  obtain ⟨_, hl⟩ := he.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) h

def factor (d : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, d s

def variation (d r : ℝ → ℝ) (x t : ℝ) :=
  Real.exp (-factor d t) * (x + ∫ s in (0:ℝ)..t, Real.exp (factor d s) * r s)

theorem variation_spec {d r : ℝ → ℝ} (x : ℝ) (hd : IntervalIntegrable d volume 0 T)
    (hr : IntervalIntegrable r volume 0 T) :
    let rhs := fun s => r s - d s * variation d r x s
    IntervalIntegrable rhs volume 0 T ∧
      variation d r x T = x + ∫ s in (0:ℝ)..T, rhs s := by
  let j := fun s => Real.exp (factor d s) * r s
  let y := fun t => x + ∫ s in (0:ℝ)..t, j s
  let e := fun t => Real.exp (-factor d t)
  have hp : AbsolutelyContinuousOnInterval (factor d) 0 T :=
    hd.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hj : IntervalIntegrable j volume 0 T := hr.continuousOn_mul (exp_ac hp).continuousOn
  have hc : AbsolutelyContinuousOnInterval (fun _ => x) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hy : AbsolutelyContinuousOnInterval y 0 T :=
    hc.add (hj.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have he : AbsolutelyContinuousOnInterval e 0 T := exp_ac hp.neg
  have hu : AbsolutelyContinuousOnInterval (variation d r x) 0 T := he.fun_mul hy
  have hder : deriv (variation d r x) =ᵐ[volume.restrict (uIoc 0 T)]
      fun s => r s - d s * variation d r x s := by
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [hj.ae_hasDerivAt_integral, hd.ae_hasDerivAt_integral] with s hs hw hs'
    have hv : HasDerivAt y (j s) s := (hs (uIoc_subset_uIcc hs') 0 (by simp)).const_add x
    have hh : HasDerivAt e (e s * -d s) s := (hw (uIoc_subset_uIcc hs') 0 (by simp)).neg.exp
    change deriv (e * y) s = r s - d s * (e s * y s)
    rw [(hh.mul hv).deriv]
    have hx : e s * j s = r s := by
      unfold e j
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hx]
    ring
  refine ⟨hu.intervalIntegrable_deriv.congr_ae hder, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hder, hu.integral_deriv_eq_sub,
    show variation d r x 0 = x by simp [variation,factor], add_sub_cancel]

theorem variation_of_integrates {d y r : ℝ → ℝ} {x : ℝ} (hd : IntervalIntegrable d volume 0 T)
    (hr : IntervalIntegrable (fun s => r s - d s * y s) volume 0 T)
    (he : ∀ t ∈ uIcc 0 T, y t = x + ∫ s in (0:ℝ)..t, r s - d s * y s) :
    y T = variation d r x T := by
  let u := fun t => x + ∫ s in (0:ℝ)..t, r s - d s * y s
  let e := fun s => Real.exp (factor d s)
  have hE : AbsolutelyContinuousOnInterval e 0 T :=
    exp_ac (hd.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hc : AbsolutelyContinuousOnInterval (fun _ => x) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hu : AbsolutelyContinuousOnInterval u 0 T :=
    hc.add (hr.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hi : (∫ s in (0:ℝ)..T, e s * r s) = e T * u T - e 0 * u 0 := by
    rw [← hE.integral_deriv_mul_eq_sub hu]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd.ae_hasDerivAt_integral, hr.ae_hasDerivAt_integral] with s hs hw hs'
    have ht := uIoc_subset_uIcc hs'
    have hv : HasDerivAt e (e s * d s) s := (hs ht 0 (by simp)).exp
    have hh : HasDerivAt u (r s - d s * y s) s := (hw ht 0 (by simp)).const_add x
    rw [hv.deriv, hh.deriv, show y s = u s from he s ht]
    ring
  change y T = Real.exp (-factor d T) * (x + ∫ s in (0:ℝ)..T, e s * r s)
  rw [hi, show u 0 = x by simp [u], show e 0 = 1 by simp [e, factor], one_mul,
    add_sub_cancel, ← mul_assoc, show e T = _ from rfl, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]
  exact he T (by simp)


theorem factor_split (h : Damping T θ) {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t)
    (a : ℝ) :
    Real.exp (-factor (fun u => a + θ u) t) * Real.exp (factor (fun u => a + θ u) s) =
      damp θ t s * weight a t s := by
  have hi := (h.restrict ht.2).integrable ht.1
  have hj := hi.mono_set (show uIcc 0 s ⊆ uIcc 0 t by
    rw [uIcc_of_le hs.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hs.2)
  have hk := hi.mono_set (show uIcc s t ⊆ uIcc 0 t by
    rw [uIcc_of_le hs.2, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hs.1)
  unfold factor damp weight
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_add intervalIntegrable_const hj,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    ← intervalIntegral.integral_of_le hs.2, ← Real.exp_add, ← Real.exp_add,
    ← intervalIntegral.integral_add_adjacent_intervals hj hk]
  congr 1
  ring

theorem free_lines (h : Damping T θ) (q : ℝ) (m : Maxwell) (x : Gas) (n : Rep)
    (z : Phase) {t : ℝ} (ht : t ∈ Icc 0 T) :
    line (free q m θ x n) z t =
      variation (fun s => nu m z.2 + θ s) (line n z) (density q x z) t := by
  have he : SlowGas.flow (-t) (SlowGas.flow t z) = z := by
    simp [SlowGas.flow, travel_time, travel_zero]
  simp only [line, free, Pi.add_apply, initial, D, he, variation, mul_add]
  congr 1
  · have e := factor_split h ht ⟨le_rfl, ht.1⟩ (nu m z.2)
    simp only [show factor (fun s => nu m z.2 + θ s) 0 = 0 by simp [factor],
      Real.exp_zero, mul_one] at e
    rw [e]; rfl
  · rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only
    rw [← mul_assoc, factor_split h ht ⟨hs.1.le,hs.2.le⟩]
    rfl

theorem Force.line_integrable (hn : Force q m β T n a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, IntervalIntegrable (line n z) volume 0 t := by
  filter_upwards [hn.lines ht.2] with z hz
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  have hm : Measurable (line n z) :=
    hn.meas.comp (measurable_id.prodMk (flow_meas.comp (measurable_id.prodMk measurable_const)))
  have hp := poly_pos q z.2
  have hc : Continuous (fun s => (nu m z.2 - β) * a / (weight β T s * poly q z.2)) :=
    continuous_const.div (by unfold weight; fun_prop)
      (fun s => (mul_pos (weight_pos _ _ _) hp).ne')
  refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hz] with s hs
  rwa [Real.norm_eq_abs, le_div_iff₀' (mul_pos (weight_pos _ _ _) hp),
    mul_assoc, mul_comm (poly _ _)]

def rhs (m : Maxwell) (θ : ℝ → ℝ) (S : Set Velocity) (f n : Rep) (z : Phase) (s : ℝ) :=
  line (n + applyK m S f) z s - (nu m z.2 + θ s) * line f z s

/-- The exceptional phase set is simultaneous in the terminal time. -/
def Along (q : ℝ) (m : Maxwell) (T : ℝ) (θ : ℝ → ℝ) (S : Set Velocity)
    (x : Gas) (n f : Rep) : Prop :=
  ∀ᵐ z : Phase, ∀ t ∈ Icc 0 T, IntervalIntegrable (rhs m θ S f n z) volume 0 t ∧
    line f z t = density q x z + ∫ s in (0:ℝ)..t, rhs m θ S f n z s

theorem rhs_full (m : Maxwell) (θ : ℝ → ℝ) (f n : Rep) (z : Phase) (s : ℝ) :
    rhs m θ univ f n z s =
      2 * collision m.value (fun w => f (s, travel z.1 z.2 s, w)) z.2 -
        θ s * line f z s + line n z s := by
  simp only [rhs, line, Pi.add_apply, applyK, indicator_of_mem (mem_univ _), K, SlowGas.flow]
  ring


theorem combined (H : Control q m S β η) (h : Damping T θ) (hn : Star q m T n b)
    (hf : Bound q 0 T f a) (x : Gas) :
    EqAt T (free q m θ x (n + applyK m S f)) (free q m θ x n + step m θ S f) := by
  intro t ht
  filter_upwards [D_add h ((hn.budget β).force H) (H.force (hf.reweight β)) t ht] with z hz
  simp only [free, step, Pi.add_apply, hz, add_assoc]

theorem Bound.applyK_congr (R : R1 q) (hS : MeasurableSet S) (hf : Bound q 0 T f a)
    (hg : Measurable g) (he : EqAt T g f) : EqAt T (applyK m S g) (applyK m S f) := by
  intro t ht
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase => applyK m S g (t,z) = applyK m S f (t,z))
    (measurableSet_eq_fun ((applyK_meas m hS hg).comp (measurable_const.prodMk measurable_id))
      ((applyK_meas m hS hf.meas).comp (measurable_const.prodMk measurable_id)))).mpr
  filter_upwards [hf.slice ht, Measure.ae_ae_of_ae_prod (he t ht)] with y hy hw
  have hg' : Measurable (fun w => g (t,y,w)) :=
    hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  filter_upwards [K_congr (m := m) R hg' hy hw] with v hv
  by_cases h : v ∈ S
  · simp only [applyK, indicator_of_mem h]
    exact hv
  · simp [applyK,h]

theorem Along.mild (he : Along q m T θ S x n f) (H : Control q m S β η)
    (h : Damping T θ) (hn : Star q m T n b) (hf : Bound q 0 T f a) :
    Mild q m T θ S x n f := by
  refine ⟨⟨a,hf⟩, fun t ht => ?_⟩
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae he,
    combined H h hn hf x t ht] with z hz hw
  let y := SlowGas.flow (-t) z
  have hi : IntervalIntegrable (fun s => nu m y.2 + θ s) volume 0 t :=
    intervalIntegrable_const.add ((h.restrict ht.2).integrable ht.1)
  have hv := variation_of_integrates (y := line f y) (r := line (n + applyK m S f) y)
    (x := density q x y) hi (hz t ht).1 (by
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      exact (hz u ⟨hu.1,hu.2.trans ht.2⟩).2)
  have hflow : SlowGas.flow t y = z := by simp [y, SlowGas.flow, travel_time, travel_zero]
  rw [← free_lines h q m x _ y ht] at hv
  unfold line at hv
  rw [hflow] at hv
  exact hv.trans hw

theorem Mild.along (hf : Mild q m T θ S x n f) (H : Control q m S β η)
    (h : Damping T θ) (hn : Star q m T n b) (hT : 0 ≤ T) :
    ∃ g, EqAt T g f ∧ (∃ a, Bound q 0 T g a) ∧ Along q m T θ S x n g := by
  obtain ⟨⟨a,hb⟩, he⟩ := hf
  let r := n + applyK m S f
  let g := free q m θ x r
  have hm : Measurable g := (initial_bound H h (le_refl ‖x‖)).meas.add
    (D_meas h.meas (hn.meas.add (applyK_meas m H.set hb.meas)))
  have hg : EqAt T g f := by
    intro t ht
    filter_upwards [combined H h hn hb x t ht, he t ht] with z hz hw
    exact hz.trans hw.symm
  refine ⟨g,hg,⟨a,hb.congr hm (fun t ht => (hg t ht).mono fun _ hz => hz.symm)⟩, ?_⟩
  have hk := hb.applyK_congr (m := m) H.R H.set hm hg
  have hl := on_lines (P := fun s z => applyK m S g (s,z) = applyK m S f (s,z))
    (measurableSet_eq_fun (applyK_meas m H.set hm) (applyK_meas m H.set hb.meas)) (t := T)
    (fun s hs => hk s ⟨hs.1.le,hs.2.le⟩)
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  filter_upwards [hl, ((hn.budget β).force H).line_integrable ht,
    (H.force (hb.reweight β)).line_integrable ht] with z hz hnz hkz t hst
  let d := fun s => nu m z.2 + θ s
  let u := variation d (line r z) (density q x z)
  have hi : IntervalIntegrable d volume 0 t :=
    intervalIntegrable_const.add ((h.restrict hst.2).integrable hst.1)
  have hir : IntervalIntegrable (line r z) volume 0 T := hnz.add hkz
  have hi' := hir.mono_set (show uIcc 0 t ⊆ uIcc 0 T by
    rw [uIcc_of_le hst.1, uIcc_of_le hT]; exact Icc_subset_Icc_right hst.2)
  obtain ⟨hiu,hu⟩ := variation_spec (density q x z) hi hi'
  have eq : (fun s => line r z s - d s * u s) =ᵐ[volume.restrict (uIoc 0 t)] rhs m θ S g n z := by
    rw [uIoc_of_le hst.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hst.2) hz,
      ae_restrict_mem measurableSet_Ioo] with s hs hmem
    have heq : line g z s = u s := free_lines h q m x r z ⟨hmem.1.le,hmem.2.le.trans hst.2⟩
    rw [rhs, heq]
    simp only [line, r, d, Pi.add_apply, hs]
  exact ⟨hiu.congr_ae eq, (free_lines h q m x r z hst).trans
    (hu.trans (congrArg (_ + ·) (intervalIntegral.integral_congr_ae_restrict eq)))⟩

end ExactFluid.LinearSource
end
