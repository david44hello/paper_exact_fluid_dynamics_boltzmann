-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearAverage
public import ExactFluid.Spectrum

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Delayed homogeneous orbits -/

variable {θ : ℝ → ℝ} {n f : Rep} {x : Gas} {s t : ℝ}

theorem damp_chain (h : Damping T θ) {r : ℝ}
    (hs : 0 ≤ s) (hr : s ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    damp θ t r * damp θ r s = damp θ t s := by
  have hi := h.integrable (hs.trans (hr.trans (hrt.trans ht)))
  have hi' {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ T) :
      IntervalIntegrable θ volume u v := by
    apply hi.mono_set
    rw [uIcc_of_le huv, uIcc_of_le (hu.trans (huv.trans hv))]
    exact Icc_subset_Icc hu hv
  unfold damp
  rw [← Real.exp_add, ← intervalIntegral.integral_of_le hrt, ← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_of_le (hr.trans hrt), add_comm, ← neg_add,
    intervalIntegral.integral_add_adjacent_intervals (hi' hs hr (hrt.trans ht))
      (hi' (hs.trans hr) hrt ht)]

theorem K_mul (m : Maxwell) (c : ℝ) (g : Velocity → ℝ) (v : Velocity) :
    K m (fun w => c * g w) v = c * K m g v := by
  change K m (c • g) v = _
  rw [K, K, collision_symm, collision_smul_left, collision_symm g, Pi.smul_apply, smul_eq_mul]
  ring

def delay (θ : ℝ → ℝ) (s : ℝ) (f : Rep) : Rep := fun u =>
  if s < u.1 then damp θ u.1 s * f (u.1-s,u.2) else 0

theorem Bound.delay_bound (hf : Bound q 0 T f a) (h : Damping T θ) (hs : 0 ≤ s) :
    Bound q 0 T (delay θ s f) a := by
  refine ⟨?_, hf.nn, fun t ht => ?_⟩
  · unfold delay
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (((damp_meas h.meas).comp (measurable_fst.prodMk measurable_const)).mul
        (hf.meas.comp ((measurable_fst.sub_const s).prodMk measurable_snd))) measurable_const
  by_cases hst : s < t
  · filter_upwards [hf.le (t-s) ⟨sub_nonneg.mpr hst.le, (sub_le_self _ hs).trans ht.2⟩] with z hz
    simp only [delay, hst, ↓reduceIte, weight, neg_zero, zero_mul, Real.exp_zero, one_mul,
      abs_mul, abs_of_pos (show 0 < damp θ t s from Real.exp_pos _), mul_assoc] at *
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (poly_pos _ _).le)
      (h.le_one hs ht.2)).trans hz
  · filter_upwards with z
    simpa [delay,hst] using hf.nn

theorem apply_delay (m : Maxwell) (θ : ℝ → ℝ) (s : ℝ) (f : Rep) (u : ℝ × Phase) :
    applyK m univ (delay θ s f) u = delay θ s (applyK m univ f) u := by
  simp only [applyK, indicator_of_mem (mem_univ _), delay]
  by_cases hs : s < u.1
  · simp only [hs, ↓reduceIte, K_mul]
  · simp [hs, K, collision, gain, collisionRate]

theorem step_delay (h : Damping T θ) (m : Maxwell) (f : Rep)
    (hs : 0 ≤ s) (ht : t ∈ Icc 0 T) (z : Phase) :
    step m θ univ (delay θ s f) (t,z) = delay θ s (step m 0 univ f) (t,z) := by
  by_cases hst : s < t
  · let g := fun r => kernelTime m 0 (t-s) (applyK m univ f) (SlowGas.flow (-(t-s)) z) r
    have hshift : (∫ r in Ioo s t, g (r-s)) = ∫ r in Ioo 0 (t-s), g r := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le,
        intervalIntegral.integral_comp_sub_right, sub_self,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le), integral_Ioc_eq_integral_Ioo]
    have he : (∫ r in Ioo 0 t, kernelTime m θ t (applyK m univ (delay θ s f))
        (SlowGas.flow (-t) z) r) = ∫ r in Ioo s t, damp θ t s * g (r-s) := by
      rw [← show Ioo s t ∩ Ioo 0 t = Ioo s t from inter_eq_left.mpr (Ioo_subset_Ioo_left hs),
        ← Measure.restrict_restrict measurableSet_Ioo, ← integral_indicator (s := Ioo s t) measurableSet_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      by_cases hsr : s < r
      · have hy : SlowGas.flow (r-s) (SlowGas.flow (-(t-s)) z) =
            SlowGas.flow r (SlowGas.flow (-t) z) := by
          simp only [SlowGas.flow, travel_time, show -(t-s)+(r-s) = -t+r by ring]
        rw [indicator_of_mem (show r ∈ Ioo s t from ⟨hsr,hr.2⟩)]
        simp only [g,kernelTime,line, apply_delay, delay, hsr, ↓reduceIte, hy,
          show damp 0 (t-s) (r-s) = 1 by simp [damp], one_mul]
        have hw : weight (nu m z.2) (t-s) (r-s) = weight (nu m z.2) t r := by
          simp [weight]
        simp only [SlowGas.flow, travel_time] at *
        rw [hw, ← damp_chain h hs hsr.le hr.2.le ht.2]
        ring
      · rw [indicator_of_notMem (show r ∉ Ioo s t from fun h => hsr h.1)]
        simp [kernelTime, line, apply_delay, delay, hsr]
    rw [integral_const_mul, hshift] at he
    simp only [delay, hst, ↓reduceIte]
    exact he
  · simp only [delay, hst, ↓reduceIte]
    unfold step D
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    simp [kernelTime, line, apply_delay, delay, not_lt.mpr (hr.2.le.trans (le_of_not_gt hst))]


theorem delayed_equation (h : Damping T θ) (hs : s ∈ Ioo 0 T)
    (he : Mild q m T 0 univ x 0 f)
    (hn : ∀ᵐ z, n (s,z) = density q x z) :
    EqAt T (delay θ s f) (kick m θ n s + step m θ univ (delay θ s f)) := by
  intro t ht
  by_cases hst : s < t
  · filter_upwards [he.2 (t-s) ⟨sub_nonneg.mpr hst.le,(sub_le_self _ hs.1.le).trans ht.2⟩,
      (flow_preserves (-(t-s))).quasiMeasurePreserving.ae hn] with z hz hw
    have hy : SlowGas.flow s (SlowGas.flow (-t) z) = SlowGas.flow (-(t-s)) z := by
      simp [SlowGas.flow, travel_time, show -t+s = -(t-s) by ring]
    have hzero : D m 0 0 (t-s,z) = 0 := by simp [D, kernelTime, line]
    rw [Pi.add_apply, step_delay h m f hs.1.le ht]
    simp only [delay, hst, ↓reduceIte, hz, Pi.add_apply, free, initial, hzero,
      show damp 0 (t-s) 0 = 1 by simp [damp], kick, indicator_of_mem (show s ∈ Ioo 0 t from
        ⟨hs.1,hst⟩), kernelTime, line, hy, hw]
    simp [weight, SlowGas.flow, mul_add, mul_assoc]
  · filter_upwards with z
    rw [Pi.add_apply, step_delay h m f hs.1.le ht]
    simp [delay, hst, kick]

theorem kick_bound (h : Damping T θ) (hn : Bound q 0 T n a) (m : Maxwell)
    (hs : s ∈ Ioo 0 T) : Bound q 0 T (kick m θ n s) a := by
  refine ⟨(kick_joint m h.meas hn.meas).comp (measurable_const.prodMk measurable_id),
    hn.nn, fun t ht => ?_⟩
  by_cases hst : s ∈ Ioo 0 t
  · filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae
      ((flow_preserves s).quasiMeasurePreserving.ae (hn.le s ⟨hs.1.le,hs.2.le⟩))] with z hz
    have hl : damp θ t s * weight (nu m z.2) t s ≤ 1 :=
      (mul_le_of_le_one_left (weight_pos _ _ _).le (h.le_one hs.1.le ht.2)).trans
        (weight_le_one ((frequency m).nu_pos _).le hst.2.le)
    simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hz
    rw [kick, indicator_of_mem hst, show weight 0 T t = 1 by simp [weight], one_mul,
      kernelTime, abs_mul, abs_of_nonneg (mul_nonneg (show 0 ≤ damp θ t s from
        (Real.exp_pos _).le) (weight_pos _ _ _).le), mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (poly_pos _ _).le) hl).trans hz
  · filter_upwards with z
    simpa [kick,hst] using hn.nn

def impulse (m : Maxwell) (θ : ℝ → ℝ) (n : Rep) (s : ℝ) :=
  series m θ univ (kick m θ n s)

theorem impulse_meas (m : Maxwell) (h : Measurable θ) (hn : Measurable n) :
    Measurable (Function.uncurry (impulse m θ n)) := by
  have hm (j : ℕ) : Measurable (Function.uncurry
      (fun s => term m θ univ (kick m θ n s) j)) := by
    induction j with
    | zero => exact kick_joint m h hn
    | succ j ih => exact D_joint m h (kernel_joint m ih)
  exact Measurable.tsum hm

theorem impulse_spec (H : Control q m univ β η) (h : Damping T θ) (hn : Bound q 0 T n a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioo 0 T,
      Bound q 0 T (impulse m θ n s) M ∧
      EqAt T (impulse m θ n s) (kick m θ n s + step m θ univ (impulse m θ n s)) := by
  let B := Real.exp (|0-β| * T) * a * (1-η)
  have hd : 0 < 1-η := by linarith [H.small]
  have hb : 0 ≤ B := mul_nonneg (mul_nonneg (Real.exp_pos _).le hn.nn) hd.le
  refine ⟨Real.exp (|β-0| * T) * (B / η), mul_nonneg (Real.exp_pos _).le
    (div_nonneg hb H.pos.le), fun s hs => ?_⟩
  have hk : Bound q β T (kick m θ n s) (B / (1-η)) := by
    unfold B
    rw [mul_div_cancel_right₀ _ hd.ne']
    exact (kick_bound h hn m hs).reweight β
  exact ⟨(H.series_bound h hb hk).reweight 0, H.fixed h hb hk⟩


theorem impulse_average (H : Control q m univ β η) (h : Damping T θ)
    (hn : Bound q 0 T n a) :
    Mild q m T θ univ 0 n (average (window T) (impulse m θ n)) := by
  obtain ⟨M,hM,hb⟩ := impulse_spec H h hn
  let P := impulse m θ n
  have hm := impulse_meas m h.meas hn.meas
  let Q : ℝ → Rep := fun s u => if |P s u| * poly q u.2.2 ≤ M then P s u else 0
  have hQ : Measurable (Function.uncurry Q) :=
    Measurable.ite (measurableSet_le (hm.abs.mul ((measurable_poly q).comp
      measurable_snd.snd.snd)) measurable_const) hm measurable_const
  have hQb (s t : ℝ) (z : Phase) : |Q s (t,z)| * poly q z.2 ≤ M := by
    unfold Q
    split
    · assumption
    · simpa using hM
  have he (s) (hs : s ∈ Ioo 0 T) : EqAt T (Q s) (P s) := by
    intro t ht
    filter_upwards [(hb s hs).1.le t ht] with z hz
    simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hz
    exact ite_eq_left hz
  have hq (s) (hs : s ∈ Ioo 0 T) : EqAt T (Q s) (kick m θ n s + step m θ univ (Q s)) := by
    have hu : Measurable (Q s) := hQ.comp (measurable_const.prodMk measurable_id)
    have e := D_congr (θ := θ) (m := m)
      ((hb s hs).1.applyK_congr (m := m) H.R H.set hu (he s hs))
      (applyK_meas m H.set hu) (applyK_meas m H.set (hb s hs).1.meas)
    intro t ht
    filter_upwards [he s hs t ht, (hb s hs).2 t ht, e t ht] with z hz hw hd
    exact hz.trans (hw.trans (congrArg (kick m θ n s (t,z) + ·) hd.symm))
  have hsuper := superposition H h (Star.of_bound hn m) hQ hM hQb hq
  have ha : EqAt T (average (window T) Q) (average (window T) P) := by
    intro t ht
    have hl : ∀ᵐ z, ∀ᵐ s ∂window T, Q s (t,z) = P s (t,z) := by
      have h' : Measurable (fun p : ℝ × Phase => (p.1,t,p.2)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      apply (Measure.ae_ae_comm (p := fun s z => Q s (t,z) = P s (t,z))
        (measurableSet_eq_fun (hQ.comp h') (hm.comp h'))).mp
      exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => he s hs t ht)
    exact hl.mono fun _ hz => integral_congr_ae hz
  obtain ⟨⟨d,hd⟩,ed⟩ := hsuper
  have hf := hd.congr (avg_meas hm) ha
  have e := D_congr (θ := θ) (m := m) (hf.applyK_congr (m := m) H.R H.set hd.meas ha)
    (applyK_meas m H.set hd.meas) (applyK_meas m H.set hf.meas)
  refine ⟨⟨d,hf⟩, fun t ht => ?_⟩
  filter_upwards [ha t ht, ed t ht, e t ht] with z hz hw he'
  exact hz.symm.trans (hw.trans (congrArg (free q m θ 0 n (t,z) + ·) he'))

theorem impulse_zero (m : Maxwell) (θ : ℝ → ℝ) (n : Rep) (hst : t ≤ s) (z : Phase) :
    impulse m θ n s (t,z) = 0 := by
  have hz (j : ℕ) : ∀ r ≤ s, ∀ y : Phase, term m θ univ (kick m θ n s) j (r,y) = 0 := by
    induction j with
    | zero =>
      intro r hr y
      simp [term, kick, not_lt.mpr hr]
    | succ j ih =>
      intro r hr y
      rw [term]
      unfold step D
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro u hu
      have hu' : u ≤ s := hu.2.le.trans hr
      simp [kernelTime, line, applyK, ih u hu', K, collision, gain, collisionRate]
  have he (j) := hz j t hst z
  simp [impulse, series, he]


/-- The response uses a jointly measurable representative, zero before the
time of the impulse. Divide out the scalar damping for the S formula. -/
def orbitRep (m : Maxwell) (θ : ℝ → ℝ) (n : Rep) (p : ℝ × ℝ × Phase) :=
  impulse m θ n p.1 p.2 / damp θ p.2.1 p.1

theorem orbitRep_meas (m : Maxwell) (h : Measurable θ) (hn : Measurable n) :
    Measurable (orbitRep m θ n) :=
  (impulse_meas m h hn).div ((damp_meas h).comp (measurable_snd.fst.prodMk measurable_fst))

theorem response_formula (H : Control q m univ β η) (h : Damping T θ)
    (hn : Bound q 0 T n a) (hf : Mild q m T θ univ 0 n f)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, f (t,z) = ∫ s in (0:ℝ)..t, damp θ t s * orbitRep m θ n (s,t,z) := by
  filter_upwards [hf.unique (impulse_average H h hn) H h t ht] with z hz
  rw [hz, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have he : (window T).restrict (Ioo 0 t) = volume.restrict (Ioo 0 t) := by
    rw [window, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2)]
  rw [← he, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ u ∂window T, u ∈ Ioo 0 T from ae_restrict_mem measurableSet_Ioo] with u hu
  by_cases hus : u < t
  · rw [indicator_of_mem (show u ∈ Ioo 0 t from ⟨hu.1,hus⟩)]
    simp only [orbitRep, mul_div_cancel₀ _ (show damp θ t u ≠ 0 from (Real.exp_pos _).ne')]
  · rw [indicator_of_notMem (show u ∉ Ioo 0 t from fun h => hus h.2)]
    exact impulse_zero m θ n (le_of_not_gt hus) z

theorem orbitRep_eq (H : Control q m univ β η) (h : Damping T θ)
    (hn : Bound q 0 T n a) (hs : s ∈ Ioo 0 t) (ht : t ≤ T)
    (he : Mild q m T 0 univ x 0 f) (hx : ∀ᵐ z, n (s,z) = density q x z) :
    ∀ᵐ z, orbitRep m θ n (s,t,z) = f (t-s,z) := by
  obtain ⟨_,_,hb⟩ := impulse_spec H h hn
  obtain ⟨_,hf⟩ := he.1
  have hu := hb s ⟨hs.1,hs.2.trans_le ht⟩
  have heq := H.unique h (hu.1.reweight β) ((hf.delay_bound h hs.1.le).reweight β)
    hu.2 (delayed_equation h ⟨hs.1,hs.2.trans_le ht⟩ he hx)
  filter_upwards [heq t ⟨(hs.1.trans hs.2).le,ht⟩] with z hz
  simp only [orbitRep, hz, delay, hs.2, ↓reduceIte]
  exact mul_div_cancel_left₀ _ (show damp θ t s ≠ 0 from (Real.exp_pos _).ne')

end ExactFluid.LinearSource
end
