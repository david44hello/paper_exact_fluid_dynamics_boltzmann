-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearCollision

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Free transport with a starred source -/

abbrev Rep := ℝ × Phase → ℝ
variable {θ : ℝ → ℝ} {f g n : Rep}

structure Damping (T : ℝ) (θ : ℝ → ℝ) : Prop where
  meas : Measurable θ
  nn : ∀ s ∈ Icc 0 T, 0 ≤ θ s
  bounded : ∃ M, ∀ s ∈ Icc 0 T, θ s ≤ M

def damp (θ : ℝ → ℝ) (t s : ℝ) := Real.exp (-(∫ r in Ioc s t, θ r))

theorem Damping.le_one (h : Damping T θ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) :
    damp θ t s ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact neg_nonpos.mpr (setIntegral_nonneg measurableSet_Ioc
    fun r hr => h.nn r ⟨hs.trans hr.1.le, hr.2.trans ht⟩)

@[fun_prop] theorem damp_meas (h : Measurable θ) :
    Measurable (fun u : ℝ × ℝ => damp θ u.1 u.2) := by
  unfold damp
  apply Measurable.exp
  apply Measurable.neg
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply integral_meas
  unfold Function.uncurry
  simp only [indicator, mem_Ioc]
  exact Measurable.ite ((measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)) (h.comp measurable_snd) measurable_const

def EqAt (T : ℝ) (f g : Rep) := ∀ t ∈ Icc 0 T, ∀ᵐ z, f (t,z) = g (t,z)

def Lim (T : ℝ) (F : ℕ → Rep) (f : Rep) :=
  ∀ t ∈ Icc 0 T, ∀ᵐ z, Tendsto (fun j => F j (t,z)) atTop (𝓝 (f (t,z)))

/-- A time-weighted bound for physical, unweighted representatives. -/
structure Bound (q β T : ℝ) (f : Rep) (a : ℝ) : Prop where
  meas : Measurable f
  nn : 0 ≤ a
  le : ∀ s ∈ Icc 0 T, ∀ᵐ z : Phase, weight β T s * (|f (s,z)| * poly q z.2) ≤ a

/-- The forcing norm deliberately ignores both endpoints. -/
structure Force (q : ℝ) (m : Maxwell) (β T : ℝ) (n : Rep) (a : ℝ) : Prop where
  meas : Measurable n
  nn : 0 ≤ a
  le : ∀ s ∈ Ioo 0 T, ∀ᵐ z : Phase,
    weight β T s * (|n (s,z)| * poly q z.2) ≤ (nu m z.2 - β) * a

def line (n : Rep) (z : Phase) (s : ℝ) := n (s, SlowGas.flow s z)

@[fun_prop] theorem flow_meas : Measurable (fun u : ℝ × Phase => SlowGas.flow u.1 u.2) := by
  unfold SlowGas.flow travel
  fun_prop

theorem on_lines {P : ℝ → Phase → Prop}
    (hp : MeasurableSet {u : ℝ × Phase | P u.1 u.2}) {t : ℝ}
    (h : ∀ s ∈ Ioo 0 t, ∀ᵐ z, P s z) :
    ∀ᵐ z, ∀ᵐ s ∂volume.restrict (Ioo 0 t), P s (SlowGas.flow s z) := by
  apply (Measure.ae_ae_comm (p := fun s z => P s (SlowGas.flow s z))
    (hp.preimage (measurable_fst.prodMk flow_meas))).mp
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs =>
    (flow_preserves s).quasiMeasurePreserving.ae (h s hs))

def kernelTime (m : Maxwell) (θ : ℝ → ℝ) (t : ℝ) (n : Rep) (z : Phase) (s : ℝ) :=
  damp θ t s * weight (nu m z.2) t s * line n z s

def D (m : Maxwell) (θ : ℝ → ℝ) (n : Rep) : Rep := fun u =>
  ∫ s in Ioo 0 u.1, kernelTime m θ u.1 n (SlowGas.flow (-u.1) u.2) s

theorem kernel_meas (h : Measurable θ) (hn : Measurable n) (t : ℝ) (z : Phase) :
    Measurable (kernelTime m θ t n z) := by
  have hd := (damp_meas h).comp (measurable_const (a := t) |>.prodMk measurable_id)
  unfold kernelTime line weight
  exact (hd.mul (by fun_prop)).mul (hn.comp (measurable_id.prodMk
    (flow_meas.comp (measurable_id.prodMk measurable_const))))

theorem D_meas (h : Measurable θ) (hn : Measurable n) : Measurable (D m θ n) := by
  unfold D
  simp_rw [← integral_indicator measurableSet_Ioo]
  apply integral_meas
  unfold Function.uncurry
  simp only [indicator, mem_Ioo]
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.fst)
  · unfold kernelTime line weight
    apply Measurable.mul
    · apply Measurable.mul
      · exact (damp_meas h).comp (measurable_fst.fst.prodMk measurable_snd)
      · unfold SlowGas.flow
        fun_prop
    · apply hn.comp
      apply Measurable.prodMk measurable_snd
      exact flow_meas.comp (measurable_snd.prodMk
        (flow_meas.comp (measurable_fst.fst.neg.prodMk measurable_fst.snd)))
  · exact measurable_const

theorem Force.lines (hn : Force q m β T n a) {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      weight β T s * (|line n z s| * poly q z.2) ≤ (nu m z.2 - β) * a := by
  apply on_lines (P := fun s z =>
    weight β T s * (|n (s,z)| * poly q z.2) ≤ (nu m z.2 - β) * a)
  · have hw : Measurable (fun p : ℝ × Phase => weight β T p.1) := by unfold weight; fun_prop
    exact measurableSet_le (hw.mul (hn.meas.abs.mul ((measurable_poly q).comp measurable_snd.snd)))
      ((((measurable_nu m).comp measurable_snd.snd).sub_const β).mul_const a)
  · exact fun s hs => hn.le s ⟨hs.1, hs.2.trans_le ht⟩


def major (q : ℝ) (m : Maxwell) (β T t a : ℝ) (z : Phase) (s : ℝ) :=
  weight (nu m z.2 - β) t s * (nu m z.2 - β) * a / (weight β T t * poly q z.2)

theorem major_int (q : ℝ) (m : Maxwell) (β T t a : ℝ) (z : Phase) :
    IntegrableOn (major q m β T t a z) (Ioo 0 t) :=
  (show Continuous (major q m β T t a z) by unfold major weight; fun_prop).integrableOn_Icc.mono_set
    Ioo_subset_Icc_self

theorem Force.majorize (hn : Force q m β T n a) (h : Damping T θ)
    {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖kernelTime m θ t n z s‖ ≤ major q m β T t a z s := by
  filter_upwards [hn.lines ht] with z hz
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with s hs hst
  rw [major, le_div_iff₀ (mul_pos (weight_pos _ _ _) (poly_pos _ _)),
    kernelTime, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (show 0 < damp θ t s from Real.exp_pos _), abs_of_pos (weight_pos _ _ _)]
  calc
    _ = damp θ t s * (weight (nu m z.2 - β) t s *
        (weight β T s * (|line n z s| * poly q z.2))) := by
      rw [← mul_assoc (weight _ t s) (weight β T s), ← weight_shift]
      ring
    _ ≤ weight (nu m z.2 - β) t s * (weight β T s * (|line n z s| * poly q z.2)) :=
      mul_le_of_le_one_left (by have := poly_pos q z.2; unfold weight; positivity)
        (h.le_one hst.1.le ht)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (weight_pos _ _ _).le

theorem Force.integrable (hn : Force q m β T n a) (h : Damping T θ)
    {t : ℝ} (ht : t ≤ T) :
    ∀ᵐ z, IntegrableOn (kernelTime m θ t n z) (Ioo 0 t) := by
  filter_upwards [hn.majorize h ht] with z hz
  exact (major_int q m β T t a z).mono' (kernel_meas h.meas hn.meas t z).aestronglyMeasurable hz

theorem Force.transport (hn : Force q m β T n a) (h : Damping T θ) :
    Bound q β T (D m θ n) a := by
  refine ⟨D_meas h.meas hn.meas, hn.nn, fun t ht => ?_⟩
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae (hn.majorize h ht.2)] with z hz
  let y := SlowGas.flow (-t) z
  have hp := mul_pos (weight_pos β T t) (poly_pos q z.2)
  have hh := norm_integral_le_of_norm_le (major_int q m β T t a y) hz
  unfold major at hh
  rw [integral_div, integral_mul_const, ← integral_Ioc_eq_integral_Ioo (f := fun s => weight (nu m y.2 - β) t s * (nu m y.2 - β)),
    ← intervalIntegral.integral_of_le ht.1, exp_integral, Real.norm_eq_abs] at hh
  rw [← mul_assoc, mul_comm (weight _ _ _), mul_assoc]
  exact (le_div_iff₀ hp).mp (hh.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hn.nn (sub_le_self _ (weight_pos _ _ _).le)) hp.le))

theorem D_sub (h : Damping T θ) (hf : Force q m β T f a) (hg : Force q m β T g b) :
    EqAt T (D m θ (f - g)) (D m θ f - D m θ g) := by
  intro t ht
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae (hf.integrable h ht.2),
    (flow_preserves (-t)).quasiMeasurePreserving.ae (hg.integrable h ht.2)] with z hz hw
  simp only [D, Pi.sub_apply]
  rw [← integral_sub hz hw]
  simp only [kernelTime, line, Pi.sub_apply, mul_sub]

theorem D_congr (h : EqAt T f g) (hf : Measurable f) (hg : Measurable g) :
    EqAt T (D m θ f) (D m θ g) := by
  intro t ht
  have he := on_lines (P := fun s z => f (s,z) = g (s,z)) (measurableSet_eq_fun hf hg)
    (t := t) (fun s hs => h s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae he] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with s hs
  simp only [kernelTime, line, hs]

theorem D_limit (h : Damping T θ) {F : ℕ → Rep}
    (hf : ∀ i, Force q m β T (F i) a) (hg : Measurable g) (he : Lim T F g) :
    Lim T (fun i => D m θ (F i)) (D m θ g) := by
  intro t ht
  have hl := on_lines (P := fun s z => Tendsto (fun i => F i (s,z)) atTop (𝓝 (g (s,z))))
    (measurableSet_tendsto_fun (fun i => (hf i).meas) hg) (t := t)
    (fun s hs => he s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae hl,
    (flow_preserves (-t)).quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun i => (hf i).majorize h ht.2)] with z hz hmaj
  refine tendsto_integral_of_dominated_convergence _ ?_
    (major_int q m β T t a (SlowGas.flow (-t) z)) hmaj ?_
  · exact fun i => (kernel_meas h.meas (hf i).meas t _).aestronglyMeasurable
  · filter_upwards [hz] with s hs
    exact tendsto_const_nhds.mul hs


theorem D_add (h : Damping T θ) (hf : Force q m β T f a) (hg : Force q m β T g b) :
    EqAt T (D m θ (f + g)) (D m θ f + D m θ g) := by
  intro t ht
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae (hf.integrable h ht.2),
    (flow_preserves (-t)).quasiMeasurePreserving.ae (hg.integrable h ht.2)] with z hz hw
  simp only [D, Pi.add_apply]
  rw [← integral_add hz hw]
  simp only [kernelTime, line, Pi.add_apply, mul_add]

theorem Bound.mono (hf : Bound q β T f a) (hab : a ≤ b) : Bound q β T f b :=
  ⟨hf.meas, hf.nn.trans hab, fun s hs => (hf.le s hs).mono fun _ h => h.trans hab⟩

theorem Bound.add (hf : Bound q β T f a) (hg : Bound q β T g b) : Bound q β T (f+g) (a+b) := by
  refine ⟨hf.meas.add hg.meas, add_nonneg hf.nn hg.nn, fun s hs => ?_⟩
  filter_upwards [hf.le s hs, hg.le s hs] with z hz hw
  apply le_trans _ (add_le_add hz hw)
  rw [← mul_add, ← add_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos _ _).le) (weight_pos _ _ _).le

theorem Bound.sub (hf : Bound q β T f a) (hg : Bound q β T g b) : Bound q β T (f-g) (a+b) := by
  refine ⟨hf.meas.sub hg.meas, add_nonneg hf.nn hg.nn, fun s hs => ?_⟩
  filter_upwards [hf.le s hs, hg.le s hs] with z hz hw
  apply le_trans _ (add_le_add hz hw)
  rw [← mul_add, ← add_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_sub _ _) (poly_pos _ _).le) (weight_pos _ _ _).le

theorem Bound.congr (hf : Bound q β T f a) (hg : Measurable g) (he : EqAt T f g) :
    Bound q β T g a := by
  refine ⟨hg, hf.nn, fun s hs => ?_⟩
  filter_upwards [he s hs, hf.le s hs] with z hz hb
  rwa [← hz]

theorem Bound.reweight (hf : Bound q β T f a) (l : ℝ) :
    Bound q l T f (Real.exp (|β - l| * T) * a) := by
  refine ⟨hf.meas, mul_nonneg (Real.exp_pos _).le hf.nn, fun s hs => ?_⟩
  filter_upwards [hf.le s hs] with z hz
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)
  rw [← mul_assoc (Real.exp _) (weight β T s)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (poly_pos _ _).le)
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (β-l)) (sub_nonneg.mpr hs.2),
    mul_nonneg (abs_nonneg (β-l)) hs.1]

theorem Bound.zero (q β T : ℝ) : Bound q β T 0 0 :=
  ⟨measurable_const, le_rfl, fun _ _ => ae_of_all _ fun _ => by simp⟩

theorem Bound.slice (hf : Bound q β T f a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x : Box, Weighted q (a / weight β T t) (fun w => f (t,x,w)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (hf.le t ht)] with x hx
  refine ⟨hf.meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)), ?_⟩
  filter_upwards [hx] with w hw
  exact (le_div_iff₀' (weight_pos _ _ _)).mpr hw

end ExactFluid.LinearSource
end
