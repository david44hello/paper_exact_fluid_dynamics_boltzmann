-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearCharacteristics

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Commutation with superposition

We use ordinary scalar integrals at phase points. The time-indexed data
need not be strongly measurable into L∞. The pointwise bound below will be
obtained by clipping the representative of the homogeneous flow.
-/
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem K_average (R : R1 q) (m : Maxwell) {p : ℝ → Velocity → ℝ}
    (hm : Measurable (Function.uncurry p)) (ha : 0 ≤ a)
    (hb : ∀ s w, |p s w| * poly q w ≤ a) :
    ∀ᵐ v : Velocity,
      Integrable (fun s => K m (p s) v) μ ∧
      K m (fun w => ∫ s, p s w ∂μ) v = ∫ s, K m (p s) v ∂μ := by
  let : SFinite uniformSphere := sphere_sfinite
  let d := fun w => a / poly q w
  have hd : Weighted q a d := by
    refine ⟨by unfold d; fun_prop, ae_of_all _ fun w => ?_⟩
    rw [abs_of_nonneg (div_nonneg ha (poly_pos _ _).le), div_mul_cancel₀ _ (poly_pos q w).ne']
  have hb' (s w) : |p s w| ≤ d w := (le_div_iff₀ (poly_pos _ _)).mpr (hb s w)
  have hp (w) : Integrable (fun s => p s w) μ :=
    (integrable_const (d w)).mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun s => hb' s w)
  obtain ⟨_, hM⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  filter_upwards [R.bound hM hd] with v hv
  let l := fun s w => ‖v - w‖ * p s w
  have hl : Integrable (Function.uncurry l) (μ.prod volume) := by
    apply ((hd.loss R.exponent v).comp_snd μ).mono'
    · exact ((measurable_const.sub measurable_snd).norm.mul hm).aestronglyMeasurable
    · filter_upwards with u
      simp only [l, Function.uncurry, Real.norm_eq_abs, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_left (hb' _ _) (norm_nonneg _)
  have he : collisionRate (fun w => ∫ s, p s w ∂μ) v =
      ∫ s, collisionRate (p s) v ∂μ := by
    unfold collisionRate
    rw [integral_integral_swap hl]
    simp only [l, integral_const_mul]
  let k := fun w s => kernel m.value (p s) v w
  have dom (s w σ) : ‖k w s σ‖ ≤ kernel m.value d v w σ := by
    simp only [k, kernel, Real.norm_eq_abs, abs_mul, abs_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (m.value_pos _), abs_of_pos (m.value_pos _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb' _ _) (m.value_pos _).le)
      (mul_le_mul_of_nonneg_right (hb' _ _) (m.value_pos _).le)
  have hkm {α : Type} [MeasurableSpace α] (w : α → Velocity) (s : α → ℝ)
      (σ : α → Direction) (hw : Measurable w) (hs : Measurable s) (hσ : Measurable σ) :
      Measurable (fun u => k (w u) (s u) (σ u)) := by
    have hh (b : α → Velocity) (hb : Measurable b) : Measurable (fun u => p (s u) (b u)) :=
      hm.comp (hs.prodMk hb)
    unfold k kernel
    apply Measurable.mul (by fun_prop)
    apply Measurable.add
    · exact Measurable.mul (by fun_prop) (hh _ (by fun_prop))
    · exact Measurable.mul (hh _ (by fun_prop)) (by fun_prop)
  let j := fun s => angular m.value (p s) v
  have hj : Integrable (Function.uncurry j) (μ.prod volume) := by
    apply (hv.1.outer.comp_snd μ).mono'
    · exact (integral_meas (hkm _ _ _ measurable_fst.snd measurable_fst.fst
        measurable_snd)).aestronglyMeasurable
    · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hv.1.inner] with u hu
      exact norm_integral_le_of_norm_le hu (ae_of_all _ (dom _ _))
  have hg : gain m.value (fun w => ∫ s, p s w ∂μ) v = ∫ s, gain m.value (p s) v ∂μ := by
    change 1/2 * (∫ w, angular m.value (fun u => ∫ s, p s u ∂μ) v w) =
      ∫ s, 1/2 * (∫ w, j s w) ∂μ
    rw [integral_const_mul, integral_integral_swap hj]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv.1.inner] with w hw
    have hi : Integrable (Function.uncurry (k w)) (μ.prod uniformSphere) :=
      (hw.comp_snd μ).mono'
        (hkm (fun _ => w) _ _ measurable_const measurable_fst measurable_snd).aestronglyMeasurable
        (ae_of_all _ fun _ => dom _ _ _)
    change _ = ∫ s, ∫ σ, k w s σ ∂uniformSphere ∂μ
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [k, kernel, integral_const_mul]
    rw [integral_add ((hp _).const_mul _) ((hp _).mul_const _),
      integral_const_mul, integral_mul_const]
  have hi : Integrable (fun s => 2 * gain m.value (p s) v) μ :=
    (hj.integral_prod_left.const_mul (1/2 : ℝ)).const_mul _
  have hi' : Integrable (fun s => m.value v * collisionRate (p s) v) μ :=
    hl.integral_prod_left.const_mul _
  simp only [K_eq]
  refine ⟨hi.sub hi', ?_⟩
  rw [hg, he, integral_sub hi hi', integral_const_mul, integral_const_mul]


variable {θ : ℝ → ℝ} {P : ℝ → Rep}

def average (μ : Measure ℝ) (P : ℝ → Rep) : Rep := fun u => ∫ s, P s u ∂μ

theorem avg_meas (hP : Measurable (Function.uncurry P)) : Measurable (average μ P) :=
  integral_meas (hP.comp measurable_swap)

theorem kernel_joint (m : Maxwell) (hP : Measurable (Function.uncurry P)) :
    Measurable (Function.uncurry (fun s => applyK m univ (P s))) := by
  let : SFinite uniformSphere := sphere_sfinite
  let f := fun u : ℝ × ℝ × Phase => fun w => P u.1 (u.2.1,u.2.2.1,w)
  have hf {α : Type} [MeasurableSpace α] (u : α → ℝ × ℝ × Phase) (w : α → Velocity)
      (hu : Measurable u) (hw : Measurable w) : Measurable (fun a => f (u a) (w a)) :=
    hP.comp (hu.fst.prodMk (hu.snd.fst.prodMk (hu.snd.snd.fst.prodMk hw)))
  have hr : Measurable (fun u => collisionRate (f u) u.2.2.2) := by
    unfold collisionRate
    apply integral_meas
    unfold Function.uncurry
    exact (measurable_fst.snd.snd.snd.sub measurable_snd).norm.mul
      (hf _ _ measurable_fst measurable_snd)
  have hg : Measurable (fun u => gain m.value (f u) u.2.2.2) := by
    unfold gain
    apply Measurable.const_mul
    apply integral_meas
    unfold Function.uncurry
    apply integral_meas
    unfold Function.uncurry
    apply Measurable.mul (by fun_prop)
    apply Measurable.add
    · exact Measurable.mul (by fun_prop) (hf _ _ measurable_fst.fst (by fun_prop))
    · exact Measurable.mul (hf _ _ measurable_fst.fst (by fun_prop)) (by fun_prop)
  unfold Function.uncurry applyK
  simp only [indicator_of_mem (mem_univ _), K_eq]
  exact (hg.const_mul 2).sub (((measurable_maxwell m).comp measurable_snd.snd.snd).mul hr)

theorem applyK_average (R : R1 q) (m : Maxwell)
    (hP : Measurable (Function.uncurry P)) (ha : 0 ≤ a)
    (hb : ∀ s t (z : Phase), |P s (t,z)| * poly q z.2 ≤ a) :
    EqAt T (applyK m univ (average μ P)) (average μ (fun s => applyK m univ (P s))) := by
  intro t ht
  have hm := applyK_meas m MeasurableSet.univ (avg_meas (μ := μ) hP)
  have hm' := avg_meas (μ := μ) (kernel_joint m hP)
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    applyK m univ (average μ P) (t,z) = average μ (fun s => applyK m univ (P s)) (t,z))
    (measurableSet_eq_fun (hm.comp (measurable_const.prodMk measurable_id))
      (hm'.comp (measurable_const.prodMk measurable_id)))).mpr
  filter_upwards with x
  have hm'' : Measurable (Function.uncurry (fun s w => P s (t,x,w))) :=
    hP.comp (measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  filter_upwards [K_average (μ := μ) R m hm'' ha (fun s w => hb s t (x,w))] with v hv
  simp only [applyK, indicator_of_mem (mem_univ _), average]
  exact hv.2

theorem fiber_meas {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {ν : Measure γ} [SFinite ν] {p : α → γ → Prop}
    (hp : MeasurableSet {u : α × γ | p u.1 u.2}) :
    MeasurableSet {x | ∀ᵐ y ∂ν, p x y} := by
  simp only [ae_iff]
  exact measurableSet_eq_fun (measurable_measure_prodMk_left hp.compl) measurable_const

theorem D_average (h : Damping T θ) (hP : Measurable (Function.uncurry P))
    (hb : ∀ᵐ u ∂μ, Force q m β T (P u) a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, Integrable (fun u => D m θ (P u) (t,z)) μ ∧
      D m θ (average μ P) (t,z) = ∫ u, D m θ (P u) (t,z) ∂μ := by
  let j := fun u z => kernelTime m θ t (P u) z
  have hm : Measurable (fun p : (ℝ × Phase) × ℝ => j p.1.1 p.1.2 p.2) := by
    unfold j kernelTime line
    apply Measurable.mul
    · exact ((damp_meas h.meas).comp (measurable_const.prodMk measurable_snd)).mul
        (by unfold weight; fun_prop)
    · exact hP.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk
        (flow_meas.comp (measurable_snd.prodMk measurable_fst.snd))))
  have hmaj : ∀ᵐ z, ∀ᵐ u ∂μ, ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖j u z s‖ ≤ major q m β T t a z s := by
    apply (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure Phase)) (p := fun u z => ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖j u z s‖ ≤ major q m β T t a z s)
      (fiber_meas (α := ℝ × Phase) (ν := volume.restrict (Ioo 0 t)) (p := fun p s => ‖j p.1 p.2 s‖ ≤ major q m β T t a p.2 s)
        (measurableSet_le hm.norm (by unfold major weight; fun_prop)))).mp
    exact hb.mono fun _ hu => hu.majorize h ht.2
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae hmaj] with z hz
  let y := SlowGas.flow (-t) z
  have hm' : Measurable (Function.uncurry (fun u => j u y)) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hi : Integrable (Function.uncurry (fun u => j u y))
      (μ.prod (volume.restrict (Ioo 0 t))) := by
    apply ((major_int q m β T t a y).comp_snd μ).mono' hm'.aestronglyMeasurable
    exact (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => ‖j p.1 y p.2‖ ≤ major q m β T t a y p.2)
      (measurableSet_le hm'.norm (by unfold major weight; fun_prop))).mpr hz
  refine ⟨hi.integral_prod_left, ?_⟩
  change _ = ∫ u, ∫ s in Ioo 0 t, j u y s ∂volume ∂μ
  rw [integral_integral_swap hi]
  simp only [j, y, D, kernelTime, line, average, integral_const_mul]


def window (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)
instance finiteWindowMeasure (T : ℝ) : IsFiniteMeasure (window T) := by
  unfold window
  infer_instance

def kick (m : Maxwell) (θ : ℝ → ℝ) (n : Rep) (s : ℝ) : Rep := fun u =>
  (Ioo 0 u.1).indicator (kernelTime m θ u.1 n (SlowGas.flow (-u.1) u.2)) s

theorem kick_average {n : Rep} (h : Damping T θ) (hn : Force q m β T n a)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, Integrable (fun s => kick m θ n s (t,z)) (window T) ∧
      D m θ n (t,z) = ∫ s, kick m θ n s (t,z) ∂window T := by
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae (hn.integrable h ht.2)] with z hz
  have e : (window T).restrict (Ioo 0 t) = volume.restrict (Ioo 0 t) := by
    rw [window, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right ht.2)]
  unfold D kick
  constructor
  · rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, e]
    exact hz
  · rw [integral_indicator measurableSet_Ioo, e]

theorem avg_bound (hP : Measurable (Function.uncurry P)) (ha : 0 ≤ a)
    (hb : ∀ s t (z : Phase), |P s (t,z)| * poly q z.2 ≤ a) :
    Bound q 0 T (average μ P) (μ.real univ * a) := by
  refine ⟨avg_meas hP, mul_nonneg measureReal_nonneg ha, fun t ht => ?_⟩
  filter_upwards with z
  simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul, average]
  rw [← abs_of_pos (poly_pos q z.2), ← abs_mul, ← integral_mul_const, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const a) ?_).trans_eq ?_
  · filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)]
    exact hb s t z
  · rw [integral_const, smul_eq_mul]

theorem step_average (H : Control q m univ β η) (h : Damping T θ)
    (hP : Measurable (Function.uncurry P)) (ha : 0 ≤ a)
    (hb : ∀ s t (z : Phase), |P s (t,z)| * poly q z.2 ≤ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, Integrable (fun s => step m θ univ (P s) (t,z)) μ ∧
      step m θ univ (average μ P) (t,z) = ∫ s, step m θ univ (P s) (t,z) ∂μ := by
  have hF (s : ℝ) : Bound q 0 T (P s) a := by
    refine ⟨hP.comp (measurable_const.prodMk measurable_id), ha, fun u hu => ?_⟩
    filter_upwards with z
    simpa only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] using hb s u z
  have he := D_congr (m := m) (θ := θ) (T := T) (applyK_average (μ := μ) H.R m hP ha hb)
    (applyK_meas m MeasurableSet.univ (avg_meas hP)) (avg_meas (kernel_joint m hP))
  filter_upwards [he t ht, D_average (μ := μ) h (kernel_joint m hP)
    (ae_of_all _ fun s => H.force ((hF s).reweight β)) ht] with z hz hw
  exact ⟨hw.1, hz.trans hw.2⟩


theorem D_joint (m : Maxwell) (h : Measurable θ)
    (hP : Measurable (Function.uncurry P)) :
    Measurable (Function.uncurry (fun s => D m θ (P s))) := by
  unfold Function.uncurry D
  simp_rw [← integral_indicator measurableSet_Ioo]
  apply integral_meas
  unfold Function.uncurry
  simp only [indicator, mem_Ioo]
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd.fst)
  · unfold kernelTime line weight
    apply Measurable.mul
    · apply Measurable.mul
      · exact (damp_meas h).comp (measurable_fst.snd.fst.prodMk measurable_snd)
      · unfold SlowGas.flow
        fun_prop
    · exact hP.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk
        (flow_meas.comp (measurable_snd.prodMk
          (flow_meas.comp (measurable_fst.snd.fst.neg.prodMk measurable_fst.snd.snd))))))
  · exact measurable_const

theorem kick_joint (m : Maxwell) (h : Measurable θ) {n : Rep} (hn : Measurable n) :
    Measurable (Function.uncurry (kick m θ n)) := by
  unfold Function.uncurry kick
  simp only [indicator, mem_Ioo]
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd.fst)
  · unfold kernelTime line weight
    apply Measurable.mul
    · apply Measurable.mul
      · exact (damp_meas h).comp (measurable_snd.fst.prodMk measurable_fst)
      · unfold SlowGas.flow
        fun_prop
    · exact hn.comp (measurable_fst.prodMk (flow_meas.comp (measurable_fst.prodMk
        (flow_meas.comp (measurable_snd.fst.neg.prodMk measurable_snd.snd)))))
  · exact measurable_const

/-- Integrate single impulses to obtain the zero-datum solution. -/
theorem superposition {n : Rep} (H : Control q m univ β η) (h : Damping T θ)
    (hn : Star q m T n b) (hP : Measurable (Function.uncurry P)) (ha : 0 ≤ a)
    (hb : ∀ s t (z : Phase), |P s (t,z)| * poly q z.2 ≤ a)
    (he : ∀ s ∈ Ioo 0 T, EqAt T (P s) (kick m θ n s + step m θ univ (P s))) :
    Mild q m T θ univ 0 n (average (window T) P) := by
  refine ⟨⟨_, avg_bound hP ha hb⟩, fun t ht => ?_⟩
  have hm : Measurable (Function.uncurry (fun s => step m θ univ (P s))) :=
    D_joint m h.meas (kernel_joint m hP)
  have hm' : Measurable (fun u : ℝ × Phase => (u.1,t,u.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hx : ∀ᵐ z, ∀ᵐ s ∂window T, P s (t,z) =
      kick m θ n s (t,z) + step m θ univ (P s) (t,z) := by
    apply (Measure.ae_ae_comm (p := fun s z => P s (t,z) =
      kick m θ n s (t,z) + step m θ univ (P s) (t,z))
      (measurableSet_eq_fun (hP.comp hm')
        (((kick_joint m h.meas hn.meas).add hm).comp hm'))).mp
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => he s hs t ht)
  filter_upwards [hx, kick_average h ((hn.budget β).force H) ht,
    step_average (μ := window T) H h hP ha hb ht, (flow_preserves (-t)).quasiMeasurePreserving.ae
      (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Phase)))] with z hz hk hd h0
  have hi : initial q m θ 0 (t,z) = 0 := by
    simp only [initial, density, h0, Pi.zero_apply, zero_div, mul_zero]
  simp only [free, Pi.add_apply, hi, zero_add, hk.2, hd.2]
  exact (integral_congr_ae hz).trans (integral_add hk.1 hd.1)

end ExactFluid.LinearSource
end
