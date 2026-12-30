-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingLinear

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Free torus transport on an exponentially weighted half-line. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


open MemoryPDE (primitive primitive_spec damped_scalar)
open Memory (weight weight_pos)
variable {m : Maxwell} {q d B C : ℝ} {N D u v : Orbit} {x y : Gas}
  {f n k : Representative}

theorem weight_eq_exp (d s : ℝ) : weight (-d) 0 s = Real.exp (-d*s) := by
  simp [weight]

theorem trace_meas (hn : Measurable (Function.uncurry n)) (z : Phase) :
    Measurable (trace n z) :=
  hn.comp (measurable_id.prodMk
    (measurable_flow.comp (measurable_id.prodMk measurable_const)))

theorem flow_inverse (r : ℝ) (z : Phase) : flow (-r) (flow r z) = z := by
  rw [← flow_add, add_neg_cancel, flow_zero]

/-- The source bound used for a free-flight estimate at negative rate.
B is the norm after division by ν+d instead of ν. -/
def Envelope (m : Maxwell) (q d : ℝ) (N : Orbit) (B : ℝ) : Prop :=
  ∀ t : ℝ≥0, ∀ᵐ z : Phase,
    weight (-d) 0 t * (|Periodic.rhs q m (N t) z| * poly q z.2) ≤ (nu m z.2 + d) * B

theorem source_size (q : ℝ) (m : Maxwell) (x : Gas) (z : Phase) :
    |Periodic.rhs q m x z| * poly q z.2 = nu m z.2 * |x z| := by
  have hv := (MemoryPDE.frequency m).nu_pos z.2
  change |nu m z.2 * (x z / poly q z.2)| * poly q z.2 = _
  rw [abs_mul,abs_of_pos hv,abs_div,abs_of_pos (poly_pos _ _),mul_assoc,
    div_mul_cancel₀ _ (poly_pos _ _).ne']

theorem Envelope.of_bound (m : Maxwell) (q : ℝ) (hd : 0 ≤ d) (h : Bound (-d) N B) :
    Envelope m q d N B := by
  intro t
  filter_upwards [field_ae_le (N t)] with z hz
  rw [source_size,weight_eq_exp,mul_left_comm]
  have hv := (MemoryPDE.frequency m).nu_pos z.2
  have h₁ := (mul_le_mul_of_nonneg_left hz (Real.exp_pos (-d*(t:ℝ))).le).trans (h t)
  exact mul_le_mul (le_add_of_nonneg_right hd) h₁
    (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (add_nonneg hv.le hd)

theorem Envelope.add (h : Envelope m q d N B) (h' : Envelope m q d D C) :
    Envelope m q d (N+D) (B+C) := by
  intro t
  filter_upwards [h t,h' t,Lp.coeFn_add (N t) (D t)] with z hz hw he
  rw [Pi.add_apply,source_size,he,Pi.add_apply,mul_add (nu m z.2 + d)]
  rw [source_size] at hz hw
  refine le_trans ?_ (add_le_add hz hw)
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    ((MemoryPDE.frequency m).nu_pos _).le) (weight_pos _ _ _).le

theorem Envelope.on_lines (h : Envelope m q d N B) (hn : SourceRep q m N n) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Ici (0:ℝ)),
      weight (-d) 0 s * (|trace n z s| * poly q z.2) ≤ (nu m z.2+d)*B := by
  let a : Representative := fun r p => weight (-d) 0 r * (|n r p| * poly q p.2)
  let b : Representative := fun _ p => (nu m p.2+d)*B
  have ha : Measurable (Function.uncurry a) :=
    (show Measurable (weight (-d) 0) by unfold weight; fun_prop).comp measurable_fst |>.mul
      (hn.1.abs.mul ((measurable_poly q).comp measurable_snd.snd))
  have hb : Measurable (Function.uncurry b) :=
    (((measurable_nu m).comp measurable_snd.snd).add_const d).mul_const _
  have he := trace_ae (n := fun s z => min (a s z) (b s z)) (k := a) (ha.min hb) ha (by
    intro t
    filter_upwards [hn.2 t,h t] with z hz hu
    unfold a b
    rw [hz,min_eq_left hu])
  filter_upwards [he] with z hz
  filter_upwards [hz] with r hr
  exact min_eq_left_iff.mp hr

theorem Envelope.integrable (h : Envelope m q d N B) (hn : SourceRep q m N n) :
    ∀ᵐ z : Phase, ∀ t : ℝ≥0, IntervalIntegrable (trace n z) volume 0 t := by
  filter_upwards [h.on_lines hn] with z hz
  intro t
  let j := fun r => ((nu m z.2 + d)*B / weight (-d) 0 r) / poly q z.2
  have hc : Continuous j := by
    unfold j
    exact (continuous_const.div (by unfold weight; fun_prop)
      (fun r => (weight_pos _ _ _).ne')).div_const _
  refine (hc.intervalIntegrable 0 t).mono_fun' (trace_meas hn.1 z).aestronglyMeasurable ?_
  rw [uIoc_of_le t.coe_nonneg]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0:ℝ) t ⊆ Ici 0 from fun _ hr => hr.1.le) hz] with r hr
  exact (le_div_iff₀ (poly_pos q z.2)).mpr ((le_div_iff₀' (weight_pos _ _ _)).mpr hr)

def loss (m : Maxwell) (f : Representative) : Phase → ℝ → ℝ :=
  fun z t => -(nu m z.2 * trace f z t)

def Free (m : Maxwell) (q : ℝ) (x : Gas) (N u : Orbit) : Prop :=
  u 0 = x ∧ ∃ f n, represents q u f ∧ SourceRep q m N n ∧ integrates f (loss m f + trace n)

def freeRep (m : Maxwell) (q : ℝ) (x : Gas) (n : Representative) : Representative :=
  fun t p =>
    let z := flow (-t) p
    let a := nu m p.2
    Real.exp (-a*t) * (density q x z +
      ∫ s, (Ioc (0:ℝ) t).indicator (fun r => Real.exp (a*r) * trace n z r) s)

theorem free_meas (m : Maxwell) (q : ℝ) (x : Gas) (hn : Measurable (Function.uncurry n)) :
    Measurable (Function.uncurry (freeRep m q x n)) := by
  have hf : Measurable (fun a : ℝ × Phase => flow (-a.1) a.2) :=
    measurable_flow.comp (measurable_fst.neg.prodMk measurable_snd)
  unfold Function.uncurry freeRep
  dsimp only
  apply Measurable.mul (by fun_prop)
  apply Measurable.add ((Periodic.measurable_density _ _).comp hf)
  apply MemoryPDE.integral_meas
  unfold Function.uncurry
  simp only [Set.indicator,mem_Ioc]
  apply Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)) _ measurable_const
  apply Measurable.mul (by fun_prop)
  exact hn.comp (measurable_snd.prodMk (measurable_flow.comp
    (measurable_snd.prodMk (hf.comp measurable_fst))))

theorem free_trace (m : Maxwell) (q : ℝ) (x : Gas) (n : Representative) (z : Phase)
    {s : ℝ} (hs : 0 ≤ s) :
    trace (freeRep m q x n) z s = primitive (nu m z.2) (density q x z) (trace n z) s := by
  change freeRep m q x n s (flow s z) = _
  simp only [freeRep,flow_inverse,primitive,intervalIntegral.integral_of_le hs,
    integral_indicator measurableSet_Ioc]
  rfl

theorem free_integrates (m : Maxwell) (q : ℝ) (x : Gas) (n : Representative)
    (hi : ∀ᵐ z : Phase, ∀ t : ℝ≥0, IntervalIntegrable (trace n z) volume 0 t) :
    integrates (freeRep m q x n) (loss m (freeRep m q x n) + trace n) := by
  filter_upwards [hi] with z hz
  intro t
  obtain ⟨hi',he⟩ := primitive_spec (nu m z.2) (density q x z) (hz t)
  have ha : (loss m (freeRep m q x n) + trace n) z =ᵐ[volume.restrict (uIoc 0 (t:ℝ))]
      fun s => -(nu m z.2 * primitive (nu m z.2) (density q x z) (trace n z) s) + trace n z s := by
    rw [uIoc_of_le t.coe_nonneg]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change -(nu m z.2 * trace (freeRep m q x n) z s) + trace n z s = _
    rw [free_trace m q x n z hs.1.le]
  refine ⟨hi'.congr_ae ha.symm,?_⟩
  have h0 : freeRep m q x n 0 z = density q x z := by
    have h := free_trace m q x n z (le_refl (0:ℝ))
    change freeRep m q x n 0 (flow 0 z) = _ at h
    simpa [primitive,flow_zero] using h
  change trace (freeRep m q x n) z t = _
  rw [free_trace _ _ _ _ _ t.coe_nonneg,h0,intervalIntegral.integral_congr_ae_restrict ha]
  exact he

theorem free_bound (hd : ∀ v, -d ≤ nu m v) (hB : 0 ≤ B) (hn : SourceRep q m N n)
    (h : Envelope m q d N B) (h₀ : ∀ᵐ z : Phase, f 0 z = density q x z)
    (hi : integrates f (loss m f + trace n)) (t : ℝ≥0) :
    ∀ᵐ z : Phase, Real.exp (-d*t) * (|f t z| * poly q z.2) ≤ ‖x‖ + B := by
  have hh : ∀ᵐ z : Phase, weight (-d) 0 t * (|trace f z t| * poly q z.2) ≤ ‖x‖ + B := by
    filter_upwards [hi,h.on_lines hn,h₀,field_ae_le x] with z hz he h0 hx
    have hy : ∀ s ∈ uIcc (0:ℝ) (t:ℝ), trace f z s =
        density q x z + ∫ r in (0:ℝ)..s, (loss m f + trace n) z r := by
      rw [uIcc_of_le t.coe_nonneg]
      intro s hs
      rw [← h0]
      exact (hz ⟨s,hs.1⟩).2
    have ha := damped_scalar (T := 0) t.coe_nonneg
      (hd z.2) (poly_pos q z.2).le hB (hz t).1 hy (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0:ℝ) t ⊆ Ici 0 from fun _ hr => hr.1.le) he] with r hr
      change weight _ _ _ * (|(-(nu m z.2 * trace f z r) + trace n z r) +
        nu m z.2 * trace f z r| * _) ≤ _
      rw [neg_add_cancel_comm,sub_neg_eq_add]
      exact hr)
    rw [Memory.weight_self,one_mul] at ha
    refine ha.trans (add_le_add_left ?_ _)
    change |x z / poly q z.2| * poly q z.2 ≤ _
    rw [abs_div,abs_of_pos (poly_pos _ _),div_mul_cancel₀ _ (poly_pos _ _).ne']
    exact hx
  filter_upwards [(flow_preserves (-(t:ℝ))).quasiMeasurePreserving.ae hh] with z hz
  change weight (-d) 0 t * (|f t (flow t (flow (-(t:ℝ)) z))| * poly q z.2) ≤ _ at hz
  rwa [← flow_add,neg_add_cancel,flow_zero,weight_eq_exp] at hz

theorem Free.bound (hf : Free m q x N u) (hd : ∀ v, -d ≤ nu m v) (hB : 0 ≤ B) (h : Envelope m q d N B) :
    Bound (-d) u (‖x‖ + B) := by
  obtain ⟨hx,f,n,hf,hn,hi⟩ := hf
  intro t
  have h0 : ∀ᵐ z : Phase, f 0 z = density q x z := by rw [← hx]; exact hf.2 0
  apply (le_div_iff₀' (Real.exp_pos _)).mp
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [hf.2 t,free_bound hd hB hn h h0 hi t] with z hz hu
  rw [hz] at hu
  change Real.exp (-d*t) * (|u t z / poly q z.2| * poly q z.2) ≤ _ at hu
  rw [abs_div,abs_of_pos (poly_pos _ _),div_mul_cancel₀ _ (poly_pos _ _).ne'] at hu
  exact (le_div_iff₀' (Real.exp_pos _)).mpr hu

theorem free_exists (x : Gas) (hN : Joint N) (hd : ∀ v, -d ≤ nu m v) (hB : 0 ≤ B)
    (h : Envelope m q d N B) : ∃ u : Orbit, Free m q x N u := by
  obtain ⟨n,hn⟩ := hN.source q m
  let f := freeRep m q x n
  have hm := free_meas m q x hn.1
  have hi := free_integrates m q x n (h.integrable hn)
  have h0 (z : Phase) : f 0 z = density q x z := by
    have he := free_trace m q x n z (le_refl (0:ℝ))
    change f 0 (flow 0 z) = _ at he
    simpa [primitive,flow_zero] using he
  have hb := free_bound hd hB hn h (ae_of_all _ h0) hi
  let g (t : ℝ≥0) (z : Phase) := f t z * poly q z.2
  have hg (t : ℝ≥0) : MemLp (g t) ∞ (volume : Measure Phase) := by
    have hj : Measurable (g t) := (hm.comp
      ((measurable_const (a := (t:ℝ))).prodMk measurable_id)).mul
        ((measurable_poly q).comp measurable_snd)
    refine memLp_top_of_bound hj.aestronglyMeasurable ((‖x‖+B)/Real.exp (-d*t)) ?_
    filter_upwards [hb t] with z hz
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (poly_pos _ _)]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr hz
  let u (t : ℝ≥0) := (hg t).toLp _
  have hu (t : ℝ≥0) : ⇑(u t) =ᵐ[volume] g t := (hg t).coeFn_toLp
  refine ⟨u,?_,f,n,⟨hm,?_⟩,hn,hi⟩
  · apply Lp.ext
    filter_upwards [hu 0] with z hz
    rw [hz]
    unfold g
    rw [NNReal.coe_zero,h0]
    exact div_mul_cancel₀ _ (poly_pos _ _).ne'
  · intro t
    filter_upwards [hu t] with z hz
    change f t z = u t z / poly q z.2
    rw [hz]
    unfold g
    rw [mul_div_cancel_right₀ _ (poly_pos _ _).ne']

theorem rep_sub (hf : represents q u f) (hn : represents q v n) :
    represents q (u-v) (f-n) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (rep_smul hn (-1))

theorem Free.sub (hu : Free m q x N u) (hv : Free m q y D v) : Free m q (x-y) (N-D) (u-v) := by
  obtain ⟨hx,f,n,hf,hn,hi⟩ := hu
  obtain ⟨hy,g,k,hg,hk,hj⟩ := hv
  refine ⟨by rw [Pi.sub_apply,hx,hy],f-g,n-k,rep_sub hf hg,hn.sub hk,?_⟩
  have he : loss m (f-g) + trace (n-k) =
      (loss m f + trace n) - (loss m g + trace k) := by
    funext z s
    simp only [loss,trace,Pi.sub_apply,Pi.add_apply]
    ring
  rw [he]
  simpa only [neg_one_smul,sub_eq_add_neg] using hi.add (integrates_smul (-1) hj)

end
end ExactFluid.TrackingSpace
