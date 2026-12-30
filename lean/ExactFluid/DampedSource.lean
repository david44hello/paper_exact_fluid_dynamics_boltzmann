-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedData

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Superposition along characteristics for bounded Borel families. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {E : Evolution K} {A t s : ℝ}

theorem interval_bounded {f : ℝ → ℝ} (ht : 0 ≤ t) (hf : Measurable f)
    (hb : ∀ s ∈ Icc 0 t, |f s| ≤ A) : IntervalIntegrable f volume 0 t := by
  refine (intervalIntegrable_const (c := A)).mono_fun' hf.aestronglyMeasurable ?_
  rw [uIoc_of_le ht]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hb s (Ioc_subset_Icc_self hs)

/-- Fubini on the ordered triangle, retaining integrability on both sides. -/
theorem triangle {f : ℝ → ℝ → ℝ} (ht : 0 ≤ t) (hf : Measurable (Function.uncurry f))
    (hA : 0 ≤ A) (hb : ∀ s ≥ 0, ∀ r ∈ Icc s t, |f s r| ≤ A) :
    IntervalIntegrable (fun s => ∫ r in s..t, f s r) volume 0 t ∧
    IntervalIntegrable (fun r => ∫ s in (0:ℝ)..r, f s r) volume 0 t ∧
    (∫ s in (0:ℝ)..t, ∫ r in s..t, f s r) = ∫ r in (0:ℝ)..t, ∫ s in (0:ℝ)..r, f s r := by
  let μ := volume.restrict (Ioc (0:ℝ) t)
  let F := fun s r => if s ≤ r then f s r else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd) hf measurable_const
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine (integrable_const A).mono' hm.aestronglyMeasurable ?_
    unfold μ
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    change ‖if p.1 ≤ p.2 then f p.1 p.2 else 0‖ ≤ A
    split
    · exact hb _ hp.1.1.le _ ⟨‹_›,hp.2.2⟩
    · rwa [norm_zero]
  have hl : (fun s => ∫ r, F s r ∂μ) =ᵐ[μ] fun s => ∫ r in s..t, f s r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change (∫ r in Ioc (0:ℝ) t, (Ici s).indicator (f s) r) = _
    rw [setIntegral_indicator measurableSet_Ici, show Ioc 0 t ∩ Ici s = Icc s t from by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]; constructor
      · exact fun h => ⟨h.2,h.1.2⟩
      · exact fun h => ⟨⟨lt_of_lt_of_le hs.1 h.1,h.2⟩,h.1⟩,
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hs.2]
  have hr : (fun r => ∫ s, F s r ∂μ) =ᵐ[μ] fun r => ∫ s in (0:ℝ)..r, f s r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change (∫ s in Ioc (0:ℝ) t, (Iic r).indicator (fun s => f s r) s) = _
    rw [setIntegral_indicator measurableSet_Iic, show Ioc 0 t ∩ Iic r = Ioc 0 r from by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2.trans hr.2⟩,h.2⟩,
      intervalIntegral.integral_of_le hr.1.le]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht, intervalIntegrable_iff_integrableOn_Ioc_of_le ht,
    intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  exact ⟨hi.integral_prod_left.congr hl, hi.integral_prod_right.congr hr,
    (integral_congr_ae hl.symm).trans ((integral_integral_swap hi).trans (integral_congr_ae hr))⟩

theorem flow_back (r t : ℝ) (z : Point) : flow (r-t) (flow t z) = flow r z := by
  simp only [flow, sub_smul]
  congr 1
  abel

def rhsX (K : Kernel m) (g : Density) (z : Point) :=
  -(nu m z.2 * g z) + gainX K g z

theorem rhsX_meas {α : Type*} [MeasurableSpace α] (K : Kernel m)
    {g : α → Density} {z : α → Point} (hg : Measurable (Function.uncurry g))
    (hz : Measurable z) : Measurable (fun a => rhsX K (g a) (z a)) :=
  (((measurable_nu _).comp hz.snd).mul (hg.comp (measurable_id.prodMk hz))).neg.add
    (gain_meas K hg hz)

theorem primitive_orbit {g : Density} (hg : Measurable g) (h : ∀ z, |g z| ≤ A)
    (E : Evolution K) (ht : 0 ≤ t) (z : Point) :
    E.S g t (flow t z) = primitive (nu m z.2) (g z)
      (fun r => gainX K (E.S g r) (flow r z)) t := by
  rw [E.duhamel g hg ⟨A,h⟩ t ht, show flow (-t) (flow t z) = z by simp [flow, neg_smul],
    primitive, mul_add, ← intervalIntegral.integral_const_mul]
  simp only [weight, flow_back, sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [flow]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

theorem integrated_orbit {g : Density} (hg : Measurable g) (h : ∀ z, |g z| ≤ A)
    (E : Evolution K) (ht : 0 ≤ t) (z : Point) :
    E.S g t (flow t z) = g z + ∫ r in (0:ℝ)..t, rhsX K (E.S g r) (flow r z) := by
  obtain ⟨B,hB⟩ := E.bounded g hg ⟨A,h⟩ t ht
  have hp := (abs_nonneg _).trans (hB t ⟨ht,le_rfl⟩ z)
  have hi : IntervalIntegrable (fun r => gainX K (E.S g r) (flow r z)) volume 0 t :=
    interval_bounded ht (gain_meas _ (E.measurable g hg ⟨A,h⟩)
      (by unfold flow; fun_prop)) (fun r hr => gain_bound _ hp (hB r hr) _)
  rw [primitive_orbit hg h E ht z, (primitive_spec (nu m z.2) (g z) hi).2]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le ht] at hr
  dsimp only
  rw [← primitive_orbit hg h E hr.1 z]
  rfl

/-- A jointly measurable forcing in X coordinates. -/
structure Force where
  f : ℝ → Density
  meas : Measurable (Function.uncurry f)
  A : ℝ
  pos : 0 ≤ A
  bound : ∀ s z, |f s z| ≤ A

theorem Force.meas_at (F : Force) (s : ℝ) : Measurable (F.f s) :=
  F.meas.comp (measurable_const.prodMk measurable_id)

def pulse (E : Evolution K) (F : Force) (s r : ℝ) := E.S (F.f s) (r-s)

theorem pulse_meas (E : Evolution K) (F : Force) :
    Measurable (fun a : ℝ × ℝ × Point => pulse E F a.1 a.2.1 a.2.2) :=
  (E.family (Function.uncurry F.f) F.meas ⟨F.A, fun p => F.bound p.1 p.2⟩).comp
    (measurable_fst.prodMk ((measurable_snd.fst.sub measurable_fst).prodMk measurable_snd.snd))

theorem pulse_eq (E : Evolution K) (F : Force) (hst : s ≤ t) (z : Point) :
    pulse E F s t (flow t z) = F.f s (flow s z) +
      ∫ r in s..t, rhsX K (pulse E F s r) (flow r z) := by
  have h := integrated_orbit (F.meas_at s) (F.bound s) E (sub_nonneg.mpr hst) (flow s z)
  rw [flow_back] at h
  unfold pulse
  rw [h]
  let d := fun r => rhsX K (E.S (F.f s) r) (flow r (flow s z))
  have he := intervalIntegral.integral_comp_sub_right (a := s) (b := t) d s
  rw [sub_self] at he
  change F.f s (flow s z) + (∫ r in (0:ℝ)..t-s, d r) = _
  rw [← he]
  simp only [d, flow_back]

def superpose (E : Evolution K) (F : Force) : History :=
  fun p => ∫ s in Ioc (0:ℝ) p.1, pulse E F s p.1 p.2

theorem superpose_meas (E : Evolution K) (F : Force) : Measurable (superpose E F) := by
  unfold superpose
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply integral_meas
  unfold Function.uncurry
  simp only [indicator, mem_Ioc]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst))
    ((pulse_meas E F).comp (measurable_snd.prodMk measurable_fst)) measurable_const

theorem superpose_eq (E : Evolution K) (F : Force) (ht : 0 ≤ t) (z : Point) :
    superpose E F (t,z) = ∫ s in (0:ℝ)..t, pulse E F s t z :=
  (intervalIntegral.integral_of_le ht).symm

/-- The finite-interval boundedness needed for superposition. -/
def LocallyBounded (E : Evolution K) : Prop :=
  ∀ F : Force, ∀ T ≥ (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 r, ∀ z, |pulse E F s r z| ≤ C

theorem rhs_swap (E : Evolution K) (F : Force) {C : ℝ}
    (hp : ∀ s ∈ Icc 0 t, ∀ z, |pulse E F s t z| ≤ C)
    (ht : 0 ≤ t) (z : Point) :
    (∫ s in (0:ℝ)..t, rhsX K (pulse E F s t) z) =
      rhsX K (fun p => superpose E F (t,p)) z := by
  have hm := pulse_meas E F
  have hq : Measurable (Function.uncurry (fun s => pulse E F s t)) :=
    hm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hc := (abs_nonneg _).trans (hp t ⟨ht,le_rfl⟩ z)
  have hi := interval_bounded ht
    (show Measurable (fun s => pulse E F s t z) from
      hq.comp (measurable_id.prodMk measurable_const))
    (fun s hs => hp s hs z)
  have hj := interval_bounded ht (gain_meas K hq (measurable_const (a := z)))
    (fun s hs => gain_bound _ hc (hp s hs) z)
  have hs := (row_swap (K.integrable z.2) (K.meas_row z.2) ht
    (f := fun s w => pulse E F s t (z.1,w))
    (hq.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    (M := C) (fun s hs w => hp s hs _)).2
  have hin : IntervalIntegrable (fun s => -(nu m z.2 * pulse E F s t z)) volume 0 t :=
    (hi.const_mul (nu m z.2)).neg
  unfold rhsX
  rw [intervalIntegral.integral_add hin hj,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  simp only [gainX, superpose_eq E F ht, hs]

theorem superpose_integrated (E : Evolution K) (F : Force) {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ r ∈ Icc 0 t, ∀ s ∈ Icc 0 r, ∀ z, |pulse E F s r z| ≤ C)
    (ht : 0 ≤ t) (z : Point) :
    let d := fun r => rhsX K (fun p => superpose E F (r,p)) (flow r z) + F.f r (flow r z)
    IntervalIntegrable d volume 0 t ∧
      superpose E F (t,flow t z) = ∫ r in (0:ℝ)..t, d r := by
  let f := fun s r => rhsX K (pulse E F s r) (flow r z)
  have hm : Measurable (Function.uncurry f) :=
    rhsX_meas K (g := fun a : ℝ × ℝ => pulse E F a.1 a.2)
      (z := fun a => flow a.2 z)
      ((pulse_meas E F).comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd))) (by unfold flow; fun_prop)
  have hn := (frequency m).nu_pos z.2
  have hL := K.pos
  have h : ∀ s ≥ 0, ∀ r ∈ Icc s t, |f s r| ≤ nu m z.2*C + K.L*C := by
    intro s hs r hr
    have hsr := hp r ⟨hs.trans hr.1,hr.2⟩ s ⟨hs,hr.1⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ (gain_bound K hc hsr _))
    rw [abs_neg, abs_mul, show (flow r z).2 = z.2 by rfl, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left (hsr _) hn.le
  obtain ⟨hi,hj,he⟩ := triangle ht hm (by positivity) h
  let u := fun r => F.f r (flow r z)
  have hu := interval_bounded (f := u) ht
    (F.meas.comp (measurable_id.prodMk (by fun_prop))) (fun r _ => F.bound _ _)
  let v := fun r => ∫ s in (0:ℝ)..r, f s r
  have hv (r : ℝ) (hr : r ∈ Icc 0 t) :
      v r = rhsX K (fun p => superpose E F (r,p)) (flow r z) := rhs_swap E F (hp r hr) hr.1 _
  have hd := (hj.add hu).congr_ae (g := fun r =>
      rhsX K (fun p => superpose E F (r,p)) (flow r z) + u r) (by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact congrArg (· + u r) (hv r (Ioc_subset_Icc_self hr)))
  refine ⟨hd,?_⟩
  rw [superpose_eq _ _ ht]
  calc
    _ = ∫ s in (0:ℝ)..t, u s + ∫ r in s..t, f s r := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact pulse_eq E F hs.2 z
    _ = ∫ r in (0:ℝ)..t, v r + u r := by
      rw [intervalIntegral.integral_add hu hi, he, intervalIntegral.integral_add hj hu, add_comm]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht] at hr
      exact congrArg (· + u r) (hv r hr)

end
end ExactFluid.DampedCore
