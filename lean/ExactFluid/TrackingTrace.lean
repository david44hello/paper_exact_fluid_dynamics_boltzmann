-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingPaths

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Transport of representatives, source congruence and arbitrary restarts. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


variable {q γ : ℝ} {m : Maxwell} {u v : Orbit} {d n k : Representative}

def flow (t : ℝ) (z : Phase) : Phase := (travel z.1 z.2 t,z.2)

@[fun_prop] theorem measurable_flow : Measurable (Function.uncurry flow) := by
  apply Continuous.measurable
  unfold Function.uncurry flow travel
  fun_prop

theorem flow_preserves (t : ℝ) : MeasurePreserving (flow t) volume volume := by
  have hs : MeasurePreserving (fun p : Velocity × Box => (p.1,travel p.2 p.1 t)) volume volume := by
    apply (MeasurePreserving.id (volume : Measure Velocity)).skew_product
      (g := fun v x => travel x v t) (by
        apply Continuous.measurable
        unfold Function.uncurry travel
        fun_prop)
    filter_upwards with v
    exact (measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
      (f := fun j x => x + (↑(t*v j) : AddCircle (1:ℝ)))
      (fun j => measurePreserving_add_right volume _)).map_eq
  exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)

theorem origin_flow (a : Box) (r : ℝ) (z : Phase) :
    origin a (flow r z) = flow r (origin a z) := by
  simp only [origin, flow]
  congr 1
  funext j
  unfold travel
  simp [add_assoc]

theorem flow_add (s r : ℝ) (z : Phase) :
    flow (s+r) z = flow r (flow s z) := by
  simp only [flow]
  congr 1
  funext j
  unfold travel
  simp [add_mul,add_assoc]

theorem flow_zero (z : Phase) : flow 0 z = z := by
  refine Prod.ext ?_ rfl
  change travel z.1 z.2 0 = z.1
  funext j
  unfold travel
  simp

theorem trace_ae (hn : Measurable (Function.uncurry n)) (hk : Measurable (Function.uncurry k))
    (he : ∀ t : ℝ≥0, ∀ᵐ z : Phase, n t z = k t z) :
    ∀ᵐ z : Phase, trace n z =ᵐ[volume.restrict (Ici 0)] trace k z := by
  have hh := measurable_fst.prodMk measurable_flow
  apply (Measure.ae_ae_comm (p := fun r z => trace n z r = trace k z r)
    (measurableSet_eq_fun (hn.comp hh) (hk.comp hh))).mp
  exact (ae_restrict_iff' measurableSet_Ici).mpr
    (ae_of_all _ fun r hr => (flow_preserves r).quasiMeasurePreserving.ae (he ⟨r,hr⟩))

theorem integrates_congr {f : Representative} {N N' : Phase → ℝ → ℝ} (h : integrates f N)
    (he : ∀ᵐ z : Phase, N z =ᵐ[volume.restrict (Ici 0)] N' z) : integrates f N' := by
  filter_upwards [h,he] with z hz hz'
  intro T
  have hsub : uIoc (0:ℝ) T ⊆ Ici 0 := by
    rw [uIoc_of_le (show (0:ℝ) ≤ T by positivity)]
    exact fun _ hr => hr.1.le
  have he' := ae_restrict_of_ae_restrict_of_subset hsub hz'
  exact ⟨(hz T).1.congr_ae he', (hz T).2.trans
    (congrArg (f 0 z + ·) (intervalIntegral.integral_congr_ae_restrict he'))⟩

def offset (s : ℝ≥0) (a : Box) (f : Representative) : Representative :=
  fun r z => f ((s:ℝ)+r) (origin a z)

theorem offset_meas (s : ℝ≥0) (a : Box) (hn : Measurable (Function.uncurry n)) :
    Measurable (Function.uncurry (offset s a n)) :=
  hn.comp ((measurable_const.add measurable_fst).prodMk
    ((origin_preserves a).measurable.comp measurable_snd))

theorem offset_rep (s : ℝ≥0) (a : Box) (hd : represents q u d) :
    represents q (translate a (tailOrbit u s)) (offset s a d) := by
  refine ⟨offset_meas _ _ hd.1,fun t => ?_⟩
  filter_upwards [(origin_preserves a).quasiMeasurePreserving.ae (hd.2 (s+t)),
    Lp.coeFn_compMeasurePreserving (u (s+t)) (origin_preserves a)] with p hp hx
  exact hp.trans (congrArg (· / poly q p.2) hx.symm)

theorem offset_source (s : ℝ≥0) (a : Box) (hn : SourceRep q m u n) :
    SourceRep q m (translate a (tailOrbit u s)) (offset s a n) := by
  refine ⟨offset_meas _ _ hn.1,fun t => ?_⟩
  filter_upwards [(origin_preserves a).quasiMeasurePreserving.ae (hn.2 (s+t)),
    Lp.coeFn_compMeasurePreserving (u (s+t)) (origin_preserves a)] with p hp hx
  exact hp.trans (congrArg (fun y => nu m p.2 * (y / poly q p.2)) hx.symm)

theorem Joint.translated (hu : Joint u) (s : ℝ≥0) (a : Box) :
    Joint (translate a (tailOrbit u s)) := by
  obtain ⟨d,hd⟩ := hu.rep 0
  exact joint_of_rep (offset_rep s a hd)

/-- Restart the integrated scalar equation using a single exceptional set. -/
theorem restart {N : Phase → ℝ → ℝ} (hd : integrates d N) (s : ℝ≥0) (a : Box) :
    integrates (offset s a d) (fun z r =>
      N (flow (-(s:ℝ)) (origin a z)) ((s:ℝ)+r)) := by
  filter_upwards [((flow_preserves (-(s:ℝ))).comp (origin_preserves a)).quasiMeasurePreserving.ae hd]
    with z hz
  let p := flow (-(s:ℝ)) (origin a z)
  change ∀ T : ℝ≥0, IntervalIntegrable (N p) volume 0 T ∧
    d T (flow T p) = d 0 p + ∫ r in (0:ℝ)..T, N p r at hz
  have he (t : ℝ) : flow ((s:ℝ)+t) p = origin a (flow t z) := by
    unfold p
    rw [← flow_add,neg_add_cancel_left,origin_flow]
  have hzero : flow s p = origin a z := by simpa only [add_zero, flow_zero] using he 0
  intro T
  have hi : IntervalIntegrable (N p) volume (s:ℝ) ((s:ℝ)+T) := (hz s).1.symm.trans (hz (s+T)).1
  have hj : IntervalIntegrable (fun r => N p ((s:ℝ)+r)) volume 0 T := by
    simpa using hi.comp_add_left (s:ℝ)
  refine ⟨hj,?_⟩
  change d ((s:ℝ)+T) (origin a (flow T z)) = d ((s:ℝ)+0) (origin a z) +
    ∫ r in (0:ℝ)..T, N p ((s:ℝ)+r)
  rw [← he,add_zero,← hzero,intervalIntegral.integral_comp_add_left,add_zero]
  have h₁ := (hz (s+T)).2
  rw [NNReal.coe_add] at h₁
  rw [h₁,(hz s).2,add_assoc,intervalIntegral.integral_add_adjacent_intervals (hz s).1 hi]

theorem Mild.restart {N : Orbit} (h : Mild m q N u) (s : ℝ≥0) (a : Box) :
    Mild m q (translate a (tailOrbit N s)) (translate a (tailOrbit u s)) := by
  obtain ⟨d,n,hd,hn,hi⟩ := h
  refine ⟨offset s a d, offset s a n,offset_rep s a hd,offset_source s a hn, ?_⟩
  have he : Tracking.linearRhs m (offset s a d) + trace (offset s a n) =
      fun z r => (Tracking.linearRhs m d + trace n) (flow (-(s:ℝ)) (origin a z)) ((s:ℝ)+r) := by
    funext z r
    have hx : travel (flow (-(s:ℝ)) (origin a z)).1 z.2 ((s:ℝ)+r) =
        a + travel z.1 z.2 r := by
      have e : flow ((s:ℝ)+r) (flow (-(s:ℝ)) (origin a z)) = origin a (flow r z) := by
        rw [← flow_add,neg_add_cancel_left,origin_flow]
      exact congrArg Prod.fst e
    simp only [Pi.add_apply,Tracking.linearRhs,trace,offset,origin,flow] at hx ⊢
    rw [hx]
  rw [he]
  exact TrackingSpace.restart hi s a

/-- An admissible right hand side is a trace of an actual representative
of the shifted, restarted starred source. -/
def source (q : ℝ) (m : Maxwell) (s : ℝ≥0) (a : Box) (N : Orbit)
    (R : Phase → ℝ → ℝ) : Prop :=
  ∃ n, SourceRep q m (translate a (tailOrbit N s)) n ∧ R = trace n

theorem source_congr {s : ℝ≥0} {a : Box} {N : Orbit} {R R' : Phase → ℝ → ℝ}
    (h : source q m s a N R) (h' : source q m s a N R')
    (hd : integrates d (Tracking.linearRhs m d + R)) :
    integrates d (Tracking.linearRhs m d + R') := by
  obtain ⟨n,hn,rfl⟩ := h
  obtain ⟨k,hk,rfl⟩ := h'
  apply integrates_congr hd
  filter_upwards [trace_ae hn.1 hk.1
    (fun t => by
      filter_upwards [hn.2 t,hk.2 t] with p hp hq
      exact hp.trans hq.symm)] with z hz
  exact EventuallyEq.rfl.add hz

theorem Mild.linear {s : ℝ≥0} {a : Box} {N : Orbit} {R : Phase → ℝ → ℝ}
    (h : Mild m q N u) (hR : source q m s a N R) :
    ∃ d, represents q (translate a (tailOrbit u s)) d ∧
      integrates d (Tracking.linearRhs m d + R) := by
  obtain ⟨d,n,hd,hn,hi⟩ := h.restart s a
  exact ⟨d,hd,source_congr ⟨n,hn,rfl⟩ hR hi⟩

end
end ExactFluid.TrackingSpace
