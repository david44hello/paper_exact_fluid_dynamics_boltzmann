-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedSource
public import ExactFluid.DampedSeries

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The zero-datum characteristic formula for the same propagator. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {E : Evolution K} {I : Set ℝ}

theorem prepare (W : Window I) {n : History} (hn : Measurable n) {D : ℝ}
    (hb : ∀ t : I, ∀ᵐ z : Point, |n (t.val,z)| * Xweight m z.2 ≤ D) :
    ∃ F : Force, ∀ t : I, F.f t.val = datum m (fun z => n (t.val,z)) := by
  classical
  let f := fun s => if s ∈ I then datum m (fun z => n (s,z)) else (0 : Density)
  have hm : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry
    simp only [ite_apply, Pi.zero_apply]
    exact Measurable.ite (W.measurable.preimage measurable_fst)
      (datum_meas (f := fun s z => n (s,z)) m hn) measurable_const
  have hu (s : ℝ) (z : Point) : |f s z| ≤ |D| := by
    unfold f
    split
    · exact datum_bound (abs_nonneg D) ((hb ⟨s,‹_›⟩).mono fun _ h => h.trans (le_abs_self _)) z
    · exact (abs_zero.trans_le (abs_nonneg _))
  refine ⟨⟨f,hm,|D|,abs_nonneg _,hu⟩,fun t => ?_⟩
  exact ite_eq_left t.property

def restore (m : Maxwell) (u : History) : History := fun p => gaussian m p.2.2 * u p

theorem restore_meas (m : Maxwell) {u : History} (hu : Measurable u) :
    Measurable (restore m u) := ((gaussian_meas _).comp measurable_snd.snd).mul hu

theorem collision_law (K : Kernel m) {u : History} (hu : Measurable u) {t B : ℝ}
    (hb : ∀ z, |u (t,z)| ≤ B) :
    ∀ᵐ z : Point, damped m (restore m u) (t,z) =
      gaussian m z.2 * rhsX K (fun p => u (t,p)) z := by
  have h : Measurable (fun z => rhsX K (fun p => u (t,p)) z) :=
    rhsX_meas K (g := fun _ p => u (t,p))
      (hu.comp (measurable_const.prodMk measurable_snd)) measurable_id
  apply ae_eq_of_slices (meas_slice_time (measurable_damped (restore_meas _ hu)) t)
    (((gaussian_meas _).comp measurable_snd).mul h)
  filter_upwards with x
  let g := fun v => u (t,x,v)
  have hg : Measurable g := hu.comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))
  filter_upwards [K.formula g hg ⟨B,fun v => hb (x,v)⟩] with v hv
  change damped m (restore m u) (t,x,v) +
      nu m v * (gaussian m v * u (t,x,v)) =
    gaussian m v * gainX K (fun p => u (t,p)) (x,v) at hv
  change damped m (restore m u) (t,x,v) =
    gaussian m v * (-(nu m v * u (t,x,v)) + gainX K (fun p => u (t,p)) (x,v))
  linarith only [hv]

theorem output_bound {F : Force} {C t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ s ∈ Icc 0 t, ∀ z, |pulse E F s t z| ≤ C) (z : Point) :
    |superpose E F (t,z)| ≤ t*C := by
  rw [superpose_eq E F ht, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_
    (intervalIntegrable_const (c := C))).trans_eq ?_
  · filter_upwards with s hs
    exact hp s (Ioc_subset_Icc_self hs) z
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem superpose_along (W : Window I) (G : LocallyBounded E) {n : History} (hn : Measurable n)
    {F : Force} (he : ∀ t : I, F.f t.val = datum m (fun z => n (t.val,z))) :
    let h := restore m (superpose E F)
    ∀ᵐ z : Point, ∀ t : I,
      IntervalIntegrable (traceAt (damped m h + n) z) volume 0 t.val ∧
      traceAt h z t.val = ∫ s in (0:ℝ)..t.val, traceAt (damped m h + n) z s := by
  let u := superpose E F
  let h := restore m u
  let d : History := fun p => rhsX K (fun z => u (p.1,z)) p.2 + F.f p.1 p.2
  have hu : Measurable u := superpose_meas E F
  have hd : Measurable d := (rhsX_meas K (g := fun p : ℝ × Point => fun z => u (p.1,z))
    (hu.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd).add F.meas
  have hh : Measurable (damped m h + n) :=
    (measurable_damped (restore_meas _ hu)).add hn
  have hstep (t : I) : ∀ᵐ z : Point,
      restore m d (t.val,z) = (damped m h + n) (t.val,z) := by
    obtain ⟨C,_,hp⟩ := G F t.val (W.nonneg t)
    filter_upwards [collision_law K hu (output_bound (W.nonneg t) (hp t.val ⟨W.nonneg t,le_rfl⟩)),
      datum_ae m (fun z => n (t.val,z))] with z hz hnz
    change gaussian m z.2 * (rhsX K (fun p => u (t.val,p)) z + F.f t.val z) =
      damped m (restore m u) (t.val,z) + n (t.val,z)
    rw [he t, mul_add, hz, hnz]
  filter_upwards [trace_ae W (restore_meas _ hd) hh hstep] with z hz
  intro t
  have hsub : uIoc 0 t.val ⊆ I := by
    rw [uIoc_of_le (W.nonneg t)]
    exact Ioc_subset_Icc_self.trans (W.past t)
  have ha := ae_restrict_of_ae_restrict_of_subset hsub hz
  obtain ⟨C,hc,hp⟩ := G F t.val (W.nonneg t)
  obtain ⟨hi,hi'⟩ := superpose_integrated E F hc hp (W.nonneg t) z
  refine ⟨(hi.const_mul (gaussian m z.2)).congr_ae ha, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict ha]
  change gaussian m z.2 * superpose E F (t.val,flow t.val z) =
    ∫ s in (0:ℝ)..t.val, gaussian m z.2 * traceAt d z s
  rw [hi', intervalIntegral.integral_const_mul]
  rfl

/-- Superposition gives the characteristic identity with a single
exceptional set, even when the original source has unrelated null sets
at different times. -/
theorem law_of_bounded (G : LocallyBounded E) (W : Window I) :
    DuhamelLaw m I (propagator E) := by
  intro n hn hD
  obtain ⟨D,hb⟩ := hD
  obtain ⟨F,he⟩ := prepare W hn hb
  refine ⟨restore m (superpose E F), restore_meas m (superpose_meas E F),
    superpose_along W G hn he, fun t => ?_⟩
  let j := fun p : ℝ × Point => gaussian m p.2.2 * pulse E F p.1 t.val p.2
  have hj : Measurable j := ((gaussian_meas _).comp measurable_snd.snd).mul
    ((pulse_meas E F).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have heq : propagated (propagator E) n t.val =
      fun p => if p.1 ∈ Ioc (0:ℝ) t.val then j p else 0 := by
    funext p
    unfold propagated
    split
    · rename_i hs
      have h := he ⟨p.1,W.past t (Ioc_subset_Icc_self hs)⟩
      change F.f p.1 = _ at h
      unfold j pulse
      rw [h]
      rfl
    · rfl
  rw [heq]
  refine ⟨Measurable.ite (measurableSet_Ioc.preimage measurable_fst) hj measurable_const, ?_⟩
  filter_upwards with z
  change gaussian m z.2 * superpose E F (t.val,z) = _
  rw [superpose_eq E F (W.nonneg t), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with s hs
  rw [uIoc_of_le (W.nonneg t)] at hs
  exact (ite_eq_left hs).symm

/-- The absolute series supplies the finite-box bound before any use of
the velocity gap or the decay argument. -/
theorem series_local (K : Kernel m) : LocallyBounded (evolution K) := by
  intro F T _hT
  have ha := F.pos
  have hL := K.pos
  refine ⟨Real.exp (2*K.L*T)*F.A*2,by positivity,?_⟩
  intro r hr s hs z
  refine (sum_series_bound K ha (F.bound s) (sub_nonneg.mpr hs.2) z).trans ?_
  gcongr
  exact (sub_le_self r hs.1).trans hr.2

end
end ExactFluid.DampedCore
