-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralExistenceJoint
public import ExactFluid.GradEvolution

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralExistence
open MeasureTheory Set Filter Topology Real Spectrum SpectralSplit
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit.Duhamel

variable {m : Maxwell} {T : Flow} {K : Space →L[ℂ] Space}

def forward (t : ℝ) (z : Phase) := Free.shift (0-t) z

theorem forward_eq (t : ℝ) (z : Phase) :
    forward t z = (travel z.1 z.2 t,z.2) := by
  refine Prod.ext ?_ rfl
  funext i
  change z.1 i + (((-(0-t))*z.2 i : ℝ) : AddCircle (1:ℝ)) =
    z.1 i + ((t*z.2 i : ℝ) : AddCircle (1:ℝ))
  rw [zero_sub,neg_neg]

theorem forward_meas : Measurable (Function.uncurry forward) :=
  Free.shift_joint.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)

theorem shift_forward (t s : ℝ) (z : Phase) :
    Free.shift (t-s) (forward t z) = forward s z := by
  rw [forward_eq, forward_eq]
  refine Prod.ext ?_ rfl
  funext i
  change z.1 i + ((t*z.2 i : ℝ) : AddCircle (1:ℝ)) + ↑((-(t-s))*z.2 i) =
    z.1 i + ((s*z.2 i : ℝ) : AddCircle (1:ℝ))
  rw [add_assoc,← AddCircle.coe_add]
  ring_nf

theorem shift_back (t : ℝ) (z : Phase) : Free.shift t (forward t z) = z := by
  have h := shift_forward t 0 z
  rw [sub_zero,forward_eq 0] at h
  have he : travel z.1 z.2 0 = z.1 := by funext i; simp [travel]
  rwa [he,Prod.mk.eta] at h

/-- Integrability along almost every characteristic on *all* finite
windows. The countable exhaustion precedes the choice of terminal time. -/
theorem lines {F : ℝ → Ry} (hc : Continuous F) {H : Representative}
    (hm : Measurable (Function.uncurry H)) (he : ∀ s, ∀ᵐ z : Phase, H s z = F s z) :
    ∀ᵐ z : Phase, ∀ t ≥ (0:ℝ),
      IntervalIntegrable (fun s => H s (forward s z)) volume 0 t := by
  let W (s : ℝ) : Ry := Lp.compMeasurePreserving _ (Flights.shear (0-s)) (F s)
  let J : Representative := fun s z => H s (forward s z)
  have hj : Measurable (Function.uncurry J) := hm.comp (measurable_fst.prodMk forward_meas)
  have h (n : ℕ) : ∀ᵐ z : Phase, IntegrableOn (fun s => J s z) (Ioc 0 (n:ℝ)) := by
    have hi : IntegrableOn (fun s => ‖W s‖^2) (Ioc 0 (n:ℝ)) := by
      simp only [W,Lp.norm_compMeasurePreserving]
      exact (hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have he' : ∀ᵐ s ∂volume.restrict (Ioc 0 (n:ℝ)), ∀ᵐ z : Phase, J s z = W s z := by
      filter_upwards with s
      exact EventuallyEq.trans ((Flights.shear (0-s)).quasiMeasurePreserving.ae (he s))
        (Lp.coeFn_compMeasurePreserving (F s) (Flights.shear (0-s))).symm
    filter_upwards [(joint_square hi hj he').prod_left_ae] with z hz
    have hx : MemLp (fun s => J s z) 2 (volume.restrict (Ioc 0 (n:ℝ))) :=
      (memLp_two_iff_integrable_sq (hj.comp measurable_prodMk_right).aestronglyMeasurable).mpr hz
    exact hx.integrable (by norm_num)
  filter_upwards [ae_all_iff.mpr h] with z hz t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (hz n).mono_set (Ioc_subset_Ioc_right hn.le)

def propagated (r : Free.Rate) (H : Representative) (t s : ℝ) (z : Phase) :=
  exp (-r.freq z.2*(t-s)) * H s (Free.shift (t-s) z)

theorem propagated_meas (r : Free.Rate) {H : Representative}
    (hm : Measurable (Function.uncurry H)) :
    Measurable (fun a : (ℝ × Phase) × ℝ => propagated r H a.1.1 a.2 a.1.2) := by
  have hd : Measurable (fun a : (ℝ × Phase) × ℝ => a.1.1 - a.2) :=
    measurable_fst.fst.sub measurable_snd
  exact (((r.measurable.comp measurable_fst.snd.snd).neg.mul hd).exp).mul
    (hm.comp (measurable_snd.prodMk
      (Free.shift_joint.measurable.comp (hd.prodMk measurable_fst.snd))))

def reconstruct (m : Maxwell) (r : Free.Rate) (p : ℂ →L[ℝ] ℝ)
    (x : Space) (H : Representative) : Representative := fun t z =>
  √(m.value z.2) * (exp (-r.freq z.2*t) * p (x (Free.shift t z)) +
    ∫ s in Ioc (0:ℝ) t, propagated r H t s z)

theorem reconstruct_meas (m : Maxwell) (r : Free.Rate) (p : ℂ →L[ℝ] ℝ)
    (x : Space) {H : Representative} (hm : Measurable (Function.uncurry H)) :
    Measurable (Function.uncurry (reconstruct m r p x H)) := by
  apply Measurable.mul ((MemoryPDE.measurable_maxwell m).comp measurable_snd.snd).sqrt
  apply Measurable.add ((((r.measurable.comp measurable_snd.snd).neg.mul measurable_fst).exp).mul
    (p.continuous.measurable.comp ((Lp.stronglyMeasurable x).measurable.comp Free.shift_joint.measurable)))
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply MemoryPDE.integral_meas
  unfold Function.uncurry
  simp only [Set.indicator,mem_Ioc]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)) (propagated_meas r hm) measurable_const

private theorem projected_integral (p : ℂ →L[ℝ] ℝ) {L : ℝ → Space} {t : ℝ}
    (hl : ContinuousOn L (Icc 0 t)) {J : Representative} (hm : Measurable (Function.uncurry J))
    (he : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ z : Phase, J s z = p (L s z)) :
    ∀ᵐ z : Phase, p ((∫ s in Ioc 0 t, L s) z) = ∫ s in Ioc 0 t, J s z := by
  let A : Space →L[ℝ] Ry := p.compLpL 2 volume
  have hi : Integrable L (volume.restrict (Ioc 0 t)) :=
    hl.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : ContinuousOn (fun s => ‖A (L s)‖^2) (Icc 0 t) :=
    (A.continuous.comp_continuousOn hl).norm.pow 2
  have hi₂ : IntegrableOn (fun s => ‖A (L s)‖^2) (Ioc 0 t) :=
    h2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h' : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ z : Phase, J s z = A (L s) z := by
    filter_upwards [he] with s hs
    exact EventuallyEq.trans hs (p.coeFn_compLpL _).symm
  have hval := integral_ae (μ:=volume.restrict (Ioc 0 t)) (F:=fun s => A (L s))
    (A.integrable_comp hi) hi₂ hm h'
  rw [A.integral_comp_comm hi] at hval
  exact EventuallyEq.trans (p.coeFn_compLpL (∫ s in Ioc 0 t, L s)).symm hval

private theorem continuous_convolution {U : CFlow}
    (hu : Continuous (fun a : ℝ × Space => U a.1 a.2)) {F : ℝ → Space}
    (hc : ContinuousOn F (Ici 0)) (t : ℝ) :
    ContinuousOn (fun s => U (t-s) (F s)) (Icc 0 t) := by
  have h : ContinuousOn (fun s => (t-s,F s)) (Icc 0 t) :=
    (continuous_const.sub continuous_id').continuousOn.prodMk
      (hc.mono (show Icc 0 t ⊆ Ici 0 from fun _ hs => hs.1))
  exact hu.comp_continuousOn h

private theorem propagated_slice (r : Free.Rate) (p : ℂ →L[ℝ] ℝ) (x : Space)
    {H : Representative} {t s : ℝ} (hs : s ≤ t) (he : ∀ᵐ z : Phase, H s z = p (x z)) :
    ∀ᵐ z : Phase, propagated r H t s z = p (Free.flow r (t-s) x z) := by
  filter_upwards [(Flights.shear (t-s)).quasiMeasurePreserving.ae he,
    Free.flow_ae r (t-s) (sub_nonneg.mpr hs) x] with z hz hu
  change H s (Free.shift (t-s) z) = p (x (Free.shift (t-s) z)) at hz
  rw [hu,map_smul,smul_eq_mul,propagated,hz]
  rfl

theorem propagated_ae (r : Free.Rate) (p : ℂ →L[ℝ] ℝ) {F : ℝ → Space}
    (hc : ContinuousOn F (Ici 0)) {H : Representative} (hm : Measurable (Function.uncurry H))
    (he : ∀ s ≥ (0:ℝ), ∀ᵐ z : Phase, H s z = p (F s z)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z : Phase, p ((∫ s in (0:ℝ)..t, Free.flow r (t-s) (F s)) z) =
      ∫ s in Ioc (0:ℝ) t, propagated r H t s z := by
  have hl := continuous_convolution (U:=Free.flow r) (Free.flow_continuous r) hc t
  have hmeas : Measurable (Function.uncurry (propagated r H t)) :=
    (propagated_meas r hm).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  rw [intervalIntegral.integral_of_le ht]
  refine projected_integral p hl hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact propagated_slice r p (F s) hs.2 (he s hs.1.le)

theorem reconstruct_rep (m : Maxwell) (r : Free.Rate) (p : ℂ →L[ℝ] ℝ) (x : Space)
    {F : ℝ → Space} (hc : ContinuousOn F (Ici 0)) {H : Representative}
    (hm : Measurable (Function.uncurry H))
    (he : ∀ s ≥ (0:ℝ), ∀ᵐ z : Phase, H s z = p (F s z)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z : Phase, reconstruct m r p x H t z =
      p (actual m (Free.flow r t x + ∫ s in (0:ℝ)..t, Free.flow r (t-s) (F s)) z) := by
  filter_upwards [propagated_ae r p hc hm he ht,Free.flow_ae r t ht x,
    Lp.coeFn_add (Free.flow r t x) (∫ s in (0:ℝ)..t, Free.flow r (t-s) (F s))] with z hi hu ha
  rw [project,ha,Pi.add_apply,map_add,hi,hu,map_smul,smul_eq_mul]
  rfl

def source (m : Maxwell) (H : Representative) (z : Phase) (s : ℝ) :=
  √(m.value z.2) * H s (forward s z)

theorem reconstruct_trace (m : Maxwell) (r : Free.Rate) (p : ℂ →L[ℝ] ℝ)
    (x : Space) (H : Representative) (z : Phase) {t : ℝ} (ht : 0 ≤ t) :
    reconstruct m r p x H t (forward t z) =
      MemoryPDE.primitive (r.freq z.2) (p (actual m x z)) (source m H z) t := by
  have hv : (forward t z).2 = z.2 := rfl
  rw [reconstruct,shift_back,hv,MemoryPDE.primitive,project,intervalIntegral.integral_of_le ht,
    mul_add,mul_add,← integral_const_mul,← integral_const_mul]
  congr 1
  · ring
  apply integral_congr_ae
  filter_upwards with s
  rw [propagated,shift_forward,hv,source,
    show -r.freq z.2 * (t-s) = -r.freq z.2*t + r.freq z.2*s by ring,Real.exp_add]
  ring

/-- Use the already measurable gain formula with terminal time zero.
Its weight is strictly positive even for s > 0. This avoids replacing
the collision integral by one evaluated on a different representative. -/
theorem trace_gain {r : Free.Rate} (hK : KernelLaw m r K)
    (p : ℂ →L[ℝ] ℝ) (x : Space) {H f : Representative}
    (hm : Measurable (Function.uncurry H)) (hf : Measurable (Function.uncurry f))
    (he : ∀ s ≥ (0:ℝ), ∀ᵐ z : Phase, H s z = p (K (T s x) z))
    (hr : ∀ s ≥ (0:ℝ), ∀ᵐ z : Phase, f s z = p (actual m (T s x) z)) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Ici (0:ℝ)),
      Tracking.linearRhs m f z s + r.freq z.2 * f s (forward s z) = source m H z s := by
  let W := fun s (z : Phase) => exp (-r.freq z.2 * (0-s)) / √(m.value z.2)
  have hw : Measurable (Function.uncurry W) :=
    (((r.measurable.comp measurable_snd.snd).neg.mul
      (measurable_const.sub measurable_fst)).exp.div
        ((MemoryPDE.measurable_maxwell m).comp measurable_snd.snd).sqrt)
  have hj : Measurable (fun a : ℝ × Phase => source m H a.2 a.1) :=
    ((MemoryPDE.measurable_maxwell m).comp measurable_snd.snd).sqrt.mul
      (hm.comp (measurable_fst.prodMk forward_meas))
  have h : ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Ici (0:ℝ)),
      gainRep m r f 0 s z = W s z * source m H z s := by
    apply (Measure.ae_ae_comm (p:=fun s z => gainRep m r f 0 s z = W s z * source m H z s)
      (measurableSet_eq_fun (gain_meas m r hf 0) (hw.mul hj))).mp
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have h1 := hK (T s x) p (f s) (hf.comp measurable_prodMk_left) (hr s hs)
    have h2 : ∀ᵐ y : Phase, 2 * collision m.value (fun w => f s (y.1,w)) y.2 +
        r.freq y.2 * f s y = √(m.value y.2) * H s y := by
      filter_upwards [h1,he s hs] with y hy hy'
      rw [hy,project,hy']
    filter_upwards [(Flights.shear (0-s)).quasiMeasurePreserving.ae h2] with z hz
    exact congrArg (W s z * ·) hz
  filter_upwards [h] with z hz
  filter_upwards [hz] with s hs
  have hw' : W s z ≠ 0 :=
    (div_pos (exp_pos _) (sqrt_pos.mpr (m.value_pos _))).ne'
  have e := mul_left_cancel₀ hw' (show W s z *
      (2 * collision m.value (fun w => f s ((forward s z).1,w)) z.2 +
        r.freq z.2 * f s (forward s z)) = _ from hs)
  rw [forward_eq] at e ⊢
  exact e

/-- A single vector-valued variation-of-constants identity suffices.
No orbit representatives or characteristic equations are hypotheses. -/
theorem of_duhamel
    (hK : KernelLaw m (ModeEnergy.rate m) K)
    (hc : ExactFluid.Semigroup.IsContinuousSemigroup T) (hd : ModeEnergy.Duhamel m T K) :
    linearFlow m T := by
  refine ⟨hc,fun x p => ?_⟩
  let r := ModeEnergy.rate m
  let A : Space →L[ℝ] Ry := p.compLpL 2 volume
  let F : ℝ → Ry := fun t => A (K (T (max 0 t) x))
  have hcont : Continuous F :=
    A.continuous.comp (K.continuous.comp ((hc.continuous x).comp_continuous
      (continuous_const.max continuous_id') (fun _ => le_max_left _ _)))
  obtain ⟨H,hm,hH⟩ := joint hcont
  have he (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ z : Phase, H s z = p (K (T s x) z) := by
    have h := hH s
    unfold F at h
    rw [max_eq_right hs] at h
    exact EventuallyEq.trans h (p.coeFn_compLpL _)
  let f := reconstruct m r p x H
  have hf : Measurable (Function.uncurry f) := reconstruct_meas _ _ _ _ hm
  have hr (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ z : Phase, f s z = p (actual m (T s x) z) := by
    rw [hd s hs]
    exact reconstruct_rep m r p x (F:=fun u => K (T u x))
      (K.continuous.comp_continuousOn (hc.continuous x)) hm he hs
  refine ⟨f,hf,hr,?_⟩
  filter_upwards [lines hcont hm hH,trace_gain (T:=T) hK p x hm hf he hr,
    hr 0 le_rfl] with z hi hg h0
  rw [hc.zero] at h0
  intro b
  have hb : (0:ℝ) ≤ b := b.val_nonneg
  let y := MemoryPDE.primitive (r.freq z.2) (p (actual m x z)) (source m H z)
  have hy (s : ℝ) (hs : 0 ≤ s) : f s (forward s z) = y s :=
    reconstruct_trace m r p x H z hs
  have hi' : IntervalIntegrable (source m H z) volume 0 b :=
    (hi b hb).const_mul _
  have eq : (fun s => -(r.freq z.2 * y s) + source m H z s)
      =ᵐ[volume.restrict (uIoc 0 (b:ℝ))] Tracking.linearRhs m f z := by
    rw [uIoc_of_le hb]
    have hg' := ae_restrict_of_ae_restrict_of_subset
      (show Ioc 0 (b:ℝ) ⊆ Ici 0 from fun _ hs => hs.1.le) hg
    filter_upwards [hg',ae_restrict_mem measurableSet_Ioc] with s hs hs'
    rw [← hs,hy s hs'.1.le]
    change -(r.freq z.2 * y s) + (_ + r.freq z.2 * y s) = _
    ring
  have hp := MemoryPDE.primitive_spec (r.freq z.2) (p (actual m x z)) hi'
  refine ⟨hp.1.congr_ae eq,?_⟩
  rw [← forward_eq,hy b hb,h0,← intervalIntegral.integral_congr_ae_restrict eq]
  exact hp.2

end ExactFluid.SpectralExistence
end
