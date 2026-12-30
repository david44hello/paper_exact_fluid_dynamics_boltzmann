-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralFree
public import ExactFluid.MemoryPDE

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Real ExactFluid.Spectrum
open scoped RealInnerProductSpace ENNReal

namespace Duhamel

abbrev Ry := Lp ℝ 2 (volume : Measure Phase)

theorem integral_pair {μ : Measure ℝ} [IsFiniteMeasure μ] (F : ℝ → Ry)
    (hi : Integrable F μ) {H : ℝ → Phase → ℝ} (hm : Measurable (Function.uncurry H))
    (he : ∀ᵐ s ∂μ, ∀ᵐ z : Phase, H s z = F s z) (w : Ry) :
    ⟪w, ∫ s, F s ∂μ⟫ = ∫ z, (∫ s, H s z ∂μ) * w z := by
  let J := fun p : ℝ × Phase => H p.1 p.2 * w p.2
  have hj : StronglyMeasurable J :=
    (hm.mul ((Lp.stronglyMeasurable w).measurable.comp measurable_snd)).stronglyMeasurable
  have hJI : Integrable J (μ.prod volume) := by
    apply (integrable_prod_iff hj.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [he] with s hs
      apply (L2.integrable_inner (𝕜:=ℝ) w (F s)).congr
      filter_upwards [hs] with z hz
      simp [J,hz,RCLike.inner_apply]
    · apply (hi.norm.const_mul ‖w‖).mono' hj.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards [he] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h1 := (Lp.memLp w).norm
      have h2 := (Lp.memLp (F s)).norm
      let w' : Ry := h1.toLp _
      let f' : Ry := h2.toLp _
      have hw : ‖w'‖ = ‖w‖ := by
        rw [Lp.norm_def,Lp.norm_def, eLpNorm_congr_ae h1.coeFn_toLp,eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      have hf : ‖f'‖ = ‖F s‖ := by
        rw [Lp.norm_def,Lp.norm_def, eLpNorm_congr_ae h2.coeFn_toLp,eLpNorm_norm]
        exact Lp.aestronglyMeasurable _
      have hval : (∫ z, ‖J (s,z)‖) = ⟪w',f'⟫ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hs,h1.coeFn_toLp,h2.coeFn_toLp] with z hz hz' hz''
        unfold J w' f'
        simp only [hz,hz',hz'',RCLike.inner_apply,conj_trivial,norm_mul]
      rw [hval,← hw,← hf]
      exact (le_abs_self _).trans (norm_inner_le_norm (𝕜:=ℝ) w' f')
  have hcom := (innerSL ℝ w).integral_comp_comm hi
  change ⟪w, ∫ s, F s ∂μ⟫ = _
  calc
    _ = ∫ s, ⟪w,F s⟫ ∂μ := hcom.symm
    _ = ∫ s, ∫ z, J (s,z) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with s hs
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hs] with z hz
      simp [J,hz,RCLike.inner_apply]
    _ = _ := by
      rw [← integral_prod J hJI,integral_prod_symm J hJI]
      simp only [J,integral_mul_const]

theorem test {μ : Measure ℝ} [IsFiniteMeasure μ] {F : ℝ → Space}
    (hi : Integrable F μ) {x : Space} (p : ℂ →L[ℝ] ℝ)
    {H : ℝ → Phase → ℝ} (hm : Measurable (Function.uncurry H))
    (he : ∀ᵐ s ∂μ, ∀ᵐ z : Phase, H s z = p (F s z))
    (hx : ∀ᵐ z : Phase, p (x z) = ∫ s, H s z ∂μ) :
    ∀ᵐ z : Phase, p (x z) = p ((∫ s, F s ∂μ) z) := by
  let A : Space →L[ℝ] Ry := p.compLpL 2 volume
  have he' : ∀ᵐ s ∂μ, ∀ᵐ z : Phase, H s z = A (F s) z := by
    filter_upwards [he] with s hs
    exact EventuallyEq.trans hs (p.coeFn_compLpL _).symm
  have h : A x = A (∫ s, F s ∂μ) := by
    apply ext_inner_left ℝ
    intro w
    rw [← A.integral_comp_comm hi,integral_pair _ (A.integrable_comp hi) hm he' w,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx,p.coeFn_compLpL x] with z hz heq
    change ⟪w z, (p.compLpL 2 volume x) z⟫ = _
    simp [RCLike.inner_apply,heq,hz]
  filter_upwards [p.coeFn_compLpL x,p.coeFn_compLpL (∫ s, F s ∂μ)] with z hz hz'
  exact hz.symm.trans ((congrArg (fun y : Ry => y z) h).trans hz')

/-- The static velocity identity relating the gain kernel to the actual
linearized collision. It is evaluated on each measurable representative. -/
def KernelLaw (m : Maxwell) (r : Free.Rate) (K : Space →L[ℂ] Space) : Prop :=
  ∀ x : Space, ∀ p : ℂ →L[ℝ] ℝ, ∀ f : State, Measurable f →
    (∀ᵐ z : Phase, f z = p (actual m x z)) →
    ∀ᵐ z : Phase, 2 * collision m.value (fun w => f (z.1,w)) z.2 + r.freq z.2 * f z =
      p (actual m (K x) z)

def gainRep (m : Maxwell) (r : Free.Rate) (f : Representative) (t s : ℝ) (z : Phase) :=
  let y := Free.shift (t-s) z
  exp (-r.freq z.2*(t-s)) / √(m.value z.2) *
    (2 * collision m.value (fun w => f s (y.1,w)) y.2 + r.freq y.2 * f s y)

private theorem measurable_collision {α : Type*} [MeasurableSpace α]
    {f g : α × Velocity → ℝ} (hf : Measurable f) (hg : Measurable g)
    {v : α → Velocity} (hv : Measurable v) :
    Measurable (fun a => collision (fun w => f (a,w)) (fun w => g (a,w)) (v a)) := by
  let _ : SFinite uniformSphere := MemoryPDE.sphere_sfinite
  have hr (u : α × Velocity → ℝ) (hu : Measurable u) :
      Measurable (fun a => collisionRate (fun w => u (a,w)) (v a)) := by
    unfold collisionRate
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    fun_prop
  have ha : Measurable (fun a => gain (fun w => f (a,w)) (fun w => g (a,w)) (v a)) := by
    unfold gain
    apply Measurable.const_mul
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    fun_prop
  exact ha.sub ((((hf.comp (measurable_id.prodMk hv)).mul (hr g hg)).add
    ((hg.comp (measurable_id.prodMk hv)).mul (hr f hf))).div_const _)

theorem gain_meas (m : Maxwell) (r : Free.Rate) {f : Representative}
    (hf : Measurable (Function.uncurry f)) (t : ℝ) :
    Measurable (Function.uncurry (gainRep m r f t)) := by
  let y := fun z : ℝ × Phase => Free.shift (t-z.1) z.2
  have hy : Measurable y :=
    Free.shift_joint.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hm : Measurable m.value := by unfold Maxwell.value; fun_prop
  have hcoll := measurable_collision
    (show Measurable (fun z : (ℝ × Phase) × Velocity => m.value z.2) from hm.comp measurable_snd)
    (show Measurable (fun z : (ℝ × Phase) × Velocity => f z.1.1 ((y z.1).1,z.2)) from
      hf.comp (measurable_fst.fst.prodMk ((hy.fst.comp measurable_fst).prodMk measurable_snd)))
    hy.snd
  exact ((((r.measurable.comp measurable_snd.snd).neg.mul
    (measurable_const.sub measurable_fst)).exp.div (hm.comp measurable_snd.snd).sqrt).mul
    ((measurable_const.mul hcoll).add
      ((r.measurable.comp hy.snd).mul (hf.comp (measurable_fst.prodMk hy)))))

theorem project (m : Maxwell) (p : ℂ →L[ℝ] ℝ) (x : Space) (z : Phase) :
    p (actual m x z) = √(m.value z.2) * p (x z) := by
  change p (√(m.value z.2) • x z) = _
  rw [map_smul,smul_eq_mul]

theorem travel_eq (t s : ℝ) (z : Phase) :
    travel (Free.shift t z).1 z.2 s = (Free.shift (t-s) z).1 := by
  funext i
  change z.1 i + (((-t)*z.2 i : ℝ) : AddCircle (1:ℝ)) + ↑(s*z.2 i) =
    z.1 i + (((-(t-s))*z.2 i : ℝ) : AddCircle (1:ℝ))
  rw [add_assoc,← AddCircle.coe_add]
  ring_nf

theorem terminal (t : ℝ) (z : Phase) : travel (Free.shift t z).1 z.2 t = z.1 := by
  rw [travel_eq,sub_self]
  funext i
  simp [Free.shift,Flights.move,Flights.fold]

theorem scalar_mild {m : Maxwell} {f : Representative} (r : Free.Rate)
    (h : integrates f (Tracking.linearRhs m f)) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z : Phase, f t z / √(m.value z.2) =
      exp (-r.freq z.2*t) * (f 0 (Free.shift t z) / √(m.value z.2)) +
        ∫ s in (0:ℝ)..t, gainRep m r f t s z := by
  filter_upwards [(Flights.shear t).quasiMeasurePreserving.ae h] with z hz
  let y := Free.shift t z
  let d := Tracking.linearRhs m f y
  let u := fun s => f s (travel y.1 z.2 s,z.2)
  have hi : IntervalIntegrable d volume 0 t := (hz ⟨t,ht⟩).1
  have hu (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) : u s = f 0 y + ∫ v in (0:ℝ)..s, d v := by
    rw [uIcc_of_le ht] at hs
    exact (hz ⟨s,hs.1⟩).2
  have he := MemoryPDE.integrating_factor (r.freq z.2) hi hu
  have he' : u t = f t z := by unfold u y; rw [terminal]
  rw [he',Memory.weight,sub_zero] at he
  rw [he,add_div,mul_div_assoc,← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have hvel (a : ℝ) : (Free.shift a z).2 = z.2 := rfl
  simp only [Memory.weight,d,Tracking.linearRhs,u,y,gainRep,hvel,travel_eq]
  rw [mul_div_right_comm]
  rfl

theorem gain_eq {m : Maxwell} {r : Free.Rate} {K : Space →L[ℂ] Space}
    (hK : KernelLaw m r K) (x : Space) (p : ℂ →L[ℝ] ℝ) {f : Representative}
    (hf : Measurable (Function.uncurry f)) {t s : ℝ} (hst : s ≤ t)
    (hx : ∀ᵐ z : Phase, f s z = p (actual m x z)) :
    ∀ᵐ z : Phase, gainRep m r f t s z = p (Free.flow r (t-s) (K x) z) := by
  have he := hK x p (f s) (hf.comp measurable_prodMk_left) hx
  filter_upwards [(Flights.shear (t-s)).quasiMeasurePreserving.ae he,
    Free.flow_ae r (t-s) (sub_nonneg.mpr hst) (K x)] with z hz hz'
  change 2 * collision m.value (fun w => f s ((Free.shift (t-s) z).1,w))
    (Free.shift (t-s) z).2 + r.freq (Free.shift (t-s) z).2 * f s (Free.shift (t-s) z)
      = p (actual m (K x) (Free.shift (t-s) z)) at hz
  dsimp only [gainRep]
  rw [hz,project,hz',map_smul,smul_eq_mul]
  change _ / √(m.value z.2) * (√(m.value z.2)*_) = _
  rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr (m.value_pos _)).ne']
  rfl

theorem initial_point {m : Maxwell} {r : Free.Rate} {T : Flow} (hT : linearFlow m T)
    {t : ℝ} (ht : 0 ≤ t) (x : Space) (p : ℂ →L[ℝ] ℝ) {f : Representative}
    (hrep : ∀ s ≥ 0, ∀ᵐ z : Phase, f s z = p (actual m (T s x) z))
    (hint : integrates f (Tracking.linearRhs m f)) :
    ∀ᵐ z : Phase, p ((T t x - Free.flow r t x) z) =
      ∫ s in Ioc 0 t, gainRep m r f t s z := by
  have h₀ := hrep 0 le_rfl
  rw [hT.1.zero] at h₀
  filter_upwards [scalar_mild r hint ht,hrep t ht,(Flights.shear t).quasiMeasurePreserving.ae h₀,
    Free.flow_ae r t ht x,Lp.coeFn_sub (T t x) (Free.flow r t x)] with z he hz h0 hu hd
  change f 0 (Free.shift t z) = p (actual m x (Free.shift t z)) at h0
  rw [hz,h0,project,project,show (Free.shift t z).2 = z.2 from rfl] at he
  have hp := (sqrt_pos.mpr (m.value_pos z.2)).ne'
  rw [mul_div_cancel_left₀ _ hp,mul_div_cancel_left₀ _ hp,
    intervalIntegral.integral_of_le ht] at he
  rw [hd,Pi.sub_apply,hu,map_sub,map_smul,smul_eq_mul,he,Free.shift,add_sub_cancel_left]

theorem time_integrable {T : Flow} (h : Semigroup.IsContinuousSemigroup T)
    (r : Free.Rate) (K : Space →L[ℂ] Space) (x : Space) (t : ℝ) :
    IntegrableOn (fun s => Free.flow r (t-s) (K (T s x))) (Ioc 0 t) := by
  have h₁ : ContinuousOn (fun s => K (T s x)) (Icc 0 t) :=
    K.continuous.comp_continuousOn ((h.continuous x).mono
      (show Icc 0 t ⊆ Ici 0 from fun _ hs => hs.1))
  have h₂ : ContinuousOn (fun s => (t-s,K (T s x))) (Icc 0 t) :=
    (continuous_const.sub continuous_id').continuousOn.prodMk h₁
  exact ((Free.flow_continuous r).comp_continuousOn h₂).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem projected {m : Maxwell} {r : Free.Rate} {K : Space →L[ℂ] Space}
    (hK : KernelLaw m r K) {T : Flow} (hT : linearFlow m T) {t : ℝ} (ht : 0 ≤ t)
    (x : Space) (p : ℂ →L[ℝ] ℝ) :
    ∀ᵐ z : Phase, p ((T t x - Free.flow r t x) z) =
      p ((∫ s in (0:ℝ)..t, Free.flow r (t-s) (K (T s x))) z) := by
  obtain ⟨f,hf,hrep,hint⟩ := hT.2 x p
  have hi := time_integrable hT.1 r K x t
  have he : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ∀ᵐ z : Phase,
      gainRep m r f t s z = p (Free.flow r (t-s) (K (T s x)) z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact gain_eq hK (T s x) p hf hs.2 (hrep s hs.1.le)
  rw [intervalIntegral.integral_of_le ht]
  exact test (μ:=volume.restrict (Ioc 0 t)) (x:=T t x - Free.flow r t x)
    (F:=fun s => Free.flow r (t-s) (K (T s x))) hi p (gain_meas m r hf t) he
    (initial_point hT ht x p hrep hint)

/-- Both real coordinates of the mild formula on the exact space Y. -/
theorem identity {m : Maxwell} {r : Free.Rate} {K : Space →L[ℂ] Space}
    (hK : KernelLaw m r K) {T : Flow} (hT : linearFlow m T) (t : ℝ) (ht : 0 ≤ t)
    (x : Space) :
    T t x = Free.flow r t x + ∫ s in (0:ℝ)..t, Free.flow r (t-s) (K (T s x)) := by
  rw [← sub_eq_iff_eq_add']
  apply Lp.ext
  filter_upwards [projected hK hT ht x Complex.reCLM, projected hK hT ht x Complex.imCLM]
    with z hz hz'
  exact Complex.ext hz hz'

/-- The Grad representation as a velocity identity, independent of the
torus, the time variable, and any semigroup estimates. -/
def VelocityLaw (m : Maxwell) (r : Free.Rate) (k : Velocity → Velocity → ℂ) : Prop :=
  ∀ x : Velocity → ℂ, MemLp x 2 volume → ∀ p : ℂ →L[ℝ] ℝ,
    ∀ f : Velocity → ℝ, Measurable f →
    (∀ᵐ v : Velocity, f v = p (↑(√(m.value v)) * x v)) →
    ∀ᵐ v : Velocity, 2 * collision m.value f v + r.freq v * f v =
      p (↑(√(m.value v)) * ∫ w, k v w * x w)

theorem of_velocity {m : Maxwell} {r : Free.Rate} {k : Velocity → Velocity → ℂ}
    {K : Space →L[ℂ] Space} (hK : Flights.Acts K k) (hv : VelocityLaw m r k) :
    KernelLaw m r K := by
  intro x p f hf hx
  have hi : Integrable (fun z : Phase => ‖x z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable x
  have hm : Measurable m.value := by unfold Maxwell.value; fun_prop
  have hc := measurable_collision
    (show Measurable (fun z : Phase × Velocity => m.value z.2) from hm.comp measurable_snd)
    (show Measurable (fun z : Phase × Velocity => f (z.1.1,z.2)) from
      hf.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_snd
  have hright : Measurable (fun z => p (actual m (K x) z)) :=
    p.continuous.measurable.comp (((hm.comp measurable_snd).sqrt.complex_ofReal).mul
      (Lp.stronglyMeasurable (K x)).measurable)
  have hleft := (measurable_const (a:=(2:ℝ))).mul hc
  refine (Measure.ae_prod_iff_ae_ae (μ:=(volume : Measure Box)) (ν:=(volume : Measure Velocity))
    (p:=fun z => 2 * collision m.value (fun w => f (z.1,w)) z.2 + r.freq z.2 * f z =
      p (actual m (K x) z))
    (measurableSet_eq_fun (hleft.add ((r.measurable.comp measurable_snd).mul hf)) hright)).mpr ?_
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod
    (μ:=(volume : Measure Box)) (ν:=(volume : Measure Velocity))
    (p:=fun z => f z = p (actual m x z)) hx,
    Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Box)) (ν:=(volume : Measure Velocity))
    (p:=fun z => K x z = ∫ w, k z.2 w * x (z.1,w)) (hK x)] with a ha ha' hk
  have hl : MemLp (fun v => x (a,v)) 2 volume := (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable x).measurable.comp measurable_prodMk_left).aestronglyMeasurable)).mpr ha
  filter_upwards [hv _ hl p _ (hf.comp measurable_prodMk_left) ha',hk] with v he he'
  rw [actual,he']
  exact he

end Duhamel
end ExactFluid.SpectralSplit
end
