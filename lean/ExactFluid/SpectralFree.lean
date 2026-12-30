-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralEvolution

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Real ExactFluid.Spectrum
open scoped ENNReal

namespace Free

structure Rate where
  freq : Velocity → ℝ
  measurable : Measurable freq
  nonneg : ∀ v, 0 ≤ freq v

variable (p : Rate)

def decay (t : ℝ) (z : Phase) := exp (-p.freq z.2 * max 0 t)
def value (t : ℝ) (x : Space) (z : Phase) := decay p t z • x z

theorem value_meas (t : ℝ) (x : Space) : Measurable (value p t x) := by
  have hm := p.measurable
  have hx := (Lp.stronglyMeasurable x).measurable
  unfold value decay
  fun_prop

theorem contract (t : ℝ) (x : Space) (z : Phase) : ‖value p t x z‖ ≤ ‖x z‖ := by
  rw [value, norm_smul, decay, Real.norm_of_nonneg (exp_pos _).le]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (p.nonneg _)) (le_max_left _ _))

theorem mem (t : ℝ) (x : Space) : MemLp (value p t x) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (value_meas p t x).aestronglyMeasurable).mpr
  apply (sq_integrable x).mono' ((value_meas p t x).norm.pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (contract p t x z) 2

def damp (t : ℝ) (x : Space) : Space := (mem p t x).toLp _
theorem damp_eq (t : ℝ) (x : Space) : ⇑(damp p t x) =ᵐ[volume] value p t x :=
  (mem p t x).coeFn_toLp

def multiplier (t : ℝ) : Space →L[ℂ] Space :=
  let L : Space →ₗ[ℂ] Space := {
    toFun := damp p t
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [damp_eq p t (x+y),damp_eq p t x,damp_eq p t y,Lp.coeFn_add x y,
        Lp.coeFn_add (damp p t x) (damp p t y)] with z he hx hy h₁ h₂
      simp only [he,h₂,Pi.add_apply,hx,hy,value,h₁,smul_add]
    map_smul' := by
      intro a x
      apply Lp.ext
      filter_upwards [damp_eq p t (a • x),damp_eq p t x,Lp.coeFn_smul a x,
        Lp.coeFn_smul a (damp p t x)] with z he hx h₁ h₂
      simp only [RingHom.id_apply,he,h₂,Pi.smul_apply,hx,value,h₁]
      exact smul_comm _ _ _ }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [damp_eq p t x] with z hz
    exact (congrArg norm hz).le.trans (contract p t x z)

theorem multiplier_le (t : ℝ) (x : Space) : ‖multiplier p t x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [damp_eq p t x] with z hz
  exact (congrArg norm hz).le.trans (contract p t x z)

theorem strong (x : Space) : Continuous fun t => multiplier p t x := by
  rw [continuous_iff_continuousAt]
  intro t
  let F : ℝ → Phase → ℝ := fun s z => ‖value p s x z - value p t x z‖^2
  have h : Tendsto (fun s => ∫ z, F s z) (𝓝 t) (𝓝 (∫ _z : Phase, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 4*‖x z‖^2)
      (Eventually.of_forall fun s =>
        (((value_meas p s x).sub (value_meas p t x)).norm.pow_const _).aestronglyMeasurable)
      ?_ ((sq_integrable x).const_mul 4) ?_
    · filter_upwards with s
      filter_upwards with z
      unfold F
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : ‖value p s x z - value p t x z‖ ≤ 2 * ‖x z‖ :=
        (norm_sub_le _ _).trans (by linarith [contract p s x z, contract p t x z])
      apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      rw [mul_pow]; norm_num
    · filter_upwards with z
      have hc : Continuous (fun s => F s z) := by unfold F value decay; fun_prop
      simpa [F] using hc.tendsto t
  rw [integral_zero] at h
  have hs : Tendsto (fun s => ‖multiplier p s x - multiplier p t x‖^2) (𝓝 t) (𝓝 0) := by
    apply h.congr
    intro s
    rw [norm_sq]
    apply integral_congr_ae
    filter_upwards [damp_eq p s x,damp_eq p t x,Lp.coeFn_sub (damp p s x) (damp p t x)]
      with z hz ht he
    change F s z = ‖(damp p s x - damp p t x) z‖^2
    rw [he,Pi.sub_apply,hz,ht]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _),sqrt_zero] using hs.sqrt

theorem joint : Continuous (fun z : ℝ × Space => multiplier p z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h₁ : Tendsto (fun w : ℝ × Space => dist w.2 z.2) (𝓝 z) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (continuous_snd.tendsto z)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp (((strong p z.2).comp continuous_fst).tendsto z)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hsum := h₁.add h₂
  rw [zero_add] at hsum
  apply squeeze_zero (fun _ => dist_nonneg) _ hsum
  intro w
  apply (dist_triangle _ (multiplier p w.1 z.2) _).trans
  apply add_le_add_left
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact multiplier_le p _ _

def shift (t : ℝ) (z : Phase) : Phase := (Flights.move z.1 t z.2,z.2)

theorem shift_joint : Continuous (Function.uncurry shift) := by
  change Continuous (fun z : ℝ × Phase => (Flights.move z.2.1 z.1 z.2.2,z.2.2))
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd.snd
  change Continuous (fun z : ℝ × Phase =>
    z.2.1 i + (((-z.1) * z.2.2 i : ℝ) : AddCircle (1:ℝ)))
  exact (by fun_prop : Continuous (fun z : ℝ × Phase => z.2.1 i)).add
    ((AddCircle.continuous_mk' (1:ℝ)).comp
      (by fun_prop : Continuous (fun z : ℝ × Phase => (-z.1) * z.2.2 i)))

def shiftMap (t : ℝ) : C(Phase,Phase) :=
  ⟨shift t, shift_joint.comp (continuous_const.prodMk continuous_id')⟩

def flow : CFlow := fun t =>
  (Lp.compMeasurePreservingₗᵢ ℂ (shift t) (Flights.shear t)).toContinuousLinearMap.comp
    (multiplier p t)

theorem flow_continuous : Continuous (fun z : ℝ × Space => flow p z.1 z.2) := by
  have hm : Continuous shiftMap := ContinuousMap.continuous_of_continuous_uncurry _ shift_joint
  have _ : SigmaCompactSpace Phase := inferInstance
  have _ : BorelSpace Phase := inferInstance
  have _ : Measure.InnerRegularCompactLTTop (volume : Measure Phase) := inferInstance
  have _ : IsLocallyFiniteMeasure (volume : Measure Phase) := inferInstance
  exact (joint p).compMeasurePreservingLp (μ:= (volume : Measure Phase)) (hm.comp continuous_fst)
    (fun z => Flights.shear z.1) (by norm_num)

theorem flow_ae (t : ℝ) (ht : 0 ≤ t) (x : Space) :
    ∀ᵐ z : Phase, flow p t x z =
      exp (-p.freq z.2*t) • x (Flights.move z.1 t z.2,z.2) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving (damp p t x) (Flights.shear t),
    (Flights.shear t).quasiMeasurePreserving.ae (damp_eq p t x)] with z hz he
  exact hz.trans (he.trans (by simp [value,decay,ht]))

end Free
end ExactFluid.SpectralSplit
end
