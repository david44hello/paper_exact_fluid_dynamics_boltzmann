-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedForms

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Local Gaussian energy directly from the velocity gap. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {E : Evolution K}
variable {γ ε l t A B : ℝ} {g : Density}

def energyAt (ε l s : ℝ) (x : Velocity) (g : Density) (p : Point) :=
  Real.exp (2*l*s) * (shiftY ε x g p)^2

def moving (x : Velocity) (p : Point) (s : ℝ) : Point :=
  (x + (flow s p).1, p.2)

theorem moving_eq (x : Velocity) (p : Point) (s : ℝ) :
    moving x p s = flow s (x+p.1,p.2) := by simp [moving, flow, add_assoc]

theorem energy_eq (ε l s : ℝ) (x : Velocity) (g : Density) (p : Point) :
    energyAt ε l s x g (flow s p) = trackW l ε p.1 p.2 s * g (moving x p s)^2 := by
  rw [trackW_eq l ε p s]
  unfold energyAt shiftY moving
  rw [mul_pow, ← mul_assoc]
  rfl

theorem along_balance (E : Evolution K) (hg : Measurable g) (hb : ∀ z, |g z| ≤ A)
    (hl : 0 < l) (he : 0 < ε) (ht : 0 ≤ t)
    (hgap : ∀ v, 2*l + 2*ε*‖v‖ ≤ 2*γ*nu m v) (x : Velocity)
    (hB : ∀ s ∈ Icc 0 t, ∀ z, |E.S g s z| ≤ B) (p : Point) :
    let J := fun s => work K ε l s x (E.S g s) (flow s p)
    let D := fun s => drag m γ ε l s x (E.S g s) (flow s p)
    Integrable D (volume.restrict (Ioc 0 t)) ∧
    energyAt ε l t x (E.S g t) (flow t p) + (∫ s in Ioc (0:ℝ) t, D s) ≤
      energyAt ε l 0 x g p + (∫ s in Ioc (0:ℝ) t, J s) := by
  let y := fun s => E.S g s (moving x p s)
  let u := fun s => gainX K (E.S g s) (moving x p s)
  let a := nu m p.2
  let w := trackW l ε p.1 p.2
  have hz : Measurable (moving x p) := by unfold moving flow; fun_prop
  have hm := E.measurable g hg ⟨A,hb⟩
  have my : Measurable y := hm.comp (measurable_id.prodMk hz)
  have mu : Measurable u := gain_meas K hm hz
  have hy (s : ℝ) (hs : 0 ≤ s) :
      y s = g (x+p.1,p.2) + ∫ r in (0:ℝ)..s, -(a*y r)+u r := by
    simp only [y,u,moving_eq]
    exact integrated_orbit hg hb E hs _
  have hy0 : y 0 = g (x+p.1,p.2) := by simpa using hy 0 le_rfl
  have hs (s : ℝ) (h : s ∈ Icc 0 t) : |y s| ≤ B := hB _ h _
  have hpos := (abs_nonneg _).trans (hs t ⟨ht,le_rfl⟩)
  have hu (s : ℝ) (h : s ∈ Icc 0 t) : |u s| ≤ K.L*B := gain_bound K hpos (hB s h) _
  have hi : IntervalIntegrable (fun s => -(a*y s)+u s) volume 0 t :=
    ((interval_bounded ht my hs).const_mul a).neg.add (interval_bounded ht mu hu)
  have hw : Continuous w := by unfold w trackW logW; fun_prop
  have hj : IntervalIntegrable (fun s => 2*w s*(y s*u s)) volume 0 t := by
    have hq := interval_bounded ht (my.mul mu) (A := B*(K.L*B)) (fun s h => by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_mul (hs _ h) (hu _ h) (abs_nonneg _) hpos)
    exact hq.continuousOn_mul ((continuous_const.mul hw).continuousOn)
  have hd : IntervalIntegrable (fun s => 2*(1-γ)*w s*(a*y s^2)) volume 0 t := by
    have hq := interval_bounded ht (my.pow_const 2) (A := B^2) (fun s h => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs _ h) _)
    exact (hq.const_mul a).continuousOn_mul ((continuous_const.mul hw).continuousOn)
  have heq := track_energy hl he ht p.1 p.2 (hgap p.2) y u hi
    (fun s h => by rw [hy0]; exact hy s h) hj hd
  have hD (s : ℝ) : drag m γ ε l s x (E.S g s) (flow s p) =
      2*(1-γ)*w s*(a*y s^2) := by unfold w; rw [trackW_eq l ε p]; rfl
  have hJ (s : ℝ) : work K ε l s x (E.S g s) (flow s p) =
      2*w s*(y s*u s) := by unfold w; rw [trackW_eq l ε p]; rfl
  have h0 : energyAt ε l 0 x g p = trackW l ε p.1 p.2 0 * y 0^2 := by
    rw [hy0]
    simpa only [moving, show flow 0 p = p by simp [flow]] using energy_eq ε l 0 x g p
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht] at heq
  simp only [hD, hJ, h0, energy_eq ε l t x (E.S g t)]
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hd, heq⟩

theorem work_integrable (E : Evolution K) (hg : Measurable g) (hb : ∀ z, |g z| ≤ A)
    (hl : 0 < l) (he : 0 < ε) (x : Velocity)
    (hB : ∀ s ∈ Icc 0 t, ∀ z, |E.S g s z| ≤ B) :
    Integrable (fun a : Point × ℝ => work K ε l a.2 x (E.S g a.2) (flow a.2 a.1))
      ((volume : Measure Point).prod (volume.restrict (Ioc 0 t))) := by
  have hm := E.measurable g hg ⟨A,hb⟩
  have hz : Measurable (fun a : Point × ℝ => moving x a.1 a.2) := by unfold moving flow; fun_prop
  have hy := hm.comp (measurable_snd.prodMk hz)
  have hu := gain_meas K (g := fun a : Point × ℝ => E.S g a.2)
    (hm.comp (measurable_fst.snd.prodMk measurable_snd)) hz
  refine ((space_time_weight (μ := volume.restrict (Ioc 0 t)) he).const_mul
    (2 * Real.exp (2*l*t) * (B*(K.L*B)))).mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (Measurable.mul
      (by unfold flow; fun_prop) (hy.mul hu))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with a ha
  have hs : a.2 ∈ Icc 0 t := Ioc_subset_Icc_self ha
  have hpos := (abs_nonneg _).trans (hB _ hs a.1)
  have hL := K.pos
  have hq := mul_le_mul (hB _ hs (moving x a.1 a.2))
    (gain_bound K hpos (hB _ hs) (moving x a.1 a.2)) (abs_nonneg _) hpos
  rw [← abs_mul] at hq
  rw [Real.norm_eq_abs, work, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ 2 * (Real.exp (2*l*a.2) * (ρ ε (flow a.2 a.1))^2))]
  refine (mul_le_mul (b := 2*(Real.exp (2*l*t) * (ρ ε (flow a.2 a.1))^2))
    ?_ hq (abs_nonneg _) (by positivity)).trans_eq ?_
  · gcongr
    exact hs.2
  · ring

theorem energy_integrable (he : 0 < ε) (l t : ℝ) (x : Velocity)
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ A) :
    Integrable (energyAt ε l t x g) :=
  (shift_mem he x hg hb).integrable_sq.const_mul _

theorem energy_le (E : Evolution K) (hg : Measurable g) (hb : ∀ z, |g z| ≤ A)
    (hl : 0 < l) (he : 0 < ε) (ht : 0 ≤ t) (hγ : γ < 1) (H : Dissipative K γ)
    (hgap : ∀ v, 2*l + 2*ε*‖v‖ ≤ 2*γ*nu m v) (x : Velocity) :
    (∫ p, energyAt ε l t x (E.S g t) p) ≤ ∫ p, energyAt ε l 0 x g p := by
  obtain ⟨B,hB⟩ := E.bounded g hg ⟨A,hb⟩ t ht
  let J := fun p s => work K ε l s x (E.S g s) (flow s p)
  let D := fun p s => drag m γ ε l s x (E.S g s) (flow s p)
  have hm := E.measurable g hg ⟨A,hb⟩
  have hz : Measurable (fun a : Point × ℝ => moving x a.1 a.2) := by unfold moving flow; fun_prop
  have md : Measurable (Function.uncurry D) := by
    have hy := hm.comp (measurable_snd.prodMk hz)
    exact Measurable.mul (by unfold flow; fun_prop)
      (((measurable_nu m).comp measurable_fst.snd).mul (hy.pow_const 2))
  have hd (p : Point) (s : ℝ) : 0 ≤ D p s := by
    have hn := (frequency m).nu_pos (flow s p).2
    have hv := sub_pos.mpr hγ
    unfold D drag
    positivity
  have hpt := along_balance E hg hb hl he ht hgap x hB
  rw [← (flow_preserving t).integral_comp (flow_embedding t)]
  refine integrated_comparison (J := J) (D := D) (μ := volume.restrict (Ioc (0:ℝ) t))
    (energy_integrable he _ _ _ hg hb)
    ((flow_preserving t).integrable_comp_of_integrable
      (energy_integrable he _ _ _ (meas_orbit E hg hb t) (hB t ⟨ht,le_rfl⟩)))
    (work_integrable E hg hb hl he x hB) md hd (fun p => (hpt p).1) (fun p => (hpt p).2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  intro hj hd'
  have hp := flow_preserving s
  have hq := flow_embedding s
  have ij : Integrable (work K ε l s x (E.S g s)) := (hp.integrable_comp_emb hq).mp hj
  have id : Integrable (drag m γ ε l s x (E.S g s)) := (hp.integrable_comp_emb hq).mp hd'
  unfold J D
  rw [hp.integral_comp hq, hp.integral_comp hq]
  exact slice_gap hγ H ε l s x (meas_orbit E hg hb s) (hB _ (Ioc_subset_Icc_self hs)) ij id

theorem energy_norm {y : Y} (x : Velocity) (l t : ℝ)
    (hy : ⇑y =ᵐ[volume] shiftY ε x g) :
    (∫ p, energyAt ε l t x g p) = Real.exp (2*l*t) * ‖y‖^2 := by
  unfold energyAt
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hy] with p hp
  rw [hp, Real.inner_apply, sq]

/-- Local Gaussian energy decay for the Borel evolution, obtained without
a domain approximation or a Gaussian semigroup existence hypothesis. -/
theorem local_norm (E : Evolution K) (hg : Measurable g) (hb : ∀ z, |g z| ≤ A)
    (hl : 0 < l) (he : 0 < ε) (ht : 0 ≤ t) (hγ : γ < 1) (H : Dissipative K γ)
    (hgap : ∀ v, 2*l + 2*ε*‖v‖ ≤ 2*γ*nu m v) (x : Velocity) {y₀ y : Y}
    (h₀ : ⇑y₀ =ᵐ[volume] shiftY ε x g)
    (hy : ⇑y =ᵐ[volume] shiftY ε x (E.S g t)) :
    ‖y‖ ≤ Real.exp (-l*t) * ‖y₀‖ := by
  have h := energy_le E hg hb hl he ht hγ H hgap x
  rw [energy_norm x l t hy, energy_norm x l 0 h₀, mul_zero, Real.exp_zero, one_mul,
    show 2*l*t = l*t + l*t by ring, Real.exp_add, ← sq, ← mul_pow] at h
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
  exact le_of_sq_le_sq h (norm_nonneg _)

theorem rates (m : Maxwell) (hγ : 0 < γ) :
    ∃ b > (0:ℝ), ∀ ε ≤ b, ∀ v, 2*b + 2*ε*‖v‖ ≤ 2*γ*nu m v := by
  let F := frequency m
  refine ⟨γ*F.c/2,half_pos (mul_pos hγ F.pos),?_⟩
  intro ε he v
  have hbr : ‖v‖ ≤ bracket v := Real.le_sqrt_of_sq_le (by linarith)
  have hlo := (mul_le_mul_of_nonneg_left hbr F.pos.le).trans (F.lower v)
  linarith only [mul_le_mul_of_nonneg_left (F.min_rate v) hγ.le,
    mul_le_mul_of_nonneg_left hlo hγ.le, mul_le_mul_of_nonneg_right he (norm_nonneg v)]

theorem Grad.mass_decay (H : Grad K) (E : Evolution K) : LocalEstimate E := by
  obtain ⟨γ,hγ,hγ',hd⟩ := H.coercive
  obtain ⟨b,hb,hh⟩ := rates m hγ
  refine ⟨b,hb,b,hb,?_⟩
  intro ε he hs
  refine ⟨‖(ρ_mem he).toLp _‖^2,sq_nonneg _,?_⟩
  intro g A hg ha h t ht x
  obtain ⟨C,hC⟩ := E.bounded g hg ⟨A,h⟩ t ht
  let y₀ : Y := (shift_mem he x hg h).toLp _
  let ht' := shift_mem he x (meas_orbit E hg h t) (hC t ⟨ht,le_rfl⟩)
  let y : Y := ht'.toLp _
  have h₀ : ⇑y₀ =ᵐ[volume] shiftY ε x g := (shift_mem he x hg h).coeFn_toLp
  have hy : ⇑y =ᵐ[volume] shiftY ε x (E.S g t) := ht'.coeFn_toLp
  obtain ⟨hi,hb'⟩ := mass_bound he hy
  refine ⟨hi,hb'.trans ?_⟩
  have hn := local_norm E hg h hb he ht hγ' hd (hh ε hs) x h₀ hy
  have hx := hn.trans (mul_le_mul_of_nonneg_left (Y_bound he h₀ ha h) (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (by ring)

end
end ExactFluid.DampedCore
