-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.VelocityRowsKernel

/-! Version 1.00. Pass the undamped gap from the multiplication domain to the form domain. -/
@[expose] public section
noncomputable section
namespace ExactFluid.VelocityRows
open MeasureTheory Set Filter Topology MemoryPDE DampedCore
open scoped ENNReal RealInnerProductSpace

variable {m : Maxwell} {f : Profile} {D d : ℝ}

theorem loss_cut_bound (m : Maxwell) (hb : ∀ v, |f v| ≤ D) (n : ℕ) :
    ∃ B, ∀ v, |nu m v * cut f n v| ≤ B := by
  obtain ⟨C,hC,hν⟩ := nu_upper m
  have hD := (abs_nonneg _).trans (hb 0)
  refine ⟨C * (1+(n : ℝ)^2) * D, fun v => ?_⟩
  rw [abs_mul, abs_of_pos ((frequency m).nu_pos v)]
  by_cases hv : ‖v‖ ≤ (n : ℝ)
  · refine mul_le_mul ((hν v).trans ?_) ((cut_abs f n v).trans (hb v))
      (abs_nonneg _) (by positivity)
    gcongr
  · have he : v ∉ Metric.closedBall (0 : Velocity) (n : ℝ) := by
      simpa [Metric.mem_closedBall] using hv
    rw [cut, indicator_of_notMem he, abs_zero, mul_zero]
    positivity

private theorem energy_cut_le (m : Maxwell) (f : Profile) (n : ℕ) (v : Velocity) :
    collisionEnergy m (cut f n) v ≤ collisionEnergy m f v := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (cut_abs f n v) 2
  rw [sq_abs,sq_abs] at h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ((frequency m).nu_pos _).le)
    (sq_nonneg _)

private theorem energy_cut_int (hf : Measurable f) (hi : Integrable (collisionEnergy m f))
    (n : ℕ) : Integrable (collisionEnergy m (cut f n)) := by
  have hm : Measurable (collisionEnergy m (cut f n)) :=
    ((measurable_const.div (measurable_poly 2)).pow_const 2).mul
      ((measurable_nu m).mul ((cut_meas hf n).pow_const 2))
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (collisionEnergy_nonneg _ _ _)]
  exact energy_cut_le m f n v

private theorem energy_limit (hf : Measurable f) (hi : Integrable (collisionEnergy m f)) :
    Tendsto (fun n => ∫ v, collisionEnergy m (cut f n) v) atTop
      (𝓝 (∫ v, collisionEnergy m f v)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (energy_cut_int hf hi n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards with v
    rw [Real.norm_of_nonneg (collisionEnergy_nonneg _ _ _)]
    exact energy_cut_le m f n v
  · filter_upwards with v
    exact tendsto_const_nhds.congr' ((cut_eventually f v).mono fun n hn => by
      simp only [collisionEnergy, hn])

private theorem gain_limit (H : Rows m) (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) :
    Tendsto (fun n => ∫ v, H.gain (cut f n) v) atTop (𝓝 (∫ v, H.gain f v)) := by
  have hD := (abs_nonneg _).trans (hb 0)
  have hcut (n w) := (cut_abs f n w).trans (hb w)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (H.gain_int (cut_meas hf n) (hcut n)).aestronglyMeasurable)
    (vel_int.mul_const (D * (H.L * D))) ?_ ?_
  · intro n
    filter_upwards with v
    rw [Real.norm_eq_abs, Rows.gain, abs_mul, abs_of_nonneg (sq_nonneg (_:ℝ)), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hcut n v)
      (row_bound (H.integrable v) (H.row v) hD (hcut n)) (abs_nonneg _) hD) (sq_nonneg _)
  · filter_upwards with v
    exact tendsto_const_nhds.mul ((cut_limit f v).mul (row_limit hf hb (H.integrable v)))

private theorem macro_limit (m : Maxwell) (hf : Measurable f) (hb : ∀ v, |f v| ≤ D)
    (v : Velocity) :
    Tendsto (fun n => macroX m (cut f n) v) atTop (𝓝 (macroX m f v)) := by
  have he (g : Profile) (hg : Measurable g) (bg : ∀ w, |g w| ≤ D) :
      macroX m g v = ∫ w, projectionRow m v w * g w := by
    rw [macroX, projection_formula m hg bg, gaussian, mul_inv_cancel_left₀ (Xweight_pos _ _).ne']
  simp_rw [fun n => he _ (cut_meas hf n) (fun w => (cut_abs f n w).trans (hb w)), he _ hf hb]
  exact row_limit hf hb (projection_integrable m v)

private def micro (m : Maxwell) (f : Profile) :=
  collisionEnergy m (f - macroX m f)

private theorem micro_integrable (hf : Measurable f) (hi : Integrable (collisionEnergy m f)) :
    Integrable (micro m f) := by
  obtain ⟨_,_,hp⟩ := macro_control m
  exact micro_int hf hi (hp f).1

private theorem micro_limit (m : Maxwell) (hf : Measurable f) (hb : ∀ v, |f v| ≤ D)
    (v : Velocity) :
    Tendsto (fun n => micro m (cut f n) v) atTop (𝓝 (micro m f v)) := by
  unfold micro collisionEnergy
  simp only [Pi.sub_apply]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.mul
    (((cut_limit f v).sub (macro_limit m hf hb v)).pow 2))

/-- Only a lower limit is needed on the microscopic side. Taking the minimum
with its integrable limit permits direct dominated convergence, even when
multiplication by the full frequency does not preserve L². -/
theorem extend_gap (H : Rows m) (hd : 0 < d)
    (h : ∀ g : Profile, Measurable g → (∃ B, ∀ v, |g v| ≤ B) →
      (∃ B, ∀ v, |nu m v * g v| ≤ B) → Integrable (collisionEnergy m g) →
      d * (∫ v, collisionEnergy m (g - macroX m g) v) ≤
        (∫ v, collisionEnergy m g v) - ∫ v, H.gain g v)
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) (hi : Integrable (collisionEnergy m f)) :
    d * (∫ v, collisionEnergy m (f - macroX m f) v) ≤
      (∫ v, collisionEnergy m f v) - ∫ v, H.gain f v := by
  let F := fun n v => min (micro m (cut f n) v) (micro m f v)
  have hu := micro_integrable hf hi
  have hn (n) := micro_integrable (cut_meas hf n) (energy_cut_int hf hi n)
  have hF (n) : Integrable (F n) := (hn n).inf hu
  have ht : Tendsto (fun n => ∫ v, F n v) atTop (𝓝 (∫ v, micro m f v)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hF n).aestronglyMeasurable) hu ?_ ?_
    · intro n
      filter_upwards with v
      have hp : 0 ≤ F n v := le_min (collisionEnergy_nonneg _ _ _) (collisionEnergy_nonneg _ _ _)
      rw [Real.norm_of_nonneg hp]
      exact min_le_right _ _
    · filter_upwards with v
      simpa only [min_self] using (micro_limit m hf hb v).min
        (tendsto_const_nhds (x := micro m f v))
  refine le_of_tendsto_of_tendsto (ht.const_mul d) ((energy_limit hf hi).sub
    (gain_limit H hf hb)) (Eventually.of_forall fun n => ?_)
  have hle : (∫ v, F n v) ≤ ∫ v, micro m (cut f n) v :=
    integral_mono (hF n) (hn n) (fun v => min_le_left _ _)
  exact (mul_le_mul_of_nonneg_left hle hd.le).trans (h _ (cut_meas hf n)
    ⟨D, fun v => (cut_abs f n v).trans (hb v)⟩ (loss_cut_bound m hb n) (energy_cut_int hf hi n))

end ExactFluid.VelocityRows
