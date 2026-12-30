-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TailRows
public import ExactFluid.Physical
public import ExactFluid.LinearCollision

@[expose] public section

noncomputable section
namespace ExactFluid.HighFrequency
open MeasureTheory Set Filter Topology KernelGeometry ExactFluid.Frequency
open scoped ENNReal NNReal RealInnerProductSpace

/-! # Remark 4.2. From the signed Gaussian formula to the positive polynomial row

At unit mass and temperature, the loss kernel in the companion Grad lemma
is explicit. Adding it twice to the signed kernel converts the difference
to a sum. We first do this on Gaussian L² data, then exhaust velocity space
by the sets where the density is bounded by a multiple of the Maxwellian.
-/

variable {A B q a : ℝ}

/-- The two square roots in the physical loss kernel supply one full
Maxwellian normalizing constant. -/
theorem unit_loss_factor (v w : Velocity) :
    Real.sqrt (M v) * Real.sqrt (M w) =
      (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖v‖^2 + ‖w‖^2) / 4) := by
  have hc : 0 ≤ (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by positivity
  unfold M gaussian
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, ← Real.exp_half, ← Real.exp_half,
    mul_mul_mul_comm, Real.mul_self_sqrt hc, ← Real.exp_add]
  congr 2
  ring

private theorem unit_kernel_eq (A B : ℝ) (v w : Velocity) :
    Physical.kernel unitMaxwell A B v w = gradKernel A B v w := by
  simp [Physical.kernel, Physical.speed, unitMaxwell, gradKernel]

private theorem positive_integrand
    (hA : A = (2 * Real.pi) ^ (-(3 / 2 : ℝ))) (B : ℝ) (v w : Velocity) (x : ℝ) :
    plusKernel A B v w * (x / Real.sqrt (M w)) =
      (gradKernel A B v w).re * (x / Real.sqrt (M w)) +
        (2 * Real.sqrt (M v)) * (‖v - w‖ * x) := by
  have loss : A * (sep v w * Real.exp (-(‖v‖^2 + ‖w‖^2) / 4)) =
      ‖v - w‖ * (Real.sqrt (M v) * Real.sqrt (M w)) := by
    rw [unit_loss_factor, hA, sep]
    ring
  have hw : 0 < Real.sqrt (M w) := Real.sqrt_pos.mpr (gaussian_pos _)
  unfold plusKernel gradKernel
  rw [Complex.ofReal_re, loss]
  field_simp
  ring

/-- On the overlap of the two classes, add the loss twice. The signed row
is integrable by Cauchy-Schwarz and the loss by the polynomial moment. -/
private theorem positive_on_L2
    (hA : A = (2 * Real.pi) ^ (-(3 / 2 : ℝ))) (hB : 0 ≤ B)
    (hg : Physical.GradFormula unitMaxwell A B) (hq : 6 < q)
    {f : Velocity → ℝ} (hf : MemoryPDE.Weighted q a f)
    (hu : MemLp (fun w => f w / Real.sqrt (M w)) 2) :
    ∀ᵐ v : Velocity,
      Integrable (fun w => plusKernel A B v w * (f w / Real.sqrt (M w))) ∧
      (∫ w, plusKernel A B v w * (f w / Real.sqrt (M w))) =
        LinearSource.K unitMaxwell f v / Real.sqrt (M v) +
          (2 * Real.sqrt (M v)) * collisionRate f v := by
  have hA₀ : 0 ≤ A := by rw [hA]; positivity
  have un : Physical.unweight unitMaxwell (fun w => f w / Real.sqrt (M w)) = f := by
    funext w
    rw [Physical.unweight, ← M_eq]
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (gaussian_pos _)).ne'
  filter_upwards [hg _ hu] with v hv
  simp only [Physical.compactPart, un, unit_kernel_eq] at hv
  have hs : Integrable (fun w => (gradKernel A B v w).re * (f w / Real.sqrt (M w))) :=
    (Physical.grad_row hA₀ hB v).re.integrable_mul hu
  have hl := hf.loss hq v
  simp_rw [positive_integrand hA]
  refine ⟨hs.add (hl.const_mul _), ?_⟩
  rw [integral_add hs (hl.const_mul _), ← hv, integral_const_mul, LinearSource.K_eq, M_eq]
  rfl

private theorem gaussian_cuts (hq : 6 < q) (ha : 0 ≤ a)
    {f : Velocity → ℝ} (hf₀ : ∀ w, 0 ≤ f w) (hf : MemoryPDE.Weighted q a f) :
    ∃ s : ℕ → Set Velocity, AECover volume atTop s ∧
      ∀ n, MemoryPDE.Weighted q a ((s n).indicator f) ∧
        MemLp (fun w => (s n).indicator f w / Real.sqrt (M w)) 2 := by
  let s := fun n : ℕ => {w | f w / M w ≤ (n : ℝ)}
  have hm : Measurable M := by unfold M gaussian; fun_prop
  have hs : AECover volume atTop s := by
    refine ⟨ae_of_all _ fun w => ?_, fun n => measurableSet_le (hf.1.div hm) measurable_const⟩
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f w / M w))
  refine ⟨s, hs, fun n => ?_⟩
  have hw : MemoryPDE.Weighted q a ((s n).indicator f) := by
    refine ⟨hf.1.indicator (hs.measurableSet n), ?_⟩
    filter_upwards [hf.2] with w hw
    by_cases h : w ∈ s n
    · rwa [indicator_of_mem h]
    · simpa [h] using ha
  refine ⟨hw, ?_⟩
  have hu : Measurable (fun w => (s n).indicator f w / Real.sqrt (M w)) :=
    hw.1.div hm.sqrt
  apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
  -- On this cut (f / √M)² ≤ n f, whose integral is finite.
  refine ((hf.mass hq).const_mul (n : ℝ)).mono' (hu.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h : w ∈ s n
  · have hm₀ : 0 < M w := gaussian_pos _
    rw [indicator_of_mem h, div_pow, Real.sq_sqrt hm₀.le, sq, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (show f w / M w ≤ n from h) (hf₀ w)
  · simpa [h] using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hf₀ w)

private theorem rate_limit {s : ℕ → Set Velocity} (hs : AECover volume atTop s)
    (hq : 6 < q) {f : Velocity → ℝ} (hf : MemoryPDE.Weighted q a f) (v : Velocity) :
    Tendsto (fun n => collisionRate ((s n).indicator f) v) atTop (𝓝 (collisionRate f v)) := by
  refine (hs.integral_tendsto_of_countably_generated (hf.loss hq v)).congr ?_
  intro n
  rw [← integral_indicator (hs.measurableSet n), collisionRate]
  simp_rw [indicator_mul_right]

private theorem positive_value (f : Velocity → ℝ) (v : Velocity) :
    LinearSource.K unitMaxwell f v / Real.sqrt (M v) +
      (2 * Real.sqrt (M v)) * collisionRate f v =
    (2 * gain M f v + M v * collisionRate f v) / Real.sqrt (M v) := by
  have hm : 0 < M v := gaussian_pos _
  have hv := Real.sqrt_pos.mpr hm
  rw [LinearSource.K_eq, ← M_eq]
  field_simp
  rw [Real.sq_sqrt hm.le]
  ring

/-- The positive kernel formula of Remark 4.2 on the full polynomial class.
Only the signed unit Gaussian L² representation is used. The loss coefficient
is fixed by the unit Maxwellian. The companion bound supplies convergence
through `LinearSource.K_limit` for each exponent separately. -/
theorem positive_row_of_gradFormula
    (hA : A = (2 * Real.pi) ^ (-(3 / 2 : ℝ))) (hB : 0 ≤ B)
    (hg : Physical.GradFormula unitMaxwell A B)
    (R : MemoryPDE.R1 q) (ha : 0 ≤ a) {f : Velocity → ℝ}
    (hf₀ : ∀ w, 0 ≤ f w) (hf : MemoryPDE.Weighted q a f) :
    ∀ᵐ v : Velocity,
      Integrable (fun w => plusKernel A B v w * (f w / Real.sqrt (M w))) ∧
      (∫ w, plusKernel A B v w * (f w / Real.sqrt (M w))) =
        (2 * gain M f v + M v * collisionRate f v) / Real.sqrt (M v) := by
  have hq := R.exponent
  obtain ⟨s, hs, hcut⟩ := gaussian_cuts hq ha hf₀ hf
  have hK := LinearSource.K_limit (m := unitMaxwell) R ha
    (fun n => (hcut n).1) hf (hs.ae_tendsto_indicator f)
  have rows := ae_all_iff.mpr fun n =>
    positive_on_L2 hA hB hg hq (hcut n).1 (hcut n).2
  filter_upwards [hK, rows] with v hv hr
  let F := fun w => plusKernel A B v w * (f w / Real.sqrt (M w))
  have eq (n : ℕ) : (s n).indicator F =
      fun w => plusKernel A B v w * ((s n).indicator f w / Real.sqrt (M w)) := by
    funext w
    by_cases h : w ∈ s n <;> simp [F, h]
  have hi (n : ℕ) : IntegrableOn F (s n) := by
    rw [← integrable_indicator_iff (hs.measurableSet n), eq]
    exact (hr n).1
  have hp : ∀ᵐ w, 0 ≤ F w := by
    filter_upwards with w
    have hA₀ : 0 ≤ A := by rw [hA]; positivity
    have hsep : 0 ≤ sep v w := norm_nonneg _
    have := hf₀ w
    unfold F plusKernel
    positivity
  have ht : Tendsto (fun n => ∫ w in s n, F w) atTop
      (𝓝 (LinearSource.K unitMaxwell f v / Real.sqrt (M v) +
        (2 * Real.sqrt (M v)) * collisionRate f v)) := by
    refine ((hv.div_const _).add (tendsto_const_nhds.mul (rate_limit hs hq hf v))).congr ?_
    intro n
    rw [← integral_indicator (hs.measurableSet n), eq]
    exact (hr n).2.symm
  -- The restricted positive integrals have a finite real limit. Establish
  -- integrability before identifying that limit with the Bochner integral.
  have hF := hs.integrable_of_integral_tendsto_of_nonneg_ae _ hi hp ht
  exact ⟨hF, (hs.integral_eq_of_tendsto _ hF ht).trans (positive_value f v)⟩

/-- The exact input to `construct_rows` and Theorem 4.1. -/
theorem positiveGrad_of_gradFormula
    (hA : A = (2 * Real.pi) ^ (-(3 / 2 : ℝ))) (hB : 0 ≤ B)
    (hg : Physical.GradFormula unitMaxwell A B)
    (R : ∀ q > (6 : ℝ), MemoryPDE.R1 q) : positiveGrad A B :=
  fun q hq _ hf₀ hf =>
    positive_row_of_gradFormula hA hB hg (R q hq) zero_le_one hf₀ hf

end ExactFluid.HighFrequency
end
