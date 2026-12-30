-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedSemigroup
public import ExactFluid.DampedPairing
public import ExactFluid.DampedBalance

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The same flow as bounded linear operators on the concrete X space. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {t s A B : ℝ} {g h : Density}

theorem term_smul (K : Kernel m) (g : Density) (c : ℝ) (n : ℕ) (t : ℝ) (z : Point) :
    term K (c • g) n t z = c * term K g n t z := by
  induction n generalizing t z with
  | zero => simp only [term, Pi.smul_apply, smul_eq_mul, mul_left_comm c]
  | succ n ih =>
    simp only [term, gainX, ih, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    apply integral_congr_ae
    filter_upwards with w
    ring

theorem term_box (K : Kernel m) (ha : 0 ≤ A) (hb : ∀ z, |g z| ≤ A) (n : ℕ)
    (t : ℝ) (r : ℝ) (hr : r ∈ Icc 0 t) (z : Point) :
    |term K g n r z| ≤ Real.exp (2*K.L*t)*A*(1/2)^n := by
  have hL := K.pos
  refine (term_estimate K ha hb n hr.1 z).trans ?_
  gcongr
  exact hr.2

theorem term_add (K : Kernel m) (hg : Measurable g) (hh : Measurable h)
    (ha : ∀ p, |g p| ≤ A) (hb : ∀ p, |h p| ≤ B) (n : ℕ) (ht : 0 ≤ t) (z : Point) :
    term K (g+h) n t z = term K g n t z + term K h n t z := by
  induction n generalizing t z with
  | zero => simp only [term, Pi.add_apply, mul_add]
  | succ n ih =>
    have hA := (abs_nonneg _).trans (ha z)
    have hB := (abs_nonneg _).trans (hb z)
    have i₁ := term_int K (term_slice K hg n) ht (term_box K hA ha n t) z
    have i₂ := term_int K (term_slice K hh n) ht (term_box K hB hb n t) z
    simp only [term,← intervalIntegral.integral_of_le ht]
    change _ = (∫ r in (0:ℝ)..t, gainTerm K (term K g n) t z r) +
      (∫ r in (0:ℝ)..t, gainTerm K (term K h n) t z r)
    rw [← intervalIntegral.integral_add i₁ i₂]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le ht] at hr
    let p := flow (r-t) z
    have hi {f : Density} {C : ℝ} (hf : Measurable f) (hc : 0 ≤ C) (h : ∀ u, |f u| ≤ C) :
        Integrable (fun w => K.k p.2 w * term K f n r (p.1,w)) :=
      integrable_product (K.integrable p.2) (K.meas_row p.2)
        ((term_slice K hf n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        (fun w => term_estimate K hc h n hr.1 _)
    simp only [gainTerm,gainX,ih hr.1,mul_add]
    rw [← mul_add]
    exact congrArg (weight (nu m z.2) t r * ·) (integral_add (hi hg hA ha) (hi hh hB hb))

theorem solution_add (K : Kernel m) (hg : Measurable g) (hh : Measurable h)
    (ha : ∀ p, |g p| ≤ A) (hb : ∀ p, |h p| ≤ B) (ht : 0 ≤ t) (z : Point) :
    solution K (g+h) t z = solution K g t z + solution K h t z := by
  have hA := (abs_nonneg _).trans (ha z)
  have hB := (abs_nonneg _).trans (hb z)
  have hsum := (series_sum K hA ha ht z).add (series_sum K hB hb ht z)
  refine (series_sum K (g := g+h) (add_nonneg hA hB) (fun p =>
    (abs_add_le _ _).trans (add_le_add (ha p) (hb p))) ht z).unique ?_
  simpa only [term_add K hg hh ha hb _ ht z] using hsum

theorem solution_smul (K : Kernel m) (g : Density) (c : ℝ) (t : ℝ) (z : Point) :
    solution K (c • g) t z = c * solution K g t z := by
  simp only [solution,term_smul,tsum_mul_left]

/-- Elements of X are stored as Xweight times the physical density. -/
abbrev X := MemoryPDE.Field

theorem clean_measurable {g : Density} (hg : Measurable g) : Measurable (clean g) :=
  (clean_meas (f := fun _ : Unit => g) (hg.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

theorem X_bound (u : X) (z : Point) : |clean u z| ≤ ‖u‖ :=
  clean_bound (norm_nonneg _) (field_ae_le u) z

theorem X_meas (u : X) : Measurable (clean u) :=
  clean_measurable (Lp.stronglyMeasurable u).measurable

theorem X_mem (K : Kernel m) (t : ℝ) (u : X) :
    MemLp (solution K (clean u) t) ∞ (volume : Measure Point) := by
  refine memLp_top_of_bound (meas_orbit (evolution K) (X_meas u) (X_bound u) t).aestronglyMeasurable
    (Real.exp (2*K.L*max 0 t) * ‖u‖ * 2) ?_
  filter_upwards with z
  simpa only [solution, max_eq_right (le_max_left (0:ℝ) t), Real.norm_eq_abs] using!
    sum_series_bound K (norm_nonneg _) (X_bound u) (le_max_left (0:ℝ) t) z

def valueX (K : Kernel m) (t : ℝ) (u : X) : X := (X_mem K t u).toLp _

theorem valueX_eq (K : Kernel m) (t : ℝ) (u : X) :
    ⇑(valueX K t u) =ᵐ[volume] solution K (clean u) t := (X_mem K t u).coeFn_toLp

theorem valueX_of_rep (K : Kernel m) (t : ℝ) {u : X} {f : Density}
    (hf : Measurable f) (he : ⇑u =ᵐ[volume] f) :
    ⇑(valueX K t u) =ᵐ[volume] solution K f t :=
  (valueX_eq K t u).trans (solution_congr K (X_meas u) hf ((clean_ae u).trans he) t)

theorem valueX_add (K : Kernel m) (ht : 0 ≤ t) (u v : X) :
    valueX K t (u+v) = valueX K t u + valueX K t v := by
  have he : ⇑(u+v) =ᵐ[volume] (clean u + clean v) :=
    (Lp.coeFn_add _ _).trans ((clean_ae u).symm.add (clean_ae v).symm)
  apply Lp.ext
  filter_upwards [valueX_of_rep K t ((X_meas u).add (X_meas v)) he, valueX_eq K t u,
    valueX_eq K t v, Lp.coeFn_add (valueX K t u) (valueX K t v)] with z hz hu hv h
  rw [hz,h,Pi.add_apply,hu,hv]
  exact solution_add K (X_meas u) (X_meas v) (X_bound u) (X_bound v) ht z

theorem valueX_smul (K : Kernel m) (t c : ℝ) (u : X) :
    valueX K t (c • u) = c • valueX K t u := by
  have he : ⇑(c • u) =ᵐ[volume] c • clean u := by
    filter_upwards [Lp.coeFn_smul c u, clean_ae u] with z hz hu
    rw [hz,Pi.smul_apply,Pi.smul_apply,hu]
  apply Lp.ext
  filter_upwards [valueX_of_rep K t (measurable_const.smul (X_meas u)) he, valueX_eq K t u,
    Lp.coeFn_smul c (valueX K t u)] with z hz hu h
  rw [hz,h,Pi.smul_apply,hu]
  exact solution_smul K (clean u) c t z

/-- The concrete bounded operator for a nonnegative elapsed time. -/
def operator (K : Kernel m) (t : ℝ) (ht : 0 ≤ t) : X →L[ℝ] X :=
  let L : X →ₗ[ℝ] X :=
    { toFun := valueX K t
      map_add' := valueX_add K ht
      map_smul' := valueX_smul K t }
  L.mkContinuous (Real.exp (2*K.L*t) * 2) (fun u => by
    apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [valueX_eq K t u] with z hz
    change ‖valueX K t u z‖ ≤ _
    rw [hz,Real.norm_eq_abs,mul_right_comm]
    exact sum_series_bound K (norm_nonneg _) (X_bound u) ht z)

theorem operator_zero (K : Kernel m) : operator K 0 le_rfl = ContinuousLinearMap.id ℝ X := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [valueX_eq K 0 u, clean_ae u] with z hz hu
  exact hz.trans (((evolution K).initial (X_meas u) (X_bound u) z).trans hu)

theorem operator_add (K : Kernel m) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    operator K (t+s) (add_nonneg ht hs) = (operator K t ht).comp (operator K s hs) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have h : Measurable (solution K (clean u) s) :=
    meas_orbit (evolution K) (X_meas u) (X_bound u) s
  filter_upwards [valueX_eq K (t+s) u, valueX_of_rep K t h (valueX_eq K s u)] with z hz hv
  exact hz.trans ((((evolution K).add (X_meas u) (X_bound u) ht hs z)).trans hv.symm)

/-- Identification with the physical representatives used by MemoryPDE. -/
theorem operator_physical (K : Kernel m) (ht : 0 ≤ t) (u : X) :
    ∀ᵐ z : Point, S₁ K t (fun p => gaussian m p.2 * u p) z = gaussian m z.2 * operator K t ht u z := by
  let g := fun p : Point => gaussian m p.2 * u p
  have hg : Measurable g := ((gaussian_meas _).comp measurable_snd).mul
    (Lp.stronglyMeasurable u).measurable
  have he : ⇑u =ᵐ[volume] datum m g := by
    filter_upwards [datum_ae m g] with z hz
    exact mul_left_cancel₀ (gaussian_pos m z.2).ne' hz.symm
  filter_upwards [valueX_of_rep K t (measurable_datum m hg) he] with z hz
  exact congrArg (gaussian m z.2 * ·) hz.symm

theorem operator_decay {H : Rows m} (G : Gap H) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ t (ht : 0 ≤ t),
      ‖operator H.kernel t ht‖ ≤ B * Real.exp (-σ*t) := by
  obtain ⟨σ,hσ,C,hC,h⟩ := X_decay (G.grad.mass_decay (evolution H.kernel))
  refine ⟨σ,hσ,C,hC,fun t ht => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [valueX_eq H.kernel t u] with z hz
  change ‖valueX H.kernel t u z‖ ≤ _
  rw [hz,Real.norm_eq_abs]
  exact h _ _ (X_meas u) (norm_nonneg _) (X_bound u) t ht z

end
end ExactFluid.DampedCore
