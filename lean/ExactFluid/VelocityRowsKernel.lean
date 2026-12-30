-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedCore
public import ExactFluid.Physical
public import ExactFluid.SpectralSplit
public import ExactFluid.LinearCollision

/-! Version 1.00. Transfer the physical Grad inputs to the velocity forms of Proposition 3.1. -/
@[expose] public section
noncomputable section
namespace ExactFluid.VelocityRows
open MeasureTheory Set Filter Topology MemoryPDE DampedCore
open SpectralSplit.Flights (Grad)
open scoped ENNReal RealInnerProductSpace

variable {m : Maxwell} {A B C q d : ℝ}

/-! ## The real formula without a Lebesgue L² restriction -/

private theorem unweight_bound (R : R1 q) (m : Maxwell) {D : ℝ} (hD : 0 ≤ D) :
    ∃ a ≥ (0:ℝ), ∀ f : Profile, Measurable f → (∀ w, |f w| ≤ D) →
      Weighted q a (Physical.unweight m f) := by
  obtain ⟨b,h⟩ := maxwell_weighted m (q := q+q) (by linarith [R.exponent])
  refine ⟨Real.sqrt b * D, by positivity, fun f hf hb =>
    ⟨(measurable_maxwell m).sqrt.mul hf, ?_⟩⟩
  filter_upwards [h.2] with w hw
  have hs : Real.sqrt (m.value w) * poly q w ≤ Real.sqrt b := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (m.value_pos w).le]
    rw [abs_of_pos (m.value_pos w), poly, Real.rpow_add (bracket_pos _)] at hw
    simpa only [poly, sq] using hw
  rw [Physical.unweight, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_right_comm]
  exact mul_le_mul hs (hb w) (abs_nonneg _) (Real.sqrt_nonneg _)

private theorem compact_formula (h : Physical.GradFormula m A B)
    (f : Profile) (hf : MemLp f 2) :
    ∀ᵐ v, LinearSource.K m (Physical.unweight m f) v =
      Real.sqrt (m.value v) * ∫ w, (Physical.kernel m A B v w).re * f w := by
  filter_upwards [h f hf] with v hv
  rw [← hv, Physical.compactPart, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (m.value_pos v)).ne',
    LinearSource.K_eq]

def cut (f : Profile) (n : ℕ) := (Metric.closedBall (0 : Velocity) (n : ℝ)).indicator f

section Cut
variable {f : Profile} {D : ℝ}

theorem cut_meas (hf : Measurable f) (n : ℕ) : Measurable (cut f n) :=
  hf.indicator measurableSet_closedBall

theorem cut_abs (f : Profile) (n : ℕ) (w : Velocity) : |cut f n w| ≤ |f w| := by
  unfold cut
  by_cases hw : w ∈ Metric.closedBall (0 : Velocity) (n : ℝ) <;> simp [hw]

theorem cut_eventually (f : Profile) (w : Velocity) : ∀ᶠ n in atTop, cut f n w = f w := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖w‖)] with n hn
  exact indicator_of_mem (show w ∈ Metric.closedBall (0 : Velocity) (n : ℝ) by
    simpa [Metric.mem_closedBall] using hn) _

theorem cut_limit (f : Profile) (w : Velocity) :
    Tendsto (fun n => cut f n w) atTop (𝓝 (f w)) :=
  tendsto_const_nhds.congr' ((cut_eventually f w).mono fun _ hn => hn.symm)

theorem cut_mem (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) (n : ℕ) :
    MemLp (cut f n) 2 volume := by
  have hs : MeasurableSet (Metric.closedBall (0 : Velocity) (n : ℝ)) := measurableSet_closedBall
  have hd := memLp_indicator_const (μ := (volume : Measure Velocity)) 2
    hs.nullMeasurableSet D (Or.inr measure_closedBall_lt_top.ne)
  refine hd.mono (cut_meas hf n).aestronglyMeasurable ?_
  filter_upwards with w
  unfold cut
  by_cases hw : w ∈ Metric.closedBall (0 : Velocity) (n : ℝ)
  · simp only [indicator_of_mem hw, Real.norm_eq_abs]
    exact (hb w).trans (le_abs_self _)
  · simp [hw]

theorem row_limit (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) {k : Profile} (hk : Integrable k) :
    Tendsto (fun n => ∫ w, k w * cut f n w) atTop (𝓝 (∫ w, k w * f w)) := by
  refine tendsto_integral_of_dominated_convergence _ ?_ (hk.abs.mul_const D) ?_ ?_
  · exact fun n => hk.aestronglyMeasurable.mul (cut_meas hf n).aestronglyMeasurable
  · intro n
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((cut_abs f n w).trans (hb w)) (abs_nonneg _)
  · filter_upwards with w
    exact tendsto_const_nhds.mul (cut_limit f w)

private theorem collision_limit (R : R1 q) (m : Maxwell)
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) :
    ∀ᵐ v, Tendsto (fun n => LinearSource.K m (Physical.unweight m (cut f n)) v) atTop
      (𝓝 (LinearSource.K m (Physical.unweight m f) v)) := by
  obtain ⟨a,ha,hw⟩ := unweight_bound R m ((abs_nonneg _).trans (hb 0))
  apply LinearSource.K_limit R ha _ (hw f hf hb)
  · filter_upwards with w
    exact tendsto_const_nhds.mul (cut_limit f w)
  · exact fun n => hw _ (cut_meas hf n) (fun w => (cut_abs f n w).trans (hb w))

private theorem real_row_limit {k : Velocity → Velocity → ℂ} (G : Grad k C)
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) (v : Velocity) :
    Tendsto (fun n => ∫ w, (k v w).re * cut f n w) atTop
      (𝓝 (∫ w, (k v w).re * f w)) := by
  have hk : Measurable (k v) := G.measurable.comp measurable_prodMk_left
  apply row_limit hf hb (k := fun w => (k v w).re)
  refine (G.rows v).1.mono' (Complex.continuous_re.measurable.comp hk).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs]
  exact Complex.abs_re_le_norm (k v w)

private theorem identify_limit {x y : ℕ → ℝ} {a b c : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (he : ∀ n, x n = c * y n) : a = c * b :=
  tendsto_nhds_unique (hx.congr' (Eventually.of_forall he)) (tendsto_const_nhds.mul hy)

/-- The hard-sphere identity on bounded measurable real profiles. Compact
velocity cutoffs use the given L² formula. The limit on the collision side
is the iterated dominated convergence theorem of LinearSource. -/
theorem bounded_formula (h : Physical.GradFormula m A B)
    (G : Grad (Physical.kernel m A B) C) (R : R1 q)
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) :
    ∀ᵐ v, LinearSource.K m (Physical.unweight m f) v =
      Real.sqrt (m.value v) * ∫ w, (Physical.kernel m A B v w).re * f w := by
  filter_upwards [collision_limit R m hf hb,
    ae_all_iff.mpr (fun n => compact_formula h _ (cut_mem hf hb n))] with v hv he
  exact identify_limit (c := Real.sqrt (m.value v)) hv (real_row_limit G hf hb v) he

/-- The conclusion of Physical.GradFormula itself, with the L² hypothesis
replaced by measurability and a pointwise uniform bound. -/
theorem compactPart_bounded (h : Physical.GradFormula m A B)
    (G : Grad (Physical.kernel m A B) C) (R : R1 q)
    (hf : Measurable f) (hb : ∀ v, |f v| ≤ D) :
    ∀ᵐ v, Physical.compactPart m f v =
      ∫ w, (Physical.kernel m A B v w).re * f w := by
  filter_upwards [bounded_formula h G R hf hb] with v hv
  rw [Physical.compactPart, ← LinearSource.K_eq, hv,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (m.value_pos v)).ne']

end Cut

/-! ## Conjugation of the Grad rows -/

/-- Factor converting X profiles to Lebesgue L² coordinates. -/
def factor (v : Velocity) := SpectralSplit.weight (0,v)

theorem factor_pos (v : Velocity) : 0 < factor v := SpectralSplit.weight_pos _

theorem factor_le (v : Velocity) : factor v ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

@[fun_prop] theorem factor_meas : Measurable factor := by
  unfold factor SpectralSplit.weight
  fun_prop

theorem factor_eq (v : Velocity) : factor v = 1 / poly 2 v := by
  rw [poly_eq, show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one]
  rfl

theorem gaussian_eq (m : Maxwell) (v : Velocity) :
    gaussian m v = Real.sqrt (m.value v) * factor v := by
  rw [gaussian, Xweight, inv_div, factor, SpectralSplit.weight, ← mul_div_assoc, mul_one]

/-- Changing from the physical L² kernel to X multiplies each real row
by the ratio (1 + ‖v‖²) / (1 + ‖w‖²). -/
def conjugate (k : Velocity → Velocity → ℂ) : Row :=
  fun v w => (k v w).re * factor w / factor v

variable {k l : Velocity → Velocity → ℂ}

theorem conjugate_meas (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (conjugate k)) :=
  ((Complex.continuous_re.measurable.comp hk).mul (factor_meas.comp measurable_snd)).div
    (factor_meas.comp measurable_fst)

theorem conjugate_bound (hk : Measurable (Function.uncurry k)) (v : Velocity)
    (hi : Integrable (fun w => ‖k v w‖ * factor w))
    (hb : (∫ w, ‖k v w‖ * factor w) ≤ d * factor v) :
    Integrable (conjugate k v) ∧ (∫ w, |conjugate k v w|) ≤ d := by
  have hm : Measurable (conjugate k v) := (conjugate_meas hk).comp measurable_prodMk_left
  have hle (w) : |conjugate k v w| ≤ ‖k v w‖ * factor w / factor v := by
    rw [conjugate, abs_div, abs_mul, abs_of_pos (factor_pos w), abs_of_pos (factor_pos v)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Complex.abs_re_le_norm _) (factor_pos _).le) (factor_pos _).le
  have hj : Integrable (conjugate k v) :=
    (hi.div_const _).mono' hm.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hle w)
  refine ⟨hj, (integral_mono hj.abs (hi.div_const _) hle).trans ?_⟩
  rw [integral_div, div_le_iff₀ (factor_pos v)]
  exact hb

private theorem conjugate_error (G : Grad k C) (hl : Measurable (Function.uncurry l))
    (hd : ∀ v w, ‖l v w‖ ≤ ‖k v w‖) (v : Velocity)
    (hw : (∫ w, ‖k v w - l v w‖ * factor w) ≤ d * factor v) :
    Integrable (fun w => |conjugate k v w - conjugate l v w|) ∧
    (∫ w, |conjugate k v w - conjugate l v w|) ≤ d := by
  let e := fun v w => k v w - l v w
  have he : Measurable (Function.uncurry e) := G.measurable.sub hl
  have hm : Measurable (e v) := he.comp measurable_prodMk_left
  have hi : Integrable (fun w => ‖e v w‖ * factor w) := by
    refine ((G.rows v).1.add ((G.dominated hl hd).row v).1).mono'
      (hm.norm.mul factor_meas).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (factor_pos _).le)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (factor_le w)).trans (norm_sub_le _ _)
  have heq (w) : conjugate k v w - conjugate l v w = conjugate e v w := by
    simp only [conjugate, e, Complex.sub_re, sub_mul, sub_div]
  simp_rw [heq]
  obtain ⟨h,h'⟩ := conjugate_bound he v hi hw
  exact ⟨h.abs,h'⟩

theorem conjugate_approx (G : Grad k C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧ ∃ h : Row,
      (∀ v w, R < ‖w‖ → h v w = 0) ∧ (∀ v w, |h v w| ≤ D) ∧
      (∀ v, Integrable (fun w => |conjugate k v w - h v w|)) ∧
      (∀ v, (∫ w, |conjugate k v w - h v w|) ≤ δ) := by
  obtain ⟨l,r,b,hr,hb,hl,hb',hs,hd,_,hw⟩ := G.approximants δ hδ
  have err (v) := conjugate_error G hl hd v (hw v)
  refine ⟨r+1, b*(1+r^2)+1, by positivity, by positivity, conjugate l, ?_, ?_,
    fun v => (err v).1, fun v => (err v).2⟩
  · intro v w h
    simp [conjugate, hs v w (Or.inr (by linarith))]
  intro v w
  rcases le_or_gt ‖v‖ r with hv|hv
  · rw [conjugate, abs_div, abs_mul, abs_of_pos (factor_pos w), abs_of_pos (factor_pos v),
      show factor v = 1 / (1+‖v‖^2) from rfl, one_div, div_inv_eq_mul]
    have h : |(l v w).re| * factor w ≤ b :=
      (mul_le_of_le_one_right (abs_nonneg _) (factor_le w)).trans
        ((Complex.abs_re_le_norm _).trans (hb' _ _))
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    gcongr
  · rw [conjugate, hs _ _ (Or.inl hv), Complex.zero_re, zero_mul, zero_div, abs_zero]
    positivity

theorem conjugate_formula (h : Physical.GradFormula m A B)
    (G : Grad (Physical.kernel m A B) C) (R : R1 q) (g : Profile)
    (hg : Measurable g) (hb : ∃ D, ∀ w, |g w| ≤ D) :
    ∀ᵐ v, LinearSource.K m (fun w => gaussian m w * g w) v =
      gaussian m v * ∫ w, conjugate (Physical.kernel m A B) v w * g w := by
  obtain ⟨D,hD⟩ := hb
  let f := fun w => factor w * g w
  have bf (w) : |f w| ≤ D := by
    rw [show f w = _ from rfl, abs_mul, abs_of_pos (factor_pos w)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (factor_le w)).trans (hD w)
  have he : (fun w => gaussian m w * g w) = Physical.unweight m f := by
    funext w
    rw [gaussian_eq, mul_assoc]; rfl
  rw [he]
  filter_upwards [bounded_formula (f := f) h G R (factor_meas.mul hg) bf] with v hv
  have hi (w) : conjugate (Physical.kernel m A B) v w * g w =
      (Physical.kernel m A B v w).re * f w / factor v := by
    unfold conjugate f
    ring
  rw [hv, gaussian_eq]
  simp_rw [hi]
  rw [integral_div, mul_assoc, mul_div_cancel₀ _ (factor_pos v).ne']

/-- Grad(i) for the very same physical gain as in the mode graph. -/
def rows (h : Physical.GradFormula m A B) (G : Grad (Physical.kernel m A B) C)
    (R : R1 q) : Rows m := by
  let d := G.weighted.choose
  have hd : 0 ≤ d := G.weighted.choose_spec.1
  have hw := G.weighted.choose_spec.2
  have hc (v) := conjugate_bound G.measurable v (hw v).1 (hw v).2
  exact ⟨conjugate (Physical.kernel m A B), conjugate_meas G.measurable,
    d+1, by positivity, fun v => (hc v).1,
    fun v => (hc v).2.trans (le_add_of_nonneg_right zero_le_one),
    conjugate_approx G, conjugate_formula h G R⟩

theorem rows_kernel (h : Physical.GradFormula m A B) (G : Grad (Physical.kernel m A B) C)
    (R : R1 q) : (rows h G R).k = conjugate (Physical.kernel m A B) := rfl

end ExactFluid.VelocityRows
