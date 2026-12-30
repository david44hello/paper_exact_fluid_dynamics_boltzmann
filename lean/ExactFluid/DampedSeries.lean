-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedOrbit

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The Borel Duhamel series, constructed from the kernel alone. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {t A : ℝ}

def term (K : Kernel m) (g : Density) : ℕ → ℝ → Density
  | 0 => fun t z => weight (nu m z.2) t 0 * g (flow (-t) z)
  | n+1 => fun t z => ∫ s in Ioc (0:ℝ) t,
      weight (nu m z.2) t s * gainX K (term K g n s) (flow (s-t) z)

theorem term_meas (K : Kernel m) {α : Type*} [MeasurableSpace α] {g : α → Density}
    (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (fun a : α × ℝ × Point => term K (g a.1) n a.2.1 a.2.2) := by
  induction n with
  | zero =>
    simp only [term]
    exact (show Measurable (fun a : α × ℝ × Point => weight (nu m a.2.2.2) a.2.1 0) by
      unfold weight; fun_prop).mul (hg.comp (measurable_fst.prodMk (by fun_prop)))
  | succ n ih =>
    simp only [term]
    simp_rw [← integral_indicator measurableSet_Ioc]
    apply integral_meas
    unfold Function.uncurry
    simp only [indicator, mem_Ioc]
    apply Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd.fst)) _ measurable_const
    refine Measurable.mul (by unfold weight; fun_prop) ?_
    exact gain_meas K
      (g := fun a : (α × ℝ × Point) × ℝ => term K (g a.1.1) n a.2)
      (z := fun a => flow (a.2-a.1.2.1) a.1.2.2)
      (ih.comp (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
      (by unfold flow; fun_prop)

theorem term_slice (K : Kernel m) {g : Density} (hg : Measurable g) (n : ℕ) :
    Measurable (Function.uncurry (term K g n)) :=
  (term_meas K (g := fun _ : Unit => g) (hg.comp measurable_snd) n).comp
    ((measurable_const (a := ())).prodMk measurable_id)

theorem term_estimate (K : Kernel m) {g : Density} (ha : 0 ≤ A) (h : ∀ z, |g z| ≤ A)
    (n : ℕ) (ht : 0 ≤ t) (z : Point) :
    |term K g n t z| ≤ Real.exp (2*K.L*t) * A * (1/2)^n := by
  have hl := K.pos
  induction n generalizing t z with
  | zero =>
    rw [term, pow_zero, mul_one, abs_mul, abs_of_pos (weight_pos _ _ _)]
    exact (mul_le_mul (weight_le_one ((frequency m).nu_pos _).le ht) (h _)
      (abs_nonneg _) zero_le_one).trans (mul_le_mul_of_nonneg_right
        (Real.one_le_exp_iff.mpr (by positivity)) ha)
  | succ n ih =>
    simp only [term]
    rw [← intervalIntegral.integral_of_le ht]
    have he := time_single (σ := -(2*K.L)) (b := 2*K.L)
      (f := fun s => weight (nu m z.2) t s * gainX K (term K g n s) (flow (s-t) z))
      ht (by positivity) (show 0 ≤ K.L*(A*(1/2)^n) by positivity)
    have hi : ∀ s ∈ Icc 0 t, Real.exp (-(2*K.L)*t) *
        |weight (nu m z.2) t s * gainX K (term K g n s) (flow (s-t) z)| ≤
        weight (2*K.L) t s * (K.L*(A*(1/2)^n)) := by
      intro s hs
      rw [abs_mul, abs_of_pos (weight_pos _ _ _)]
      have hp := gain_bound K (by positivity : 0 ≤ Real.exp (2*K.L*s)*A*(1/2)^n)
        (ih hs.1) (flow (s-t) z)
      apply (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _)
          (weight_le_one ((frequency m).nu_pos _).le hs.2)).trans hp) (Real.exp_pos _).le).trans_eq
      unfold weight
      rw [show -(2*K.L)*(t-s) = -(2*K.L)*t+2*K.L*s by ring, Real.exp_add]
      ring
    apply (unboost (he hi)).trans_eq
    rw [neg_neg, pow_succ]
    field_simp

def solution (K : Kernel m) (g : Density) (t : ℝ) (z : Point) :=
  ∑' n, term K g n (max 0 t) z

theorem series_sum (K : Kernel m) {g : Density} (ha : 0 ≤ A) (h : ∀ z, |g z| ≤ A)
    (ht : 0 ≤ t) (z : Point) :
    HasSum (fun n => term K g n t z) (solution K g t z) := by
  rw [solution, max_eq_right ht]
  exact (Summable.of_norm_bounded (summable_geometric_two.mul_left (Real.exp (2*K.L*t)*A))
    (fun n => term_estimate K ha h n ht z)).hasSum

theorem solution_meas (K : Kernel m) {α : Type*} [MeasurableSpace α] {g : α → Density}
    (hg : Measurable (Function.uncurry g)) (ha : 0 ≤ A) (h : ∀ a z, |g a z| ≤ A) :
    Measurable (fun a : α × ℝ × Point => solution K (g a.1) a.2.1 a.2.2) := by
  let f := fun n (a : α × ℝ × Point) =>
    ∑ i ∈ Finset.range n, term K (g a.1) i (max 0 a.2.1) a.2.2
  have hm (n : ℕ) : Measurable (f n) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact (term_meas K hg i).comp (measurable_fst.prodMk
      ((measurable_const.max measurable_snd.fst).prodMk measurable_snd.snd))
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro a
  simpa only [solution, max_eq_right (le_max_left (0:ℝ) a.2.1)] using!
    (series_sum K ha (h a.1) (le_max_left 0 a.2.1) a.2.2).tendsto_sum_nat

theorem sum_series_bound (K : Kernel m) {g : Density} (ha : 0 ≤ A) (h : ∀ z, |g z| ≤ A)
    (ht : 0 ≤ t) (z : Point) :
    |solution K g t z| ≤ Real.exp (2*K.L*t)*A*2 := by
  rw [solution, max_eq_right ht, ← Real.norm_eq_abs]
  have hs := (series_sum K ha h ht z).summable.norm
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum (g := fun n : ℕ => Real.exp (2*K.L*t)*A*(1/2)^n)
    (fun n => term_estimate K ha h n ht z)
    (summable_geometric_two.mul_left (Real.exp (2*K.L*t)*A))).trans_eq
  rw [tsum_mul_left, tsum_geometric_two]

theorem geometric_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f d : α → ℝ} (hd : Integrable d μ)
    (hm : ∀ n, Measurable (F n))
    (hb : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ d x * (1/2)^n)
    (he : ∀ᵐ x ∂μ, HasSum (fun n => F n x) (f x)) :
    HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, f x ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun n x => d x * (1/2)^n)
    (fun n => (hm n).aestronglyMeasurable) hb
    (ae_of_all _ (fun x => summable_geometric_two.mul_left (d x))) ?_ he
  simp_rw [tsum_mul_left, tsum_geometric_two]
  exact hd.mul_const _

theorem gain_sum (K : Kernel m) {g : Density} (hg : Measurable g) (ha : 0 ≤ A)
    (h : ∀ z, |g z| ≤ A) (ht : 0 ≤ t) (z : Point) :
    HasSum (fun n => gainX K (term K g n t) z) (gainX K (solution K g t) z) := by
  refine geometric_integral (F := fun n w => K.k z.2 w * term K g n t (z.1,w))
    (f := fun w => K.k z.2 w * solution K g t (z.1,w))
    ((K.integrable z.2).abs.mul_const (Real.exp (2*K.L*t)*A)) ?_ ?_ ?_
  · intro n
    exact (K.meas_row _).mul ((term_slice K hg n).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  · intro n
    filter_upwards with w
    rw [abs_mul, mul_assoc |K.k z.2 w|]
    exact mul_le_mul_of_nonneg_left (term_estimate K ha h n ht _) (abs_nonneg _)
  · filter_upwards with w
    exact (series_sum K ha h ht _).mul_left _

theorem series_duhamel (K : Kernel m) {g : Density} (hg : Measurable g) (ha : 0 ≤ A)
    (h : ∀ z, |g z| ≤ A) (ht : 0 ≤ t) (z : Point) :
    solution K g t z = weight (nu m z.2) t 0 * g (flow (-t) z) +
      ∫ r in (0:ℝ)..t, weight (nu m z.2) t r * gainX K (solution K g r) (flow (r-t) z) := by
  have hL := K.pos
  have he : HasSum (fun n => term K g (n+1) t z)
      (∫ r in Ioc (0:ℝ) t, weight (nu m z.2) t r * gainX K (solution K g r) (flow (r-t) z)) := by
    simp only [term]
    refine geometric_integral (F := fun n r => weight (nu m z.2) t r *
      gainX K (term K g n r) (flow (r-t) z))
      (integrable_const (K.L * (Real.exp (2*K.L*t)*A))) ?_ ?_ ?_
    · intro n
      exact (show Measurable (weight (nu m z.2) t) by unfold weight; fun_prop).mul
        (gain_meas K (term_slice K hg n) (by unfold flow; fun_prop))
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [abs_mul, abs_of_pos (weight_pos _ _ _)]
      apply (mul_le_of_le_one_left (abs_nonneg _)
        (weight_le_one ((frequency m).nu_pos _).le hr.2)).trans
      rw [mul_assoc K.L]
      refine gain_bound _ (by positivity) ?_ _
      intro p
      apply (term_estimate K ha h n hr.1.le p).trans
      gcongr
      exact hr.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (gain_sum K hg ha h hr.1.le _).mul_left _
  rw [intervalIntegral.integral_of_le ht]
  have hs := (hasSum_nat_add_iff' 1).mpr (series_sum K ha h ht z)
  have heq := hs.unique he
  simp only [Finset.range_one, Finset.sum_singleton, term] at heq
  linarith only [heq]

/-- No existence or regularity assumption on a sup-norm semigroup. -/
def evolution (K : Kernel m) : Evolution K where
  S := solution K
  measurable g hg hb := by
    obtain ⟨A,h⟩ := hb
    have ha := (abs_nonneg _).trans (h (0,0))
    exact (solution_meas K (g := fun _ : Unit => g) (hg.comp measurable_snd)
      ha (fun _ => h)).comp ((measurable_const (a := ())).prodMk measurable_id)
  family f hf hb := by
    obtain ⟨A,h⟩ := hb
    exact solution_meas K (g := fun s z => f (s,z)) hf
      ((abs_nonneg _).trans (h (0,0,0))) (fun _ _ => h _)
  bounded g _ hb T _ := by
    obtain ⟨A,h⟩ := hb
    have ha := (abs_nonneg _).trans (h (0,0))
    have hl := K.pos
    refine ⟨Real.exp (2*K.L*T)*A*2,fun r hr z => (sum_series_bound K ha h hr.1 z).trans ?_⟩
    gcongr
    exact hr.2
  duhamel g hg hb t ht z := by
    obtain ⟨A,h⟩ := hb
    exact series_duhamel K hg ((abs_nonneg _).trans (h (0,0))) h ht z

end
end ExactFluid.DampedCore
