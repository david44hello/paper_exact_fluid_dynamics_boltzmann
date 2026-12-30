-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedIteration

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Duhamel iteration and absorption for homogeneous Borel data. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {E : Evolution K} {t s A M : ℝ}

/-- Interchange the row and a finite time integral, including the
integrability needed to split off a free-flight term. -/
theorem row_swap {k : Velocity → ℝ} (hk : Integrable k) (hm : Measurable k)
    (hs : 0 ≤ s) {f : ℝ → Velocity → ℝ} (hf : Measurable (Function.uncurry f))
    (hb : ∀ r ∈ Icc 0 s, ∀ w, |f r w| ≤ M) :
    Integrable (fun w => k w * ∫ r in (0:ℝ)..s, f r w) ∧
    (∫ w, k w * ∫ r in (0:ℝ)..s, f r w) =
      ∫ r in (0:ℝ)..s, ∫ w, k w * f r w := by
  let μ := volume.restrict (Ioc (0:ℝ) s)
  have h : Integrable (Function.uncurry (fun r w => k w * f r w)) (μ.prod volume) := by
    have hi : Integrable (fun _ => M) μ := integrable_const _
    refine (hi.mul_prod hk.abs).mono' (((hm.comp measurable_snd).mul hf).aestronglyMeasurable) ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (((hm.comp measurable_snd).mul hf).norm) (measurable_const.mul
        (hm.abs.comp measurable_snd)))).mpr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := s))]
      with r hr
    filter_upwards with w
    change ‖k w * f r w‖ ≤ M * |k w|
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb r (Ioc_subset_Icc_self hr) w) (abs_nonneg _)
  simp_rw [intervalIntegral.integral_of_le hs, ← integral_const_mul]
  exact ⟨h.integral_prod_right, (integral_integral_swap h).symm⟩

theorem meas_orbit (E : Evolution K) {g : Density} (hg : Measurable g)
    (h : ∀ z, |g z| ≤ A) (s : ℝ) : Measurable (E.S g s) :=
  (E.measurable g hg ⟨A,h⟩).comp (measurable_const.prodMk measurable_id)

theorem gain_duhamel (E : Evolution K) {g : Density} (hg : Measurable g)
    (h : ∀ z, |g z| ≤ A) (hs : 0 ≤ s) (z : Point) :
    gainX K (E.S g s) z =
      (∫ w, K.k z.2 w * (weight (nu m w) s 0 * g (flow (-s) (z.1,w)))) +
      ∫ r in (0:ℝ)..s, second K (s-r) (E.S g r) z := by
  let f (r : ℝ) (w : Velocity) :=
    weight (nu m w) s r * gainX K (E.S g r) (flow (r-s) (z.1,w))
  have hf : Measurable (Function.uncurry f) := by
    have hS := E.measurable g hg ⟨A,h⟩
    refine Measurable.mul (by unfold weight; fun_prop) ?_
    exact gain_meas K (g := fun a : ℝ × Velocity => E.S g a.1)
      (z := fun a => flow (a.1-s) (z.1,a.2))
      (hS.comp (measurable_fst.fst.prodMk measurable_snd)) (by unfold flow; fun_prop)
  obtain ⟨B,hB⟩ := E.bounded g hg ⟨A,h⟩ s hs
  have hb : ∀ r ∈ Icc 0 s, ∀ w, |f r w| ≤ K.L * B := by
    intro r hr w
    have hp := (abs_nonneg _).trans (hB r hr z)
    unfold f
    rw [abs_mul, abs_of_pos (weight_pos _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (weight_le_one ((frequency m).nu_pos _).le hr.2)).trans (gain_bound _ hp (hB r hr) _)
  obtain ⟨hi, he⟩ := row_swap (K.integrable z.2) (K.meas_row z.2) hs hf hb
  have h₀ : Integrable (fun w => K.k z.2 w *
      (weight (nu m w) s 0 * g (flow (-s) (z.1,w)))) := by
    refine ((K.integrable z.2).abs.mul_const A).mono' ?_ ?_
    · exact ((K.meas_row _).mul ((show Measurable (fun w => weight (nu m w) s 0)
        by unfold weight; fun_prop).mul (hg.comp (by unfold flow; fun_prop)))).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weight_pos _ _ _)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
      (weight_le_one ((frequency m).nu_pos _).le hs)).trans (h _)) (abs_nonneg _)
  unfold gainX
  simp_rw [E.duhamel g hg ⟨A,h⟩ s hs, mul_add]
  rw [integral_add h₀ hi, he]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only [second, f, weight, sub_zero, neg_sub]

variable {σ b Λ : ℝ}

theorem kernel_integral (hb : 0 < b) (ha : 0 ≤ A) (s : ℝ) :
    (∫ r in (0:ℝ)..s, weight b s r * A) ≤ A / b := by
  have he := exp_integral b s
  rw [intervalIntegral.integral_mul_const] at he
  rw [intervalIntegral.integral_mul_const, le_div_iff₀ hb, mul_right_comm, he]
  exact mul_le_of_le_one_left ha (sub_le_self _ (weight_pos _ _ _).le)

theorem time_bound {f : ℝ → ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hΛ : 0 < Λ)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ r ∈ Icc 0 s, Real.exp (σ*s) * |f r| ≤ weight b s r * A + weight Λ s r * M) :
    Real.exp (σ*s) * |∫ r in (0:ℝ)..s, f r| ≤ A/b + M/Λ := by
  rw [← abs_of_pos (Real.exp_pos (σ*s)), ← abs_mul, ← intervalIntegral.integral_const_mul,
    ← Real.norm_eq_abs]
  have hi (b d : ℝ) : IntervalIntegrable (fun r => weight b s r * d) volume 0 s :=
    (show Continuous (fun r => weight b s r * d) by unfold weight; fun_prop).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hs ?_ ((hi b A).add (hi Λ M))).trans ?_
  · filter_upwards with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact h r (Ioc_subset_Icc_self hr)
  · rw [intervalIntegral.integral_add (hi b A) (hi Λ M)]
    exact add_le_add (kernel_integral hb hA _) (kernel_integral hΛ hM _)

theorem time_single {f : ℝ → ℝ} (hs : 0 ≤ s) (hb : 0 < b) (hA : 0 ≤ A)
    (h : ∀ r ∈ Icc 0 s, Real.exp (σ*s) * |f r| ≤ weight b s r * A) :
    Real.exp (σ*s) * |∫ r in (0:ℝ)..s, f r| ≤ A/b := by
  simpa using time_bound (σ := σ) (f := f) hs hb hb hA le_rfl
    (fun r hr => by simpa using h r hr)

/-- Choose the truncation and the short time independently of ε. Only
afterwards choose a spatial exponent that the remaining free decay pays for. -/
theorem second_integral (G : LocalEstimate E) :
    ∃ σ > (0:ℝ), ∃ b > (0:ℝ), σ + b ≤ (frequency m).c ∧
    ∃ D ≥ (0:ℝ), ∀ (g : Density) (A : ℝ), Measurable g → 0 ≤ A → (∀ z, |g z| ≤ A) →
      ∀ s ≥ 0, ∀ M ≥ 0, (∀ r ∈ Icc 0 s, ∀ z, Real.exp (σ*r)*|E.S g r z| ≤ M) →
      ∀ z, Real.exp (σ*s) * |∫ r in (0:ℝ)..s, second K (s-r) (E.S g r) z| ≤
        D*A + b/2*M := by
  obtain ⟨ε₁,he,l,hl,hy⟩ := G
  have hν := (frequency m).pos
  have hL := K.pos
  let b := (frequency m).c / 4
  let δ := b^2 / (8 * K.L)
  let Λ := 4 * Real.exp 2 * K.L^2 / b
  have hb : 0 < b := by unfold b; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hΛ : 0 < Λ := by unfold Λ; positivity
  obtain ⟨T⟩ := K.approx δ hδ
  let σ := min (min b l) Λ
  have hσ : 0 < σ := lt_min (lt_min hb hl) hΛ
  have hσb : σ ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hσl : σ ≤ l := (min_le_left _ _).trans (min_le_right _ _)
  have hσΛ : σ ≤ Λ := min_le_right _ _
  have hr := T.radius
  let ε := min ε₁ (b / T.R)
  have hε : 0 < ε := lt_min he (div_pos hb hr)
  have hgap : σ + b + 2*ε*T.R ≤ (frequency m).c := by
    have hh := (le_div_iff₀ hr).mp (show ε ≤ b / T.R from min_le_right _ _)
    linarith only [hh, hσb, show (frequency m).c = 4*b by unfold b; ring]
  obtain ⟨B,hB,hY⟩ := hy ε hε (min_le_left _ _)
  refine ⟨σ,hσ,b,hb,by linarith only [hgap, show 0 < 2*ε*T.R by positivity],
    T.C^2 * Λ^3 * B / b, by positivity, ?_⟩
  intro g A hg ha h s hs M hM hm z
  let U := 2*δ*K.L*M + (T.C^2 * Λ^3 * B)*A
  let V := Real.exp 2 * K.L^2 * M
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  refine (time_bound hs hb hΛ hu hv ?_).trans_eq ?_
  · intro r hr'
    rcases lt_or_ge (s-r) Λ⁻¹ with ht | ht
    · exact (boosted_short K hΛ hr'.2 ht hσΛ hM (hm r hr') z).trans
        (le_add_of_nonneg_left (mul_nonneg (weight_pos _ _ _).le hu))
    obtain ⟨hi,hb'⟩ := hY g A hg ha h r hr'.1 z.1
    exact (boosted_long T hδ hε hΛ hgap hσl hr'.1 ht (meas_orbit E hg h r)
      hM (hm r hr') z hi hB ha hb').trans
        (le_add_of_nonneg_right (mul_nonneg (weight_pos _ _ _).le hv))
  · have he₁ : 2*δ*K.L*M / b = b/4*M := by unfold δ; field_simp; ring
    have he₂ : V / Λ = b/4*M := by unfold V Λ; field_simp
    unfold U
    rw [add_div, he₁, he₂]
    ring

theorem boosted_free (m : Maxwell) (hgap : σ + b ≤ (frequency m).c) (hb : 0 < b)
    (hs : 0 ≤ s) (w : Velocity) :
    Real.exp (σ*s) * weight (nu m w) s 0 ≤ 1 := by
  have e := pay (a := (frequency m).c) hgap hs
  rw [mul_zero, Real.exp_zero, mul_one] at e
  exact (mul_le_mul_of_nonneg_left (attenuate m w hs) (Real.exp_pos _).le).trans
    (e.trans (weight_le_one hb.le hs))

theorem gain_decay (G : LocalEstimate E) :
    ∃ σ > (0:ℝ), ∃ b > (0:ℝ), σ + b ≤ (frequency m).c ∧
    ∃ D ≥ (0:ℝ), ∀ (g : Density) (A : ℝ), Measurable g → 0 ≤ A → (∀ z, |g z| ≤ A) →
      ∀ s ≥ 0, ∀ M ≥ 0, (∀ r ∈ Icc 0 s, ∀ z, Real.exp (σ*r)*|E.S g r z| ≤ M) →
      ∀ z, Real.exp (σ*s) * |gainX K (E.S g s) z| ≤ D*A + b/2*M := by
  obtain ⟨σ,hσ,b,hb,hgap,D,hD,h⟩ := second_integral G
  refine ⟨σ,hσ,b,hb,hgap,K.L+D,add_nonneg K.pos.le hD,?_⟩
  intro g A hg ha hu s hs M hM hm z
  have e := (Real.exp_pos (σ*s)).le
  rw [gain_duhamel E hg hu hs z, add_mul K.L D, add_assoc]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) e).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (h g A hg ha hu s hs M hM hm z)
  rw [← abs_of_nonneg e, ← abs_mul, ← integral_const_mul]
  simp_rw [mul_left_comm (Real.exp (σ*s)) (K.k z.2 _)]
  apply row_bound (K.integrable z.2) (K.row z.2) ha
  intro w
  rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg e (weight_pos _ _ _).le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (boosted_free m hgap hb hs w)).trans (hu _)

/-- The homogeneous estimate in X coordinates. The pointwise supremum
is only used for a bounded Borel representative of the datum. -/
theorem X_decay (G : LocalEstimate E) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ (g : Density) (A : ℝ), Measurable g → 0 ≤ A →
      (∀ z, |g z| ≤ A) → ∀ t ≥ 0, ∀ z, |E.S g t z| ≤ B * Real.exp (-σ*t) * A := by
  obtain ⟨σ,hσ,b,hb,hgap,D,hD,h⟩ := gain_decay G
  refine ⟨σ,hσ,2 * (1 + D/b),by positivity,?_⟩
  intro g A hg ha hu t ht z
  obtain ⟨C,hC⟩ := E.bounded g hg ⟨A,hu⟩ t ht
  let f (s : ℝ) := ⨆ p, |E.S g s p|
  have le (s : ℝ) (hs : s ∈ Icc 0 t) (p : Point) : |E.S g s p| ≤ f s :=
    le_ciSup (show BddAbove (range (fun p => |E.S g s p|)) from
      ⟨C,by rintro _ ⟨u,rfl⟩; exact hC s hs u⟩) p
  have hbdd (s : ℝ) (hs : s ∈ Icc 0 t) : f s ≤ C := ciSup_le (hC s hs)
  have hpos (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ f s := (abs_nonneg _).trans (le s hs z)
  apply (le t ⟨ht,le_rfl⟩ z).trans
  refine (DuhamelSmall.absorb σ ((1 + D/b)*A) (1/2) (by positivity) (by norm_num)
    le_rfl f t ht ⟨C,hbdd⟩ hpos ?_).trans_eq (by ring)
  intro s hs M hM hm
  apply ciSup_le
  intro p
  have hk (r : ℝ) (hr : r ∈ Icc 0 s) (u : Point) :
      Real.exp (σ*r) * |gainX K (E.S g r) u| ≤ D*A + b/2*M := by
    apply h g A hg ha hu r hr.1 M hM _ u
    intro v hv x
    have hvs := hv.2.trans hr.2
    exact (mul_le_mul_of_nonneg_left (le v ⟨hv.1,hvs.trans hs.2⟩ x)
      (Real.exp_pos _).le).trans (hm v ⟨hv.1,hvs⟩)
  have he : Real.exp (σ*s) * |E.S g s p| ≤ (1 + D/b)*A + 1/2*M := by
    rw [E.duhamel g hg ⟨A,hu⟩ s hs.1 p]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    have hfree : Real.exp (σ*s) * |weight (nu m p.2) s 0 * g (flow (-s) p)| ≤ A := by
      rw [abs_mul, abs_of_pos (weight_pos _ _ _), ← mul_assoc]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (boosted_free _ hgap hb hs.1 _)).trans (hu _)
    refine (add_le_add hfree (time_single hs.1 hb
      (by positivity : 0 ≤ D*A + b/2*M) ?_)).trans_eq ?_
    · intro r hr
      rw [abs_mul, abs_of_pos (weight_pos _ _ _), ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (pay (b := b)
        (hgap.trans ((frequency m).min_rate p.2)) hr.2) (abs_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk r hr _) (weight_pos _ _ _).le
    · field_simp
      ring
  exact (unboost he).trans_eq (by ring)

end
end ExactFluid.DampedCore
