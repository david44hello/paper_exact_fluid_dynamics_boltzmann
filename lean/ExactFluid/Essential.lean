-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FrequencySpectrum

@[expose] public section

noncomputable section
namespace ExactFluid.FrequencySpectrum
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open HighFrequency

/-! # Spectral inclusion for compact perturbations of the velocity multiplier

The closure of the range of the symbol lies in the spectrum for every wave vector.
A bounded inverse would make its composition with the compact perturbation
uniformly close to the identity on unit vectors supported in a small ball.
Normalized indicators of disjoint annuli in that ball rule this out.
-/

namespace Essential

/-- Continuity of the physical collision rate follows by centering and scaling
the differentiable radial rate of the unit Maxwellian. -/
theorem continuous_collisionRate (m : Maxwell) : Continuous (collisionRate m.value) := by
  let U := LinearIsometryEquiv.refl ℝ Velocity
  have he : collisionRate m.value =
      fun v => scale m * UnitGas.ν ‖(Physical.coord m U).symm v‖ := by
    funext v
    rw [← Physical.rate_coord m U, Homeomorph.apply_symm_apply]
  have hν : Continuous UnitGas.ν :=
    continuous_iff_continuousAt.mpr fun r => (ExactFluid.Frequency.derivative r).2.continuousAt
  rw [he]
  exact continuous_const.mul (hν.comp (Physical.coord m U).symm.continuous.norm)

/-- The multiplication symbol is continuous in the physical velocity. -/
theorem continuous_symbol (m : Maxwell) (k : Velocity) : Continuous (symbol m k) := by
  have hν := continuous_collisionRate m
  unfold symbol
  fun_prop

/-- Near some velocity the symbol is uniformly close to the prescribed spectral
point and the collision rate is bounded there as well. -/
theorem small_symbol_ball (m : Maxwell) (k : Velocity) (z : ℂ)
    (hz : z ∈ closure (range (symbol m k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Velocity) (r C : ℝ), 0 < r ∧
      (∀ v ∈ Metric.ball a r, ‖(collisionRate m.value v : ℂ)‖ ≤ C) ∧
      (∀ v ∈ Metric.ball a r, ‖symbol m k v - z‖ ≤ ε) := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hz ε hε
  rw [dist_comm, dist_eq_norm] at ha
  let C := ‖(collisionRate m.value a : ℂ)‖ + 1
  have hν : Continuous (fun v => ‖(collisionRate m.value v : ℂ)‖) :=
    (Complex.continuous_ofReal.comp (continuous_collisionRate m)).norm
  have h₁ : ∀ᶠ v in 𝓝 a, ‖(collisionRate m.value v : ℂ)‖ < C :=
    (hν.tendsto a).eventually (gt_mem_nhds (lt_add_one _))
  have h₂ : ∀ᶠ v in 𝓝 a, ‖symbol m k v - z‖ < ε :=
    (((continuous_symbol m k).sub continuous_const).norm.tendsto a).eventually (gt_mem_nhds ha)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  exact ⟨a, r, C, hr, fun _ hv => (h hv).1.le, fun _ hv => (h hv).2.le⟩

/-- For vectors supported in a set, a bound on the multiplier on that set
suffices both for square integrability and for the pointwise norm estimate. -/
theorem localized_product {s : Set Velocity} {x : Y₀} (hx : ∀ᵐ v, v ∉ s → x v = 0)
    {g : Velocity → ℂ} (hg : Continuous g) {C : ℝ} (hb : ∀ v ∈ s, ‖g v‖ ≤ C) :
    MemLp (fun v => g v * x v) 2 ∧ ∀ᵐ v, ‖g v * x v‖ ≤ C * ‖x v‖ := by
  have h : ∀ᵐ v, ‖g v * x v‖ ≤ C * ‖x v‖ := by
    filter_upwards [hx] with v hv
    by_cases hvs : v ∈ s
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb v hvs) (norm_nonneg _)
    · simp [hv hvs]
  exact ⟨(Lp.memLp x).of_le_mul
    (hg.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable) h, h⟩

/-- A nonempty open set of finite volume supports a unit vector in the velocity space. -/
theorem unit_on_open {s : Set Velocity} (hs : IsOpen s) (hne : s.Nonempty)
    (hfin : volume s < ∞) :
    ∃ x : Y₀, ‖x‖ = 1 ∧ ∀ᵐ v, v ∉ s → x v = 0 := by
  let u : Y₀ := indicatorConstLp 2 hs.measurableSet hfin.ne (1 : ℂ)
  have hu : 0 < ‖u‖ := by
    have hvol : 0 < volume.real s := ENNReal.toReal_pos (hs.measure_pos volume hne).ne' hfin.ne
    unfold u
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos hvol _
  refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hu.ne']
  · have hrep : ⇑u =ᵐ[volume] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul ‖u‖⁻¹ u, hrep] with v hv hv' hvs
    rw [hv, Pi.smul_apply, hv', indicator_of_notMem hvs, smul_zero]

/-- Disjoint open annuli yield a sequence of unit vectors in any velocity ball,
with distances bounded below independently of the radius. -/
theorem separated_units (a : Velocity) {r : ℝ} (hr : 0 < r) :
    ∃ x : ℕ → Y₀, (∀ n, ‖x n‖ = 1) ∧
      (∀ n, ∀ᵐ v, v ∉ Metric.ball a r → x n v = 0) ∧
      ∀ i j, i < j → 1 ≤ dist (x i) (x j) := by
  obtain ⟨ρ, hρ, hbounds, _⟩ := exists_seq_strictAnti_tendsto' hr
  let s (n : ℕ) := {v : Velocity | ρ (n + 1) < dist v a ∧ dist v a < ρ n}
  have hopen (n : ℕ) : IsOpen (s n) :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hne (n : ℕ) : (s n).Nonempty := by
    obtain ⟨t, ht, ht'⟩ := exists_between (hρ (Nat.lt_succ_self n))
    obtain ⟨b, hb⟩ := exists_norm_eq Velocity ((hbounds (n + 1)).1.trans ht).le
    exact ⟨b + a, by simpa only [s, mem_ofPred_eq, dist_add_self_left, hb] using And.intro ht ht'⟩
  have hsub (n : ℕ) : s n ⊆ Metric.ball a r :=
    fun _ hv => Metric.mem_ball.mpr (hv.2.trans (hbounds n).2)
  have hfin (n : ℕ) : volume (s n) < ∞ :=
    (measure_mono (hsub n)).trans_lt measure_ball_lt_top
  choose x hx hs using fun n => unit_on_open (hopen n) (hne n) (hfin n)
  refine ⟨x, hx, fun n => ?_, fun i j hij => ?_⟩
  · filter_upwards [hs n] with v hv h
    exact hv (fun hvs => h (hsub n hvs))
  · rw [dist_eq_norm, ← hx i]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hs i, hs j, Lp.coeFn_sub (x i) (x j)] with v hi hj hv
    rw [hv, Pi.sub_apply]
    by_cases h : v ∈ s i
    · have h' : v ∉ s j := fun hmem =>
        (hρ.antitone (Nat.succ_le_of_lt hij)).not_gt (h.1.trans hmem.2)
      rw [hj h', sub_zero]
    · rw [hi h, norm_zero]
      exact norm_nonneg _

/-- A compact operator cannot approximate the identity within a quarter on all
unit vectors supported in a nonempty velocity ball. -/
theorem compact_obstruction (T : Y₀ →L[ℂ] Y₀) (hT : IsCompactOperator T)
    (a : Velocity) {r : ℝ} (hr : 0 < r)
    (h : ∀ x : Y₀, ‖x‖ = 1 → (∀ᵐ v, v ∉ Metric.ball a r → x v = 0) →
      dist x (T x) ≤ 1 / 4) : False := by
  obtain ⟨x, hx, hs, hd⟩ := separated_units a hr
  obtain ⟨s, hcompact, hsub⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := T.toLinearMap) hT 1
  have hmem (n : ℕ) : T (x n) ∈ s :=
    hsub ⟨x n, by simp [Metric.mem_closedBall, hx n], rfl⟩
  obtain ⟨y, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1 / 2) (by norm_num)
  let i := φ N
  let j := φ (N + 1)
  have hclose : dist (T (x i)) (T (x j)) < 1 / 2 :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hi := h (x i) (hx i) (hs i)
  have hj := h (x j) (hx j) (hs j)
  rw [dist_comm] at hj
  linarith [hd i j (hφ (Nat.lt_succ_self N)), dist_triangle (x i) (T (x i)) (x j),
    dist_triangle (T (x i)) (T (x j)) (x j)]

end Essential

open Essential

/-- Spectral inclusion following Theorem 4.1. For any compact perturbation and
any wave vector, no point in the closure of the symbol range admits a bounded
resolvent on the physical multiplication domain. -/
theorem essential (m : Maxwell) (k : Velocity) (K : Y₀ →L[ℂ] Y₀) (z : ℂ)
    (hc : IsCompactOperator K) (hz : z ∈ closure (range (symbol m k))) :
    ¬ Resolves m k K z := by
  rintro ⟨R, hR⟩
  let ε := (1 / 4 : ℝ) / (‖R‖ + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : ‖R‖ * ε ≤ 1 / 4 := by
    unfold ε
    rw [mul_comm, div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨a, r, C, hr, hν, hσ⟩ := small_symbol_ball m k z hz hε
  apply compact_obstruction (R.comp K) (hc.clm_comp R) a hr
  intro x hx hs
  -- The local rate bound puts every test vector in the multiplication domain.
  have hdom : Physical.domain m x :=
    (localized_product hs (Complex.continuous_ofReal.comp (continuous_collisionRate m)) hν).1
  let g := fun v => symbol m k v - z
  have hg : Continuous g := (continuous_symbol m k).sub continuous_const
  obtain ⟨hmem, hb⟩ := localized_product hs hg hσ
  let y : Y₀ := hmem.toLp _
  have hy : ⇑y =ᵐ[volume] fun v => g v * x v := hmem.coeFn_toLp
  have hnorm : ‖y‖ ≤ ε * ‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hy, hb] with v hv h
    rw [hv]
    exact h
  -- Applying the inverse to the graph gives the error as the image of the small term.
  have hinv : R (K x + y) = x := by
    apply (hR x _).mpr
    refine ⟨hdom, ?_⟩
    filter_upwards [Lp.coeFn_add (K x) y, hy] with v hv hv'
    rw [hv, Pi.add_apply, hv']
  rw [map_add] at hinv
  have he : x - (R.comp K) x = R y := sub_eq_of_eq_add' hinv.symm
  rw [dist_eq_norm, he]
  rw [hx, mul_one] at hnorm
  exact (R.le_opNorm y).trans
    ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans hsmall)

end ExactFluid.FrequencySpectrum
end
