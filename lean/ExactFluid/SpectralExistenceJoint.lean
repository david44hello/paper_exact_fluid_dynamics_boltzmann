-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralDuhamel

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralExistence
open MeasureTheory Set Filter Topology Real Spectrum SpectralSplit
open scoped ENNReal NNReal RealInnerProductSpace

open SpectralSplit.Duhamel
open TopologicalSpace

/-- Select a representative at every time by taking rapidly convergent
approximations from a fixed countable family. -/
theorem joint {F : ℝ → Ry} (hc : Continuous F) :
    ∃ H : Representative, Measurable (Function.uncurry H) ∧
      ∀ t, ∀ᵐ z : Phase, H t z = F t z := by
  classical
  let d := denseSeq ℝ
  have hex (n : ℕ) (t : ℝ) : ∃ k, dist (F t) (F (d k)) < (1/2:ℝ)^n := by
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t))
      ((1/2:ℝ)^n) (by positivity)
    obtain ⟨k,hk⟩ := (denseRange_denseSeq ℝ).exists_dist_lt t hδ
    exact ⟨k, by rw [dist_comm]; exact h (by rwa [dist_comm])⟩
  let k (n : ℕ) (t : ℝ) := Nat.find (hex n t)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (hex n) (fun _ => (isOpen_lt (hc.dist continuous_const)
      continuous_const).measurableSet)
  let G (n : ℕ) (t : ℝ) := F (d (k n t))
  have hm (n : ℕ) : Measurable fun a : ℝ × Phase => G n a.1 a.2 := by
    have h : Measurable fun a : ℕ × Phase => F (d a.1) a.2 :=
      measurable_from_prod_countable_right fun j => (Lp.stronglyMeasurable (F (d j))).measurable
    exact h.comp (((hk n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun t z => limsup (fun n => G n t z) atTop, Measurable.limsup hm, fun t => ?_⟩
  have hs : Summable fun n => ‖F t - G n t‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => by rw [← dist_eq_norm]; exact (Nat.find_spec (hex n t)).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1))
  have ha : ∀ᵐ z : Phase, Summable fun n => ‖(F t - G n t) z‖ := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa [Lp.eNorm_def] using
      (tsum_eNorm_ne_top_iff_summable_norm (f := fun n => F t - G n t)).mpr hs
  filter_upwards [ha,ae_all_iff.mpr fun n => Lp.coeFn_sub (F t) (G n t)] with z hz he
  have ht : Tendsto (fun n => G n t z) atTop (𝓝 (F t z)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [he,Pi.sub_apply,← dist_eq_norm,dist_comm (F t z)] using hz.tendsto_atTop_zero
  exact ht.limsup_eq

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem square_norm {α : Type} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℝ 2 ν) : (∫ z, (u z)^2 ∂ν) = ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial,pow_two]

omit [IsFiniteMeasure μ] in
/-- Fubini for continuous L² paths on compact time intervals. -/
theorem joint_square {F : ℝ → Ry} {H : Representative}
    (hi : Integrable (fun s => ‖F s‖^2) μ)
    (hm : Measurable (Function.uncurry H))
    (he : ∀ᵐ s ∂μ, ∀ᵐ z : Phase, H s z = F s z) :
    Integrable (fun a : ℝ × Phase => (H a.1 a.2)^2) (μ.prod volume) := by
  apply (integrable_prod_iff (hm.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [he] with s hs
    exact (Lp.memLp (F s)).integrable_sq.congr (hs.mono fun _ h => congrArg (· ^ 2) h.symm)
  · apply hi.congr
    filter_upwards [he] with s hs
    rw [← square_norm (F s)]
    apply integral_congr_ae
    filter_upwards [hs] with z hz
    simp [hz, Real.norm_of_nonneg (sq_nonneg _)]

private theorem scalar_bound {g : ℝ → ℝ} (hg : MemLp g 2 μ) :
    (∫ t, g t ∂μ)^2 ≤ ‖(memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _‖^2 *
      (∫ t, (g t)^2 ∂μ) := by
  have h1 := memLp_const (μ := μ) (p := 2) (1:ℝ)
  have he : (∫ t, g t ∂μ) = ⟪h1.toLp _,hg.toLp _⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp,hg.coeFn_toLp] with t ht hv
    rw [ht,hv]; simp [RCLike.inner_apply]
  have he' : (∫ t, (g t)^2 ∂μ) = ‖hg.toLp _‖^2 := by
    rw [← square_norm (hg.toLp _)]
    exact integral_congr_ae (hg.coeFn_toLp.mono fun _ h => congrArg (· ^ 2) h.symm)
  rw [he,he',← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) _ _) 2

/-- Reverse the pairing argument of SpectralDuhamel, first checking that
the pointwise integral belongs to L² by Cauchy-Schwarz in time. -/
theorem integral_ae {F : ℝ → Ry} {H : Representative}
    (hi : Integrable F μ) (hi₂ : Integrable (fun s => ‖F s‖^2) μ)
    (hm : Measurable (Function.uncurry H))
    (he : ∀ᵐ s ∂μ, ∀ᵐ z : Phase, H s z = F s z) :
    ∀ᵐ z : Phase, (∫ s, F s ∂μ) z = ∫ s, H s z ∂μ := by
  have h := joint_square hi₂ hm he
  have mg : Measurable (fun z => ∫ s, H s z ∂μ) :=
    MemoryPDE.integral_meas (hm.comp measurable_swap)
  have hg : MemLp (fun z => ∫ s, H s z ∂μ) 2 volume := by
    apply (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr
    apply (h.integral_prod_right.const_mul (‖(memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _‖^2)).mono'
      (mg.pow_const 2).aestronglyMeasurable
    filter_upwards [h.prod_left_ae] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact scalar_bound ((memLp_two_iff_integrable_sq
      (hm.comp measurable_prodMk_right).aestronglyMeasurable).mpr hz)
  have eq : (∫ s, F s ∂μ) = hg.toLp _ := by
    apply ext_inner_left ℝ
    intro w
    rw [integral_pair _ hi hm he w,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with z hz
    simp [RCLike.inner_apply,hz]
  rw [eq]
  exact hg.coeFn_toLp

end ExactFluid.SpectralExistence
end
