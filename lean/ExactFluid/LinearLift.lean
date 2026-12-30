-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.LinearLift
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem tendsto_triangle_average (g : ℝ × ℝ → E) (hg : Continuous g) :
    Tendsto (fun t : ℝ => t⁻¹ • (∫ s in (0:ℝ)..t, g (t, s)))
      (𝓝[>] 0) (𝓝 (g (0, 0))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hc : ContinuousAt g ((0, 0) : ℝ × ℝ) := hg.continuousAt
  obtain ⟨δ, hδ, hnear⟩ :=
    Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht htδ
  change 0 < t at ht
  change t < δ at htδ
  have hsmall : ∀ s : ℝ, 0 ≤ s → s ≤ t →
      ‖g (t, s) - g (0, 0)‖ ≤ ε / 2 := by
    intro s hs hst
    have hclose : dist (g (t, s)) (g (0, 0)) < ε / 2 := by
      apply hnear
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · simpa [Real.dist_eq, abs_of_pos ht] using htδ
      · simpa [Real.dist_eq, abs_of_nonneg hs] using hst.trans_lt htδ
    simpa only [dist_eq_norm] using hclose.le
  have hbound :
      ‖∫ s in (0:ℝ)..t, (g (t, s) - g (0, 0))‖ ≤
        ε / 2 * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le ht.le] at hs
    exact hsmall s hs.1.le hs.2
  have hct : Continuous (fun s : ℝ => g (t, s)) :=
    hg.comp (show Continuous (fun s : ℝ => (t, s)) from
      continuous_const.prodMk continuous_id)
  have hcst : Continuous (fun _ : ℝ => g (0, 0)) := continuous_const
  have hdiff :
      t⁻¹ • (∫ s in (0:ℝ)..t, g (t, s)) - g (0, 0) =
        t⁻¹ • (∫ s in (0:ℝ)..t, (g (t, s) - g (0, 0))) := by
    rw [intervalIntegral.integral_sub (hct.intervalIntegrable 0 t)
      (hcst.intervalIntegrable 0 t), intervalIntegral.integral_const,
      sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * (ε / 2 * |t - 0|) :=
      mul_le_mul_of_nonneg_left hbound (inv_pos.mpr ht).le
    _ = ε / 2 := by
      rw [sub_zero, abs_of_pos ht, mul_comm (ε / 2), ← mul_assoc,
        inv_mul_cancel₀ ht.ne', one_mul]
    _ < ε := half_lt_self hε

theorem restore (U : ℝ → E →L[ℂ] E) (K : E →L[ℂ] E)
    (hU : Continuous (fun p : ℝ × E => U p.1 p.2)) (hz : ∀ x, U 0 x = x)
    (f : ℝ → E) (hf : Continuous f) (x y : E) (h0 : f 0 = x)
    (hd : ∀ t > (0:ℝ), f t = U t x + ∫ s in (0:ℝ)..t, U (t-s) (K (f s)))
    (h : Tendsto (fun t : ℝ => t⁻¹ • (U t x - x)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun t : ℝ => t⁻¹ • (f t - x)) (𝓝[>] 0) (𝓝 (y + K x)) := by
  let g : ℝ × ℝ → E := fun p => U (p.1 - p.2) (K (f p.2))
  have hg : Continuous g := by
    have htime : Continuous (fun p : ℝ × ℝ => p.1 - p.2) :=
      continuous_fst.sub continuous_snd
    have hvec : Continuous (fun p : ℝ × ℝ => K (f p.2)) :=
      K.continuous.comp (hf.comp continuous_snd)
    exact hU.comp (htime.prodMk hvec)
  have hg0 : g (0, 0) = K x := by
    simp [g, hz, h0]
  have havg := tendsto_triangle_average g hg
  rw [hg0] at havg
  refine (h.add havg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [g, hd t ht, smul_sub, smul_add]
  abel

end ExactFluid.LinearLift
end
