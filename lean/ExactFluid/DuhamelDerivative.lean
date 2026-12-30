-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.DuhamelDerivative
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem free (U : ℝ → E →L[ℂ] E) (K : E →L[ℂ] E)
    (hU : Continuous (fun p : ℝ × E => U p.1 p.2)) (hz : ∀ x, U 0 x = x)
    (f : ℝ → E) (hf : Continuous f) (x y : E) (h0 : f 0 = x)
    (hd : ∀ t > (0:ℝ), f t = U t x + ∫ s in (0:ℝ)..t, U (t-s) (K (f s)))
    (h : Tendsto (fun t : ℝ => t⁻¹ • (f t - x)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun t : ℝ => t⁻¹ • (U t x - x)) (𝓝[>] 0) (𝓝 (y - K x)) := by
  let F : ℝ × ℝ → E := fun p => U (p.1 - p.2) (K (f p.2))
  have hF : Continuous F := by
    have hp : Continuous (fun p : ℝ × ℝ => (p.1 - p.2, K (f p.2))) :=
      (continuous_fst.sub continuous_snd).prodMk
        (K.continuous.comp (hf.comp continuous_snd))
    exact hU.comp hp
  have hF0 : F (0, 0) = K x := by
    simp [F, h0, hz]
  have havg :
      Tendsto (fun t : ℝ => t⁻¹ • (∫ s in (0:ℝ)..t, F (t, s)))
        (𝓝[>] 0) (𝓝 (K x)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hc : ContinuousAt F ((0, 0) : ℝ × ℝ) := hF.continuousAt
    obtain ⟨δ, hδ, hbound⟩ :=
      Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht htδ
    change 0 < t at ht
    have hFt : Continuous (fun s : ℝ => F (t, s)) := by
      have hp : Continuous (fun s : ℝ => (t, s)) :=
        continuous_const.prodMk continuous_id
      exact hF.comp hp
    have hK : Continuous (fun _ : ℝ => K x) := continuous_const
    have hnorm :
        ‖∫ s in (0:ℝ)..t, (F (t, s) - K x)‖ ≤ ε / 2 * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      have hsI : s ∈ Icc (0:ℝ) t := by
        rw [Set.uIoc_of_le ht.le] at hs
        exact ⟨hs.1.le, hs.2⟩
      rw [← dist_eq_norm, ← hF0]
      apply le_of_lt
      apply hbound
      change max (dist t (0 : ℝ)) (dist s (0 : ℝ)) < δ
      rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos ht, abs_of_nonneg hsI.1]
      exact max_lt htδ (lt_of_le_of_lt hsI.2 htδ)
    rw [sub_zero, abs_of_pos ht] at hnorm
    rw [dist_eq_norm]
    calc
      ‖t⁻¹ • (∫ s in (0:ℝ)..t, F (t, s)) - K x‖ =
          ‖t⁻¹ • (∫ s in (0:ℝ)..t, (F (t, s) - K x))‖ := by
            rw [intervalIntegral.integral_sub (hFt.intervalIntegrable 0 t)
              (hK.intervalIntegrable 0 t), intervalIntegral.integral_const,
              sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      _ = t⁻¹ * ‖∫ s in (0:ℝ)..t, (F (t, s) - K x)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      _ ≤ t⁻¹ * (ε / 2 * t) :=
            mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr ht).le
      _ = ε / 2 := by
            rw [mul_comm (ε / 2) t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      _ < ε := half_lt_self hε
  refine (h.sub havg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  change t⁻¹ • (f t - x) - t⁻¹ • (∫ s in (0:ℝ)..t, U (t-s) (K (f s))) =
    t⁻¹ • (U t x - x)
  rw [← smul_sub, hd t ht]
  apply congrArg (fun z : E => t⁻¹ • z)
  abel

end ExactFluid.DuhamelDerivative
end
