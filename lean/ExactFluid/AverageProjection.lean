-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.AverageProjection
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev X := Fin 3 → AddCircle (1:ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem average (A : X → E →L[ℝ] E) (hc : Continuous A) (h0 : ∀ x, A 0 x = x)
    (ha : ∀ a b x, A (a+b) x = A a (A b x)) (hn : ∀ a x, ‖A a x‖ = ‖x‖)
    (S : ℝ → E →L[ℝ] E) (hs : ∀ t a x, S t (A a x) = A a (S t x))
    {n : ℕ} (P : Fin n → E →L[ℝ] E) (hP : ∀ x, ∑ j, P j x = x) :
    ∃ Q : Fin n → E →L[ℝ] E, (∀ x, ∑ j, Q j x = x) ∧
      (∀ j a x, Q j (A a x) = A a (Q j x)) ∧
      (∀ j t, ‖(S t).comp (Q j)‖ ≤ ‖(S t).comp (P j)‖) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  have hμ : 0 < μ.real univ := by
    exact ENNReal.toReal_pos
      (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top μ _)
  have hint {V : Type} [NormedAddCommGroup V] {f : X → V}
      (hf : Continuous f) : Integrable f μ := by
    rw [← integrableOn_univ]
    exact hf.continuousOn.integrableOn_compact isCompact_univ
  let F (j : Fin n) (a : X) : E →L[ℝ] E :=
    (A (-a)).comp ((P j).comp (A a))
  have hFc (j : Fin n) : Continuous (F j) := by
    exact (hc.comp continuous_neg).clm_comp
      ((show Continuous (fun _ : X => P j) from continuous_const).clm_comp hc)
  have hFi (j : Fin n) : Integrable (F j) μ := hint (hFc j)
  have hFxc (j : Fin n) (x : E) : Continuous (fun a => F j a x) := by
    exact (hFc j).clm_apply continuous_const
  have hFxi (j : Fin n) (x : E) :
      Integrable (fun a => F j a x) μ := hint (hFxc j x)
  let Q (j : Fin n) : E →L[ℝ] E :=
    (μ.real univ)⁻¹ • (∫ a, F j a ∂μ)
  have happ (j : Fin n) (x : E) :
      Q j x = (μ.real univ)⁻¹ • (∫ a, F j a x ∂μ) := by
    let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
    change ev ((μ.real univ)⁻¹ • (∫ a, F j a ∂μ)) =
      (μ.real univ)⁻¹ • (∫ a, ev (F j a) ∂μ)
    rw [map_smul, ← ev.integral_comp_comm (hFi j)]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro x
    have hsum (a : X) : ∑ j, F j a x = x := by
      change (∑ j, A (-a) (P j (A a x))) = x
      rw [← map_sum, hP, ← ha, neg_add_cancel, h0]
    calc
      ∑ j, Q j x =
          (μ.real univ)⁻¹ • (∑ j, ∫ a, F j a x ∂μ) := by
        simp only [happ, Finset.smul_sum]
      _ = (μ.real univ)⁻¹ • (∫ a, ∑ j, F j a x ∂μ) := by
        rw [integral_finsetSum _ (fun j _ => hFxi j x)]
      _ = x := by
        simp_rw [hsum]
        rw [integral_const, inv_smul_smul₀ hμ.ne']
  · intro j b x
    have heq (a : X) : F j a (A b x) = A b (F j (b + a) x) := by
      change A (-a) (P j (A a (A b x))) =
        A b (A (-(b + a)) (P j (A (b + a) x)))
      rw [← ha a b, ← ha b (-(b + a)),
        show b + -(b + a) = -a by abel, add_comm a b]
    rw [happ, happ, map_smul, ← (A b).integral_comp_comm (hFxi j x)]
    refine congrArg (fun y : E => (μ.real univ)⁻¹ • y) ?_
    calc
      (∫ a, F j a (A b x) ∂μ) =
          ∫ a, A b (F j (b + a) x) ∂μ :=
        integral_congr_ae (Eventually.of_forall heq)
      _ = ∫ a, A b (F j a x) ∂μ :=
        integral_add_left_eq_self (μ := μ) (fun a => A b (F j a x)) b
  · intro j t
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    have hle (a : X) :
        ‖S t (F j a x)‖ ≤ ‖(S t).comp (P j)‖ * ‖x‖ := by
      change ‖S t (A (-a) (P j (A a x)))‖ ≤ _
      rw [hs, hn]
      simpa only [ContinuousLinearMap.comp_apply, hn] using
        ((S t).comp (P j)).le_opNorm (A a x)
    have hsi : Integrable (fun a => S t (F j a x)) μ :=
      hint ((S t).continuous.comp (hFxc j x))
    rw [ContinuousLinearMap.comp_apply, happ, map_smul,
      ← (S t).integral_comp_comm (hFxi j x), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hμ)]
    apply (inv_mul_le_iff₀ hμ).2
    calc
      ‖∫ a, S t (F j a x) ∂μ‖ ≤ ∫ a, ‖S t (F j a x)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _a : X, ‖(S t).comp (P j)‖ * ‖x‖ ∂μ :=
        integral_mono hsi.norm (integrable_const _) hle
      _ = μ.real univ * (‖(S t).comp (P j)‖ * ‖x‖) := by
        rw [integral_const, smul_eq_mul]

end ExactFluid.AverageProjection
end
