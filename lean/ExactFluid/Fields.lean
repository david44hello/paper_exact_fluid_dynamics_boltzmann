-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Coordinates
public import ExactFluid.MomentWeights
public import ExactFluid.MomentFunctional

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Fluid

theorem char_measurable (k : Wave) : Measurable (character k) := by
  unfold character
  apply Continuous.measurable
  fun_prop

theorem char_norm (k : Wave) (x : Box) : ‖character k x‖ = 1 := by
  exact Circle.norm_coe _

theorem cubic_bound (r : ℝ) (hr : 0 ≤ r) :
    (1+r)*(1+r^2) ≤ 3 * (1 + r^3) := by
  nlinarith [mul_nonneg (sq_nonneg (r-1)) (show 0 ≤ r+1 by positivity)]

theorem bounded_functional (q : ℝ) (hq : 6 < q) (f : Phase → ℂ) (hf : Measurable f)
    (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ z : Phase, ‖f z‖ ≤ C * (1 + ‖z.2‖^3)) :
    ∃ L : Gas →L[ℝ] ℂ, ∀ g, L g = ∫ z : Phase, f z * (density q g z : ℂ) := by
  let w := fun z : Phase => f z / ↑(bracket z.2 ^ q)
  have hw : Integrable w := by
    have h1 := integrable_const (μ := (volume : Measure Box)) C
    have h2 := MomentWeights.integrable_cubic q hq
    apply (h1.mul_prod h2).mono' (by apply Measurable.aestronglyMeasurable; unfold w bracket; fun_prop)
    filter_upwards with z
    change ‖f z / ↑(bracket z.2 ^ q)‖ ≤ C * ((1 + ‖z.2‖^3) / bracket z.2 ^ q)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg (bracket_pos z.2).le _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hb z) (Real.rpow_nonneg (bracket_pos z.2).le _)
  obtain ⟨L,hL⟩ := MomentFunctional.functional volume w hw
  refine ⟨L,fun g => (hL g).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with z
  unfold w density
  push_cast
  ring

theorem moment_maps (q : ℝ) (hq : 6 < q) (K : Finset Wave) :
    (∃ J : Gas →L[ℝ] Fields K, ∀ g, J g = moments q K g) ∧
    (∃ Φ : Gas →L[ℝ] Fields K, ∀ g, Φ g = flux q K g) := by
  have hc (v : Velocity) (j : Fin 5) : |invariantTest v j| ≤ 3 * (1 + ‖v‖^3) :=
    (bound_test v j).trans ((le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1 + ‖v‖ by simp)).trans (cubic_bound _ (norm_nonneg v)))
  constructor
  · have h (k : ↥K) (j : Fin 5) := bounded_functional q hq
      (fun z => character k.val z.1 * ↑(invariantTest z.2 j))
      (by have := char_measurable k.val; have := measurable_test j; fun_prop) 3 (by norm_num)
      (by intro z; rw [norm_mul, char_norm, one_mul, Complex.norm_real]; exact hc _ _)
    choose J hJ using h
    refine ⟨ContinuousLinearMap.pi (fun k => ContinuousLinearMap.pi (J k)), ?_⟩
    intro g
    funext k j
    change J k j g = _
    rw [hJ]
    unfold moments
    apply integral_congr_ae
    filter_upwards with z
    push_cast
    ring
  · have h (k : ↥K) (j : Fin 5) := bounded_functional q hq
      (fun z => -Complex.I * character k.val z.1 *
        ↑(inner ℝ (frequencyVector k.val) z.2 * invariantTest z.2 j))
      (by have := char_measurable k.val; have := measurable_test j; fun_prop)
      (3 * ‖frequencyVector k.val‖) (by positivity) (by
        intro z
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, char_norm, one_mul, one_mul,
            Complex.norm_real, norm_mul]
        have hu := norm_inner_le_norm (𝕜 := ℝ) (frequencyVector k.val) z.2
        calc
          _ ≤ (‖frequencyVector k.val‖ * (1 + ‖z.2‖)) * (1+‖z.2‖^2) :=
            mul_le_mul (hu.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))
              (bound_test _ _) (abs_nonneg _) (by positivity)
          _ ≤ _ := by
            rw [mul_assoc]
            exact (mul_le_mul_of_nonneg_left (cubic_bound _ (norm_nonneg _))
              (norm_nonneg _)).trans_eq (by ring))
    choose Φ hΦ using h
    refine ⟨ContinuousLinearMap.pi (fun k => ContinuousLinearMap.pi (Φ k)), ?_⟩
    intro g
    funext k j
    change Φ k j g = _
    rw [hΦ]
    unfold flux
    apply integral_congr_ae
    filter_upwards with z
    push_cast
    ring

end Fluid

end ExactFluid
end
