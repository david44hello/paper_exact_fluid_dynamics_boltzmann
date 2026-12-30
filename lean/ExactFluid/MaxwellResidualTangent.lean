-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MaxwellResidualMoments

@[expose] public section
noncomputable section
namespace ExactFluid.MaxwellResidual
open MeasureTheory Set Filter Topology MatchedMaxwell
open scoped RealInnerProductSpace ENNReal NNReal

variable {q : ℝ} {m : Maxwell} {M : Gas}

/-! The polynomial tangent space and a uniform Taylor estimate for
the exponential family in the weighted essential supremum norm. -/

def weighted (q : ℝ) (m : Maxwell) (x : Params) (z : Phase) :=
  m.value z.2 * evaluate m x z.2 * bracket z.2 ^ q

theorem weighted_mem (hq : 6 < q) (m : Maxwell) (x : Params) :
    MemLp (weighted q m x) ∞ volume := by
  obtain ⟨B,hB,htail⟩ := Thermal.tail m (q := q) (by linarith)
  have ha := Thermal.amplitude_pos m
  have ht := m.temp_pos
  apply memLp_top_of_bound (by
    apply Measurable.aestronglyMeasurable
    unfold weighted Maxwell.value evaluate bracket
    fun_prop) (Thermal.amplitude m * (2 * ‖x‖) * B)
  filter_upwards with z
  have hw := Real.rpow_pos_of_pos (bracket_pos z.2) q
  rw [weighted, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (m.value_pos _), abs_of_pos hw]
  let r := ‖z.2 - m.mean‖
  have hexp : Real.exp (-r^2 / (2*m.temperature)) ≤ Real.exp (-r^2 / (4*m.temperature)) := by
    rw [Real.exp_le_exp]
    field_simp
    nlinarith [sq_nonneg r]
  have hev : |evaluate m x z.2| ≤ 2 * ‖x‖ * (1+r^2)^2 :=
    (eval_bound m x z.2).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by simp) (by norm_num)) (by positivity))
  have hv : m.value z.2 ≤ Thermal.amplitude m * Real.exp (-r^2 / (4*m.temperature)) :=
    mul_le_mul_of_nonneg_left hexp ha.le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hv hev (abs_nonneg _) (by positivity))
    hw.le).trans ?_
  have H := mul_le_mul_of_nonneg_left (htail z.2)
    (show 0 ≤ Thermal.amplitude m * (2 * ‖x‖) by positivity)
  unfold r
  linarith only [H]

/-- The tangent sends (a,b,d) to M times a + b·(v-u) + d|v-u|². -/
def tangent (hq : 6 < q) (m : Maxwell) : Params →L[ℝ] Gas :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (weighted_mem hq m x).toLp _
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [(weighted_mem hq m (x+y)).coeFn_toLp,
        Lp.coeFn_add ((weighted_mem hq m x).toLp _) ((weighted_mem hq m y).toLp _),
        (weighted_mem hq m x).coeFn_toLp, (weighted_mem hq m y).coeFn_toLp] with z h h₁ h₂ h₃
      simp only [h,h₁,Pi.add_apply,h₂,h₃,weighted,evaluate,Prod.fst_add,Prod.snd_add,
        inner_add_left]
      ring
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [(weighted_mem hq m (c • x)).coeFn_toLp,
        Lp.coeFn_smul c ((weighted_mem hq m x).toLp _),
        (weighted_mem hq m x).coeFn_toLp] with z h h₁ h₂
      simp only [RingHom.id_apply,h,h₁,Pi.smul_apply,h₂,weighted,evaluate,
        Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
      ring }

theorem tangent_density (hq : 6 < q) (m : Maxwell) (x : Params) :
    ∀ᵐ z : Phase, density q (tangent hq m x) z = m.value z.2 * evaluate m x z.2 := by
  filter_upwards [(weighted_mem hq m x).coeFn_toLp] with z hz
  change (weighted_mem hq m x).toLp _ z / _ = _
  rw [hz, weighted, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (bracket_pos _) _).ne']

def IsTilt (q : ℝ) (m : Maxwell) (x : Params) (U : Gas) : Prop :=
  ∀ᵐ z : Phase, density q U z = m.value z.2 * Real.exp (evaluate m x z.2)

theorem tilt_of_match {n : Maxwell} {u U : Gas} (m : Maxwell)
    (hu : PlanarData.sameMoments q u n) (hU : equilibrium q n U) :
    IsTilt q m (tilt m (totals q u)) U :=
  hU.mono fun z hz => hz.trans (value_eq m hu z.2)

theorem tilt_unique {x : Params} {U V : Gas}
    (hU : IsTilt q m x U) (hV : IsTilt q m x V) : U = V := by
  apply Lp.ext
  filter_upwards [hU,hV] with z hu hv
  rw [Thermal.gas_weight (q := q) U, Thermal.gas_weight (q := q) V, hu, hv]

/-- Two-point Taylor error. The constant depends only on m and q,
uniformly over all velocities and all choices of representatives. -/
theorem tilt_error (hq : 6 < q) (m : Maxwell) :
    ∃ B > (0:ℝ), ∀ {x y : Params} {U V : Gas},
      IsTilt q m x U → IsTilt q m y V → ‖x‖ ≤ radius m / 2 → ‖y‖ ≤ radius m / 2 →
      ‖U - V - tangent hq m (x-y)‖ ≤ B * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  obtain ⟨B,hB,htail⟩ := Thermal.tail m (q := q) (by linarith)
  have ht := m.temp_pos
  have ha := Thermal.amplitude_pos m
  refine ⟨Thermal.amplitude m * Real.exp (1/(4*m.temperature)) * 2^2 * B, by positivity, ?_⟩
  intro x y U V hu hv hx hy
  have hs : 2 * (‖x‖ + ‖y‖) ≤ 1/(4*m.temperature) := by
    unfold radius at hx hy
    linarith
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [hu,hv,tangent_density hq m (x-y),Lp.coeFn_sub U V,
    Lp.coeFn_sub (U-V) (tangent hq m (x-y))] with z hU hV hi hsub he
  rw [he,Pi.sub_apply,hsub,Pi.sub_apply,Thermal.gas_weight (q := q) U,
    Thermal.gas_weight (q := q) V,Thermal.gas_weight (q := q) (tangent hq m (x-y)),
    hU,hV,hi,eval_sub]
  let v := z.2
  have hd := eval_bound m (x-y) v
  rw [eval_sub] at hd
  have hw := Real.rpow_pos_of_pos (bracket_pos v) q
  have herr := TiltError.error (evaluate m x v) (evaluate m y v) ‖v-m.mean‖
    (Thermal.amplitude m) 2 m.temperature ‖x‖ ‖y‖ ‖x-y‖ (by norm_num) ht
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha.le
    (eval_bound m x v) (eval_bound m y v) hd hs ExpError.exp_error
  rw [← sub_mul,← sub_mul,← mul_sub,← mul_sub,Real.norm_eq_abs,abs_mul,
    abs_of_pos hw,abs_mul,abs_of_pos (m.value_pos v)]
  apply (mul_le_mul_of_nonneg_right herr hw.le).trans
  have hmain := mul_le_mul_of_nonneg_left (htail v)
    (show 0 ≤ Thermal.amplitude m * Real.exp (1/(4*m.temperature)) * 2^2 *
      (‖x‖+‖y‖) * ‖x-y‖ by positivity)
  linarith only [hmain]

end ExactFluid.MaxwellResidual
end
