-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LocalBranches
public import ExactFluid.VelocityGraph

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Branches
open SlowGas.Modes ModeEnergy

variable {m : Maxwell} {x : H} {A B : ℝ} {ℓ : Velocity} {z : ℂ}

def profile (m : Maxwell) (x : H) (v : Velocity) : ℂ :=
  ↑(Real.sqrt (m.value v)) * x v

theorem domain_profile (hx : Physical.domain m x) :
    Domain m (profile m x) := by
  have hp : Measurable (profile m x) := by unfold profile Maxwell.value; fun_prop
  refine ⟨hp,?_⟩
  let F := MemoryPDE.frequency m
  have hi : Integrable (fun v => ‖(collisionRate m.value v : ℂ) * x v‖^2) :=
    (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  let C := 2 + 2 * ‖m.mean‖^2
  have hC : 0 < C := by unfold C; positivity
  apply (hi.const_mul (C/(F.c^2))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold energy Maxwell.value
    fun_prop
  filter_upwards with v
  have he : energy m (profile m x) v = (1 + ‖v - m.mean‖^2) * ‖x v‖^2 := by
    unfold energy profile
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt (m.value_pos _).le]
    have := (m.value_pos v).ne'
    field_simp
  rw [he, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
    mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hb : 1 + ‖v - m.mean‖^2 ≤ C * bracket v ^ 2 := by
    unfold C bracket
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v m.mean) 2,
      sq_nonneg (‖v‖ - ‖m.mean‖), mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖m.mean‖)]
  apply hb.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos F.pos 2),mul_assoc,mul_comm (bracket v ^ 2),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg F.pos.le (bracket_pos v).le)
    ((F.lower v).trans (le_abs_self _)) 2) hC.le

theorem profile_linear (m : Maxwell) (x : H) (v : Velocity) :
    linear m (profile m x) v =
      ↑(Real.sqrt (m.value v)) * Physical.complexify (Physical.linearized m) x v := by
  have hr : (fun w => (profile m x w).re) = Physical.unweight m (fun w => (x w).re) := by
    funext w
    simp [profile,Physical.unweight]
  have hi : (fun w => (profile m x w).im) = Physical.unweight m (fun w => (x w).im) := by
    funext w
    simp [profile,Physical.unweight]
  rw [linear,hr,hi]
  unfold Physical.complexify Physical.linearized
  push_cast
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne'
  field_simp

theorem to_profile (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B)
    (hx : x ≠ 0) (he : Physical.graph m ℓ A B x (z • x)) :
    HasMode m ℓ z := by
  rw [← Physical.boltzmannGraph_eq m hA hB hg] at he
  refine ⟨profile m x,domain_profile he.1,?_,?_⟩
  · intro hz
    apply hx
    apply Lp.ext
    filter_upwards [hz,Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv hv'
    exact ((mul_eq_zero.mp hv).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne')).trans hv'.symm
  · filter_upwards [he.2,Lp.coeFn_smul z x] with v hv hz
    rw [hz,Pi.smul_apply,smul_eq_mul] at hv
    rw [SlowGas.Modes.generator,profile_linear,profile]
    linear_combination -↑(Real.sqrt (m.value v)) * hv

end Branches

end ExactFluid
end
