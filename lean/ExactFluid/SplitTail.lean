-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitAssembly

@[expose] public section
noncomputable section
namespace ExactFluid.SplitBridge
open MeasureTheory Set Filter Topology MemoryPDE SplitProjection
open scoped ENNReal RealInnerProductSpace
open Real (exp)

variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E}
open SpectralSplit
open Spectrum (Space)
variable {P : Evolution Space} {γ a b V η T t C : ℝ} {Q : Splitting P.S γ}
  {θ : ℝ → ℝ}


/-! ## A small bounded perturbation of free transport in real Y

On the space of continuous paths weighted by exp(β t), one iteration
has norm at most one half when the tail norm is at most (ν - β)/2.
Time is clamped at zero for extensions of the constructed paths. -/

open scoped BoundedContinuousFunction

abbrev Family := ℝ → Y →L[ℝ] Y
abbrev Path := BoundedContinuousFunction ℝ ↥Y

def Strong (R : Family) := Continuous (fun u : ℝ × Y => R u.1 u.2)

def conv (R : Family) (v : ℝ → Y) (t : ℝ) := ∫ s in (0:ℝ)..t, R (t-s) (v s)

namespace Strong
variable {R : Family} (h : Strong R)
include h

theorem apply {X : Type*} [TopologicalSpace X] {u : X → ℝ} {v : X → Y}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun s => R (u s) (v s)) :=
  Continuous.comp h (hu.prodMk hv)

theorem interval {v : ℝ → Y} (hv : Continuous v) (t a b : ℝ) :
    IntervalIntegrable (fun s => R (t-s) (v s)) volume a b :=
  (h.apply (continuous_const.sub continuous_id') hv).intervalIntegrable _ _

theorem conv_cont {v : ℝ → Y} (hv : Continuous v) : Continuous (conv R v) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s => R (t-s) (v s))
    (h.apply (continuous_fst.sub continuous_snd) (hv.comp continuous_snd)) continuous_id'
end Strong

structure TailProblem where
  R : Family
  B : Y →L[ℝ] Y
  β : ℝ
  ν : ℝ
  gap : β < ν
  cont : Strong R
  rate : ∀ t ≥ 0, ∀ x, ‖R t x‖ ≤ exp (-ν*t)*‖x‖
  small : ‖B‖ ≤ (ν-β)/2

namespace TailProblem
variable (A : TailProblem)
def W (t : ℝ) : Y →L[ℝ] Y := exp (A.β*t) • A.R t
theorem strong_W : Strong A.W :=
  ((continuous_const.mul continuous_fst).rexp).smul A.cont

theorem rate_W (ht : 0 ≤ t) (x : Y) :
    ‖A.W t x‖ ≤ exp (-(A.ν-A.β)*t)*‖x‖ := by
  change ‖exp (A.β*t) • A.R t x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (A.rate t ht x) (Real.exp_pos _).le).trans_eq (by
    rw [← mul_assoc,← Real.exp_add,show A.β*t + -A.ν*t = -(A.ν-A.β)*t by ring])

def start (x : Y) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => A.W (max t 0) x)
    (A.strong_W.apply (continuous_id'.max continuous_const) continuous_const) ‖x‖
    (fun t => (A.rate_W (le_max_right t 0) _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr A.gap.le)) (le_max_right _ _)))))

theorem start_le (x : Y) : ‖A.start x‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro t
  exact (A.rate_W (le_max_right t 0) _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr A.gap.le)) (le_max_right _ _))))

def initial : Y →L[ℝ] Path :=
  LinearMap.mkContinuous
    { toFun := A.start
      map_add' := fun x y => BoundedContinuousFunction.ext fun t => map_add (A.W (max t 0)) x y
      map_smul' := fun c x => BoundedContinuousFunction.ext fun t => map_smul (A.W (max t 0)) c x }
    1 fun x => (A.start_le x).trans_eq (one_mul _).symm

theorem half (f : Path) (ht : 0 ≤ t) :
    ‖conv A.W (fun s => A.B (f s)) t‖ ≤ (1/2:ℝ)*‖f‖ := by
  let k := A.ν-A.β
  have hk : 0 < k := sub_pos.mpr A.gap
  have hc : Continuous (fun s => exp (-k*(t-s))) := by fun_prop
  have hi : (∫ s in (0:ℝ)..t, exp (-k*(t-s))) ≤ k⁻¹ := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun s => exp (-k*s)),sub_self,sub_zero,
      intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hk.ne'),smul_eq_mul,
      integral_exp,mul_zero,Real.exp_zero,inv_neg,neg_mul,← mul_neg,neg_sub]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)
  calc
    _ ≤ ∫ s in (0:ℝ)..t, exp (-k*(t-s)) * (k/2 * ‖f‖) := by
      unfold conv
      rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
      apply norm_integral_le_of_norm_le ((hc.mul continuous_const).intervalIntegrable 0 t).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (A.rate_W (sub_nonneg.mpr hs.2) _).trans
        (mul_le_mul_of_nonneg_left ((A.B.le_opNorm _).trans
          (mul_le_mul A.small (f.norm_coe_le_norm s) (norm_nonneg _) (by positivity)))
          (Real.exp_pos _).le)
    _ ≤ k⁻¹ * (k/2 * ‖f‖) := by
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by field_simp

def step (f : Path) : Path :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => conv A.W (fun s => A.B (f s)) (max t 0))
    ((A.strong_W.conv_cont (A.B.continuous.comp f.continuous)).comp
      (continuous_id'.max continuous_const)) ((1/2:ℝ)*‖f‖)
    (fun t => A.half f (le_max_right t 0))

def stepL : Path →L[ℝ] Path :=
  LinearMap.mkContinuous
    { toFun := A.step
      map_add' := by
        intro f g
        apply BoundedContinuousFunction.ext
        intro t
        change conv A.W (fun s => A.B (f s + g s)) (max t 0) =
          conv A.W (fun s => A.B (f s)) (max t 0) + conv A.W (fun s => A.B (g s)) (max t 0)
        simp only [conv,map_add]
        exact intervalIntegral.integral_add
          (A.strong_W.interval (A.B.continuous.comp f.continuous) _ _ _)
          (A.strong_W.interval (A.B.continuous.comp g.continuous) _ _ _)
      map_smul' := by
        intro c f
        apply BoundedContinuousFunction.ext
        intro t
        change conv A.W (fun s => A.B (c • f s)) (max t 0) =
          c • conv A.W (fun s => A.B (f s)) (max t 0)
        simp only [conv,map_smul,intervalIntegral.integral_smul] }
    (1/2) fun f => (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t =>
      A.half f (le_max_right t 0)

theorem step_le : ‖A.stepL‖ ≤ 1/2 :=
  A.stepL.opNorm_le_bound (by norm_num) fun f =>
    (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => A.half f (le_max_right t 0)

def unit : (Path →L[ℝ] Path)ˣ :=
  Units.oneSub A.stepL (A.step_le.trans_lt (by norm_num))

def orbit : Y →L[ℝ] Path := ((A.unit⁻¹).val).comp A.initial

theorem orbit_eq (x : Y) : A.orbit x = A.start x + A.step (A.orbit x) := by
  have he : (1 - A.stepL : Path →L[ℝ] Path) * (A.unit⁻¹).val = 1 := A.unit.val_inv
  have h := DFunLike.congr_fun he (A.initial x)
  change A.orbit x - A.step (A.orbit x) = A.start x at h
  exact sub_eq_iff_eq_add.mp h

theorem orbit_le (x : Y) : ‖A.orbit x‖ ≤ 2 * ‖x‖ := by
  have hs : ‖A.step (A.orbit x)‖ ≤ 1/2 * ‖A.orbit x‖ :=
    (A.stepL.le_opNorm _).trans (mul_le_mul_of_nonneg_right A.step_le (norm_nonneg _))
  have h := norm_add_le (A.start x) (A.step (A.orbit x))
  rw [← A.orbit_eq x] at h
  linarith [A.start_le x]

def U (t : ℝ) : Y →L[ℝ] Y :=
  exp (-A.β*t) • ((BoundedContinuousFunction.evalCLM ℝ t).comp A.orbit)

theorem cont_U (x : Y) : Continuous (fun t => A.U t x) :=
  (continuous_const.mul continuous_id').rexp.smul (A.orbit x).continuous

theorem decay (t : ℝ) (x : Y) : ‖A.U t x‖ ≤ 2 * exp (-A.β*t) * ‖x‖ := by
  change ‖exp (-A.β*t) • A.orbit x t‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (((A.orbit x).norm_coe_le_norm t).trans (A.orbit_le x)) (Real.exp_pos _).le

theorem variation (ht : 0 ≤ t) (x : Y) :
    A.U t x = A.R t x + conv A.R (fun s => A.B (A.U s x)) t := by
  have h := DFunLike.congr_fun (A.orbit_eq x) t
  change A.orbit x t = A.W (max t 0) x + conv A.W (fun s => A.B (A.orbit x s)) (max t 0) at h
  rw [max_eq_left ht] at h
  change exp (-A.β*t) • A.orbit x t = _
  rw [h,smul_add]
  change exp (-A.β*t) • (exp (A.β*t) • A.R t x) + _ = _
  rw [smul_smul,← Real.exp_add,show -A.β*t + A.β*t = 0 by ring,Real.exp_zero,one_smul]
  congr 1
  unfold conv
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  change exp (-A.β*t) • (exp (A.β*(t-s)) • A.R (t-s) (A.B (A.orbit x s))) =
    A.R (t-s) (A.B (exp (-A.β*s) • A.orbit x s))
  rw [map_smul,map_smul,smul_smul,← Real.exp_add,
    show -A.β*t + A.β*(t-s) = -A.β*s by ring]
end TailProblem

end ExactFluid.SplitBridge
end
