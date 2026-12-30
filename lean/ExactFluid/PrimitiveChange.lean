-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PrimitiveChange
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev R5 := Fin 5 → ℝ

def prim (x : R5) : R5 := ![x 0, x 1 / x 0, x 2 / x 0, x 3 / x 0,
  (x 4 / x 0 - ((x 1/x 0)^2 + (x 2/x 0)^2 + (x 3/x 0)^2))/3]

def cons (y : R5) : R5 := ![y 0, y 0*y 1, y 0*y 2, y 0*y 3,
  y 0*(3*y 4 + y 1^2 + y 2^2 + y 3^2)]

private theorem cons_prim (x : R5) (hx : x 0 ≠ 0) : cons (prim x) = x := by
  funext i
  fin_cases i
  · rfl
  · change x 0 * (x 1 / x 0) = x 1
    field_simp
  · change x 0 * (x 2 / x 0) = x 2
    field_simp
  · change x 0 * (x 3 / x 0) = x 3
    field_simp
  · change x 0 * (3 * ((x 4 / x 0 -
      ((x 1 / x 0)^2 + (x 2 / x 0)^2 + (x 3 / x 0)^2)) / 3) +
      (x 1 / x 0)^2 + (x 2 / x 0)^2 + (x 3 / x 0)^2) = x 4
    field_simp; ring

theorem prim_contDiffAt (a : R5) (ha : 0 < a 0) :
    ContDiffAt ℝ 1 prim a := by
  have ha0 : a 0 ≠ 0 := ne_of_gt ha
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun x : R5 => x 0) a
    fun_prop
  · change ContDiffAt ℝ 1 (fun x : R5 => x 1 / x 0) a
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ 1 (fun x : R5 => x 2 / x 0) a
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ 1 (fun x : R5 => x 3 / x 0) a
    fun_prop (disch := assumption)
  · change ContDiffAt ℝ 1 (fun x : R5 =>
      (x 4 / x 0 - ((x 1 / x 0)^2 + (x 2 / x 0)^2 + (x 3 / x 0)^2)) / 3) a
    fun_prop (disch := first | assumption | norm_num)

private theorem cons_contDiffAt (b : R5) : ContDiffAt ℝ 1 cons b := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun y : R5 => y 0) b
    fun_prop
  · change ContDiffAt ℝ 1 (fun y : R5 => y 0 * y 1) b
    fun_prop
  · change ContDiffAt ℝ 1 (fun y : R5 => y 0 * y 2) b
    fun_prop
  · change ContDiffAt ℝ 1 (fun y : R5 => y 0 * y 3) b
    fun_prop
  · change ContDiffAt ℝ 1 (fun y : R5 =>
      y 0 * (3 * y 4 + y 1^2 + y 2^2 + y 3^2)) b
    fun_prop

theorem inverse_derivative (a : R5) (ha : 0 < a 0) :
    ∃ L : R5 →L[ℝ] R5, HasStrictFDerivAt (fun x => L (prim x)) (ContinuousLinearMap.id ℝ R5) a := by
  have hpa := prim_contDiffAt a ha
  have hpd : HasFDerivAt prim (fderiv ℝ prim a) a :=
    (hpa.differentiableAt (by simp)).hasFDerivAt
  have hp : HasStrictFDerivAt prim (fderiv ℝ prim a) a :=
    hpa.hasStrictFDerivAt hpd (by simp)
  have hc : HasFDerivAt cons (fderiv ℝ cons (prim a)) (prim a) :=
    ((cons_contDiffAt (prim a)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hc.comp a hp.hasFDerivAt
  have hzero : Continuous (fun x : R5 => x 0) := continuous_apply 0
  have hopen : IsOpen {x : R5 | 0 < x 0} := isOpen_lt continuous_const hzero
  have heq : cons ∘ prim =ᶠ[𝓝 a] (ContinuousLinearMap.id ℝ R5) := by
    filter_upwards [hopen.mem_nhds (show a ∈ {x : R5 | 0 < x 0} from ha)] with x hx
    exact cons_prim x (ne_of_gt hx)
  have hid : HasFDerivAt (cons ∘ prim) (ContinuousLinearMap.id ℝ R5) a :=
    (ContinuousLinearMap.id ℝ R5).hasFDerivAt.congr_of_eventuallyEq heq
  have hder := hcomp.unique hid
  refine ⟨fderiv ℝ cons (prim a), ?_⟩
  rw [← hder]
  exact (fderiv ℝ cons (prim a)).hasStrictFDerivAt.comp a hp

end ExactFluid.PrimitiveChange
end
