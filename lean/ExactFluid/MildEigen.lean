-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.MildEigen
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

theorem eigen (β z u v : ℂ)
    (he : ∀ t ≥ (0:ℝ), Complex.exp (z*t)*u =
      Complex.exp (-β*t)*u +
      ∫ s in (0:ℝ)..t, Complex.exp (-β*(t-s)) * (Complex.exp (z*s)*v)) :
    (z+β)*u = v := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      Complex.exp ((z + β) * t) * u =
        u + ∫ s in (0:ℝ)..t, Complex.exp ((z + β) * s) * v := by
    calc
      _ = Complex.exp (β * t) * (Complex.exp (z * t) * u) := by
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; ring
      _ = _ := by
        rw [he t ht, mul_add, ← mul_assoc, ← Complex.exp_add,
          show β * (t : ℂ) + -β * t = 0 by ring,
          Complex.exp_zero, one_mul, ← intervalIntegral.integral_const_mul]
        apply congrArg (fun w : ℂ => u + w)
        apply intervalIntegral.integral_congr
        intro s _
        simp only [← mul_assoc, ← Complex.exp_add]
        congr 2; ring
  have hc : Continuous (fun s : ℝ => Complex.exp ((z + β) * s) * v) := by
    fun_prop
  have hL : HasDerivAt (fun t : ℝ => Complex.exp ((z + β) * t) * u)
      ((z + β) * u) 0 := by
    have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1 : ℝ) : ℂ) (0 : ℝ) :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using ((hcast.const_mul (z + β)).cexp.mul_const u)
  have hI := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0 : ℝ) 0)
    (by
      apply Continuous.stronglyMeasurableAtFilter
      exact hc)
    hc.continuousAt
  have hR : HasDerivAt
      (fun t : ℝ => u + ∫ s in (0:ℝ)..t, Complex.exp ((z + β) * s) * v)
      v 0 := by
    simpa using hI.const_add u
  have hW : HasDerivWithinAt
      (fun t : ℝ => Complex.exp ((z + β) * t) * u) v (Ici 0) 0 := by
    apply hR.hasDerivWithinAt.congr
    · intro t ht
      exact h t ht
    · exact h 0 le_rfl
  exact (hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (hW.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))

end ExactFluid.MildEigen
end
