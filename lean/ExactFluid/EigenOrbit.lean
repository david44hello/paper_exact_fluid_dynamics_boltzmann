-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.EigenOrbit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem exponential (T : ℝ → V →L[ℂ] V)
    (h0 : ∀ x, T 0 x = x)
    (hs : ∀ t ≥ (0:ℝ), ∀ s ≥ (0:ℝ), ∀ x, T (t+s) x = T t (T s x))
    (hc : ∀ x, ContinuousOn (fun t => T t x) (Ici 0))
    (x : V) (c : ℂ) (hd : HasDerivWithinAt (fun t => T t x) (c • x) (Ici 0) 0)
    (t : ℝ) (ht : 0 ≤ t) :
    T t x = Complex.exp (c * (t:ℂ)) • x := by
  have horbit (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun r => T r x) (c • T u x) (Ici u) u := by
    let g : ℝ → ℝ := fun r => r - u
    have hsub : HasDerivWithinAt g 1 (Ici u) u :=
      ((hasDerivAt_id' u).sub_const u).hasDerivWithinAt
    have hmaps : MapsTo g (Ici u) (Ici 0) := by
      intro r hr
      exact sub_nonneg.mpr hr
    have hd' : HasDerivWithinAt (fun r => T r x) (c • x) (Ici 0) (g u) := by
      simpa only [g, sub_self] using hd
    have hshift : HasDerivWithinAt (fun r : ℝ => T (r - u) x)
        (c • x) (Ici u) u := by
      have hh := hd'.scomp u hsub hmaps
      simp only [Function.comp_def, g, one_smul] at hh
      exact hh
    have hmap : HasDerivWithinAt (fun r : ℝ => T u (T (r - u) x))
        (c • T u x) (Ici u) u := by
      rw [← map_smul]
      exact ((T u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt u hshift
    refine hmap.congr ?_ ?_
    · intro r hr
      have hr' : 0 ≤ r - u := sub_nonneg.mpr hr
      change T r x = T u (T (r - u) x)
      rw [← hs u hu (r - u) hr' x, show u + (r - u) = r by ring]
    · simp [h0]
  let f : ℝ → V := fun r => Complex.exp (-c * (r : ℂ)) • T r x
  have hcont : ContinuousOn f (Icc 0 t) := by
    have he : Continuous (fun r : ℝ => Complex.exp (-c * (r : ℂ))) := by
      fun_prop
    exact he.continuousOn.smul ((hc x).mono Icc_subset_Ici_self)
  have hzero (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt f 0 (Ici u) u := by
    have hreal : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) u := by
      have hh := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_id' u)
      change HasDerivAt (fun r : ℝ => (r : ℂ)) ((1 : ℝ) : ℂ) u at hh
      rw [Complex.ofReal_one] at hh
      exact hh
    have hlin : HasDerivAt (fun r : ℝ => -c * (r : ℂ)) (-c) u := by
      simpa only [mul_one] using hreal.const_mul (-c)
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-c * (r : ℂ)))
        (Complex.exp (-c * (u : ℂ)) * (-c)) u := by
      rw [mul_comm (Complex.exp _) (-c)]
      simpa only [Function.comp_def, smul_eq_mul] using
        (Complex.hasDerivAt_exp (-c * (u : ℂ))).scomp u hlin
    have hprod := hexp.hasDerivWithinAt.smul (horbit u hu)
    simp only [smul_smul, mul_neg, neg_smul, add_neg_cancel] at hprod
    exact hprod
  have hright : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt f 0 (Ici u) u := by
    intro u hu
    exact hzero u hu.1
  have heq : f t = f 0 := by
    have hm : t ∈ Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
    apply constant_of_has_deriv_right_zero hcont hright; assumption
  have hcomp : Complex.exp (-c * (t : ℂ)) • T t x = x := by
    simpa only [f, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, h0] using heq
  calc
    T t x = Complex.exp (c * (t : ℂ)) •
        (Complex.exp (-c * (t : ℂ)) • T t x) := by
      rw [smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel,
        Complex.exp_zero, one_smul]
    _ = Complex.exp (c * (t : ℂ)) • x := by rw [hcomp]

end ExactFluid.EigenOrbit
end
