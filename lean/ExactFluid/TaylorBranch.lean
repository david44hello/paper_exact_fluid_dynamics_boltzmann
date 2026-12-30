-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.TaylorBranch
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

open Asymptotics
theorem quadratic (f : ℝ → ℝ) (ha : AnalyticAt ℝ f 0) (hzero : f 0 = 0)
    (hd : HasDerivAt f 0 0) :
    ∃ a : ℝ, (fun r : ℝ => f r - a*r^2) =O[𝓝[>] 0] (fun r => r^3) := by
  obtain ⟨p, hp⟩ := ha
  have h₁ : p 1 (fun _ => (1 : ℝ)) = 0 := by
    exact hp.hasFDerivAt.hasDerivAt.unique hd
  have hcoeff : p.coeff 1 = 0 := by
    simpa using h₁
  have hpoly (r : ℝ) :
      p.partialSum 3 r =
        p 0 (fun _ => (1 : ℝ)) + p 2 (fun _ => (1 : ℝ)) * r ^ 2 := by
    have hpow (n : ℕ) :
        p n (fun _ => r) = r ^ n * p n (fun _ => (1 : ℝ)) := by
      simp [smul_eq_mul, Finset.prod_const]
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hpow,
      hcoeff]; ring
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hp.isBigO_sub_partialSum_pow 3)
  have h₀ : p 0 (fun _ => (1 : ℝ)) = 0 := by
    simpa [hpoly, hzero] using hC.self_of_nhds
  refine ⟨p 2 (fun _ => (1 : ℝ)), ?_⟩
  refine isBigO_iff.mpr ⟨C, ?_⟩
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  simpa only [zero_add, sub_zero, hpoly, h₀, norm_pow, norm_norm] using hC

end ExactFluid.TaylorBranch
end
