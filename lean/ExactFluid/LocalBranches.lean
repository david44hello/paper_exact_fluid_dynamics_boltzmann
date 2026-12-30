-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.RawMode
public import ExactFluid.TaylorBranch

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Branches
open SlowGas.Modes ModeEnergy

/-- The five-branch input around an isolated eigenvalue, without any
positivity, ordering or Taylor remainder hypothesis. -/
structure AnalyticFamily (m : Maxwell) where
  δ : ℝ
  pos : 0 < δ
  branch : Fin 5 → ℝ → ℂ
  zero : ∀ j, branch j 0 = 0
  analytic : ∀ j, AnalyticAt ℝ (fun r => -(branch j r).re) 0
  realized : ∀ j r, |r| ≤ δ → HasMode (centered m) (axis r) (branch j r)
  isolate : ∀ r : ℝ, 0 ≤ r → ∀ c, HasMode (centered m) (axis r) c → ‖c‖ + r ≤ δ →
    (r = 0 ∧ c = 0) ∨ (0 < r ∧ ∃ j, c = branch j r)

theorem nonneg {m : Maxwell} (hm : m.mean = 0) {c : ℝ} (hc : 0 < c)
    (gap : Grad m c) {k : Velocity} {z : ℂ} (hz : HasMode m k z) : 0 ≤ -z.re := by
  obtain ⟨u,y,T,hne,hL,ht,he⟩ := from_profile hm k z hz
  have hd := gap.dissipation hc.le (le_refl _) u y hL
  have hp : 0 ≤ c * minRate m * ‖u-project m u‖^2 :=
    mul_nonneg (mul_pos hc (minRate_pos m)).le (sq_nonneg _)
  have hi : inner ℝ u y = z.re * ‖u‖ ^ 2 := by
    have h : inner ℝ u y = inner ℝ u (z • u) := by
      rw [← he,inner_sub_right,ht.self,sub_zero]
    rw [h,real_pairing,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hh := hp.trans hd
  rw [hi,← neg_mul] at hh
  exact nonneg_of_mul_nonneg_left hh (pow_pos (norm_pos_iff.mpr hne) 2)

theorem slope {m : Maxwell} (H : AnalyticFamily m) {c : ℝ}
    (hc : 0 < c) (gap : Grad (centered m) c) (j : Fin 5) :
    HasDerivAt (fun r => -(H.branch j r).re) 0 0 := by
  have hmin : IsLocalMin (fun r => -(H.branch j r).re) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) H.pos] with r hr
    have hr' : |r| < H.δ := by simpa [Metric.mem_ball,Real.dist_eq] using hr
    simpa [H.zero] using nonneg (m:=centered m) rfl hc gap (H.realized j r hr'.le)
  have hd := (H.analytic j).differentiableAt.hasDerivAt
  rwa [hmin.deriv_eq_zero] at hd

theorem local_spectrum {m : Maxwell} (H : AnalyticFamily m) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hG : Physical.GradFormula (centered m) A B)
    (hc : 0 < c) (gap : Grad (centered m) c) : Nonempty (LocalSpectrum m) := by
  obtain ⟨C,d,hC,hd,hl⟩ := coercive_profile rfl hA hB hG hc gap
  choose a ha using (fun j => TaylorBranch.quadratic _ (H.analytic j)
    (by simp [H.zero]) (slope H hc gap j))
  exact ⟨{C := C, d := d, δ := H.δ, Cpos := hC, dpos := hd, δpos := H.pos,
          lower := hl, branch := H.branch, coeff := a, expansion := ha,
          realize := fun j r hr hu => H.realized j r (by rwa [abs_of_pos hr]),
          isolate := H.isolate}⟩

end Branches

end ExactFluid
end
