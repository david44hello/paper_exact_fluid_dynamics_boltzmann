-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.JordanBound
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private theorem polynomial_growth (B : Module.End ℂ V) (F : ℝ → V → V)
    (hF : ∀ v : V, ∀ t : ℝ, HasDerivAt (fun s => F s v) (F t (B v)) t)
    (h0 : ∀ v, F 0 v = v) (hzero : ∀ t, F t 0 = 0) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ v : V, (B ^ n) v = 0 →
      ∀ t : ℝ, ‖F t v‖ ≤ C * (1 + |t|)^n * ‖v‖ := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro v hv t
    rw [pow_zero] at hv
    change v = 0 at hv
    simp [hv, hzero]
  | succ n ih =>
    obtain ⟨C, hC, hbound⟩ := ih
    let L : V →L[ℂ] V := LinearMap.toContinuousLinearMap B
    refine ⟨1 + C * ‖L‖, by positivity, ?_⟩
    intro v hv t
    have hB : (B ^ n) (B v) = 0 := by
      rw [pow_succ] at hv
      exact hv
    have hBv : ‖B v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    let K : ℝ := C * (1 + |t|)^n * (‖L‖ * ‖v‖)
    have hK : 0 ≤ K := by
      unfold K
      positivity
    let I : Set ℝ := Icc (-|t|) |t|
    have hI : Convex ℝ I := convex_Icc _ _
    have hI0 : (0 : ℝ) ∈ I :=
      ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
    have hIt : t ∈ I := abs_le.mp (le_refl |t|)
    have hder : ∀ s ∈ I,
        HasDerivWithinAt (fun u => F u v) (F s (B v)) I s := by
      intro s _
      exact (hF v s).hasDerivWithinAt
    have hder_bound : ∀ s ∈ I, ‖F s (B v)‖ ≤ K := by
      intro s hs
      have habs : |s| ≤ |t| := abs_le.mpr hs
      refine (hbound (B v) hB s).trans ?_
      unfold K
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) n) hC)
        hBv (norm_nonneg _) (by positivity)
    have hdiff : ‖F t v - F 0 v‖ ≤ K * ‖t - 0‖ :=
      hI.norm_image_sub_le_of_norm_hasDerivWithin_le
        hder hder_bound hI0 hIt
    rw [h0, sub_zero, Real.norm_eq_abs] at hdiff
    have hp : 1 ≤ (1 + |t|)^(n + 1) :=
      one_le_pow₀ (by linarith [abs_nonneg t])
    calc
      ‖F t v‖ = ‖(F t v - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖F t v - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ K * |t| + ‖v‖ := add_le_add hdiff le_rfl
      _ ≤ K * (1 + |t|) + (1 + |t|)^(n + 1) * ‖v‖ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) hK)
          (le_mul_of_one_le_left (norm_nonneg _) hp)
      _ = (1 + C * ‖L‖) * (1 + |t|)^(n + 1) * ‖v‖ := by
        unfold K
        rw [pow_succ]
        ring

theorem growth (A : Module.End ℂ V) (S : ℝ → V →L[ℂ] V)
    (hs : ∀ v : V, ∀ t : ℝ, HasDerivAt (fun s => S s v) (S t (A v)) t)
    (hz : ∀ v, S 0 v = v) (z : ℂ) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ v : V, ((A - z • (1 : Module.End ℂ V)) ^ n) v = 0 →
      ∀ t : ℝ, ‖S t v‖ ≤ C * (1 + |t|)^n * Real.exp (z.re*t) * ‖v‖ := by
  let B : Module.End ℂ V := A - z • (1 : Module.End ℂ V)
  let w : ℝ → ℂ := fun t => Complex.exp (t • (-z))
  let F : ℝ → V → V := fun t v => w t • S t v
  have hw : ∀ t : ℝ, HasDerivAt w (w t * (-z)) t := by
    intro t
    have h : HasDerivAt (fun s : ℝ => s • (-z)) (-z) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (-z)
    exact h.cexp
  have hF : ∀ v : V, ∀ t : ℝ,
      HasDerivAt (fun s => F s v) (F t (B v)) t := by
    intro v t
    change HasDerivAt (w • fun s => S s v) (w t • S t (A v - z • v)) t
    rw [map_sub, map_smul, smul_sub]
    simpa only [mul_smul, neg_smul, smul_neg, sub_eq_add_neg, add_comm] using
      (hw t).smul (hs v t)
  have h0 : ∀ v, F 0 v = v := by
    intro v
    simp [F, w, hz]
  have hzero : ∀ t, F t 0 = 0 := by
    intro t
    simp [F]
  obtain ⟨C, hC, hbound⟩ := polynomial_growth B F hF h0 hzero n
  refine ⟨C, hC, ?_⟩
  intro v hv t
  have ht := hbound v hv t
  have hw_norm : ‖w t‖ = Real.exp (-(z.re * t)) := by
    unfold w
    rw [Complex.norm_exp]
    simp [Complex.real_smul, Complex.mul_re, mul_comm]
  change ‖w t • S t v‖ ≤ C * (1 + |t|)^n * ‖v‖ at ht
  rw [norm_smul, hw_norm] at ht
  calc
    ‖S t v‖ =
        Real.exp (z.re * t) * (Real.exp (-(z.re * t)) * ‖S t v‖) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (z.re * t) * (C * (1 + |t|)^n * ‖v‖) :=
      mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = C * (1 + |t|)^n * Real.exp (z.re*t) * ‖v‖ := by ring

end ExactFluid.JordanBound
end
