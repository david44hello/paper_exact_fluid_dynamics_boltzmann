-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ModeLimit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev X := Fin 3 → AddCircle (1:ℝ)
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Y := Lp ℂ 2 (volume : Measure (X × V))

private lemma mode_hasDerivAt (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (↑r * a) * b)
      (Complex.exp (↑t * a) * (a * b)) t := by
  have h : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t := by
    change HasDerivAt Complex.ofRealCLM (Complex.ofRealCLM 1) t
    apply ContinuousLinearMap.hasDerivAt
  simpa only [smul_eq_mul, one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm]
    using ((h.mul_const a).cexp.mul_const b)

private lemma mode_quotient_bound (a b : ℂ) (ha : a.re ≤ 0)
    (t : ℝ) (ht : 0 < t) :
    ‖t⁻¹ • (Complex.exp (↑t * a) * b - b)‖ ≤ ‖a * b‖ := by
  have hb : ∀ r ∈ Icc (0 : ℝ) t,
      ‖Complex.exp (↑r * a) * (a * b)‖ ≤ ‖a * b‖ := by
    intro r hr
    rw [norm_mul, Complex.norm_exp]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply Real.exp_le_one_iff.mpr
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos hr.1 ha
  have hm := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (mode_hasDerivAt a b r).hasDerivWithinAt) hb
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  have hm' : ‖Complex.exp (↑t * a) * b - b‖ ≤ ‖a * b‖ * t := by
    simpa [Real.norm_eq_abs, abs_of_pos ht, norm_sub_rev] using hm
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht]
  exact (inv_mul_le_iff₀ ht).mpr (hm'.trans_eq (mul_comm _ _))

private lemma mode_quotient_tendsto (a b : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp (↑t * a) * b - b))
      (𝓝[>] 0) (𝓝 (a * b)) := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)
  simpa using
    (hasDerivAt_iff_tendsto_slope_zero.mp (mode_hasDerivAt a b 0)).mono_left hsub

private lemma integrable_sq_norm (w : Y) :
    Integrable (fun z : X × V => ‖w z‖ ^ 2) := by
  exact (memLp_two_iff_integrable_sq_norm
    (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)

private lemma integral_sq_norm (w : Y) :
    (∫ z : X × V, ‖w z‖ ^ 2) = ‖w‖ ^ 2 := by
  symm
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma tendsto_L2_sequence (q : ℕ → Y) (g : Y)
    (hbound : ∀ n, ∀ᵐ z : X × V, ‖q n z‖ ≤ ‖g z‖)
    (hlim : ∀ᵐ z : X × V,
      Tendsto (fun n => q n z) atTop (𝓝 (g z))) :
    Tendsto q atTop (𝓝 g) := by
  have hsub : ∀ᵐ z : X × V, ∀ n, (q n - g) z = q n z - g z := by
    exact ae_all_iff.mpr fun n => Lp.coeFn_sub (q n) g
  have hi : Tendsto (fun n => ∫ z : X × V, ‖(q n - g) z‖ ^ 2)
      atTop (𝓝 (∫ _z : X × V, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => 4 * ‖g z‖ ^ 2)
      (fun n => (integrable_sq_norm (q n - g)).aestronglyMeasurable)
      ((integrable_sq_norm g).const_mul 4) ?_ ?_
    · intro n
      filter_upwards [hbound n, hsub] with z hz he
      rw [he n, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : ‖q n z - g z‖ ≤ ‖g z‖ + ‖g z‖ :=
        (norm_sub_le _ _).trans (add_le_add hz le_rfl)
      calc
        ‖q n z - g z‖ ^ 2 ≤ (‖g z‖ + ‖g z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 4 * ‖g z‖ ^ 2 := by ring
    · filter_upwards [hlim, hsub] with z hz he
      simp only [he]
      have hc : Tendsto (fun _ : ℕ => g z) atTop (𝓝 (g z)) :=
        tendsto_const_nhds
      simpa using (hz.sub hc).norm.pow 2
  have hs : Tendsto (fun n => ‖q n - g‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_sq_norm, integral_zero] using hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs

theorem derivative (p : V → ℂ) (hn : ∀ v, (p v).re ≤ 0) (f g : Y)
    (h : ∀ᵐ z : X × V, g z = p z.2 * f z) (u : ℝ → Y)
    (hu : ∀ t > (0:ℝ), ∀ᵐ z : X × V, u t z = Complex.exp (↑t * p z.2) * f z) :
    Tendsto (fun t : ℝ => t⁻¹ • (u t - f)) (𝓝[>] 0) (𝓝 g) := by
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro s hs
  let t : ℕ → ℝ := fun n => if 0 < s n then s n else 1
  have ht (n : ℕ) : 0 < t n := by
    dsimp only [t]
    split
    · assumption
    · exact zero_lt_one
  have hst : s =ᶠ[atTop] t := by
    filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
    exact (show t n = s n from ite_eq_left (show 0 < s n from hn)).symm
  have htn : Tendsto t atTop (𝓝[>] 0) := hs.congr' hst
  let q : ℕ → Y := fun n => (t n)⁻¹ • (u (t n) - f)
  have hrep (n : ℕ) : ∀ᵐ z : X × V,
      q n z = (t n)⁻¹ • (Complex.exp (↑(t n) * p z.2) * f z - f z) := by
    filter_upwards [Lp.coeFn_smul (t n)⁻¹ (u (t n) - f),
      Lp.coeFn_sub (u (t n)) f, hu (t n) (ht n)] with z hm hd he
    change q n z = (t n)⁻¹ • ((u (t n) - f) z) at hm
    change (u (t n) - f) z = u (t n) z - f z at hd
    rw [hm, hd, he]
  have hq : Tendsto q atTop (𝓝 g) := by
    apply tendsto_L2_sequence
    · intro n
      filter_upwards [hrep n, h] with z hz hg
      rw [hz, hg]
      exact mode_quotient_bound (p z.2) (f z) (hn z.2) (t n) (ht n)
    · filter_upwards [ae_all_iff.mpr hrep, h] with z hz hg
      rw [hg]
      simp only [hz]
      exact (mode_quotient_tendsto (p z.2) (f z)).comp htn
  refine hq.congr' ?_
  filter_upwards [hst] with n hn
  simp only [Function.comp_apply, q, hn]

end ExactFluid.ModeLimit
end
