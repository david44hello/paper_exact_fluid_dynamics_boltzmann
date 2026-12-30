-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowSolverEquation

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff.SlowSolver

open ExactFluid.Graph ExactFluid.Manifold MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {r : Rates} {A : E →L[ℝ] E} {πₛ : S →L[ℝ] E} {θ : E → ℝ}
variable {x y : ℝ → Disk E r} {n m : ℝ → S} {T t : ℝ}

open Real

/-- The adapted Euclidean norm of (adapted), retaining the lower bound
needed in reverse time. -/
def Adapted (r : Rates) (A : E →L[ℝ] E) : Prop :=
  ∀ v, -r.γ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫

/-- The profile is nonnegative and nondecreasing with the radius.
Cauchy–Schwarz then gives monotonicity of the vector term. -/
theorem radial_mono (p : Profile) {κ δ : ℝ} (hk : 0 ≤ κ) (hd : 0 < δ) (v w : E) :
    0 ≤ ⟪v - w, p.scaled κ δ v • v - p.scaled κ δ w • w⟫ := by
  let d : E → ℝ := p.scaled κ δ
  have nn (z : E) : 0 ≤ d z := mul_nonneg hk (p.range _).1
  have mono (z z' : E) (h : ‖z‖ ≤ ‖z'‖) : d z * ‖z‖ ≤ d z' * ‖z'‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left (p.mono (div_le_div_of_nonneg_right h hd.le)) hk)
      h (norm_nonneg _) (nn _)
  have hmul : 0 ≤ (‖v‖ - ‖w‖) * (d v * ‖v‖ - d w * ‖w‖) := by
    rcases le_total ‖v‖ ‖w‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (mono v w h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (mono w v h))
  change 0 ≤ ⟪v - w, d v • v - d w • w⟫
  simp only [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm v w]
  linarith only [hmul, mul_le_mul_of_nonneg_left (real_inner_le_norm v w)
    (add_nonneg (nn v) (nn w))]

variable (p : Profile)

local notation "θₚ" => p.scaled (r.γ + 2) r.δ

/-- The one-sided estimate in Lemma 2.4(iii), in age coordinates and
including the difference of independently prescribed sources. -/
theorem field_comparison (ha : Adapted r A) (hk : 0 ≤ r.γ + 2)
    (πₛ : S →L[ℝ] E) (v w : E) (z z' : S) :
    ⟪v - w, field A πₛ θₚ v z - field A πₛ θₚ w z'⟫ ≤
      r.γ * ‖v - w‖ ^ 2 + ‖v - w‖ * ‖πₛ z - πₛ z'‖ := by
  have h := ha (v - w)
  rw [real_inner_comm (v - w), map_sub, inner_sub_right] at h
  have hθ := radial_mono p hk r.δpos v w
  rw [inner_sub_right] at hθ
  have hf := real_inner_le_norm (v - w) (-(πₛ z - πₛ z'))
  rw [inner_neg_right, norm_neg, inner_sub_right] at hf
  simp only [field, inner_sub_right, inner_neg_right, inner_add_right]
  linarith only [h, hθ, hf]

/-- At a zero of the difference its norm is at a minimum. Elsewhere
differentiate its square in two ways and cancel the positive norm. -/
private theorem norm_deriv_le {v : ℝ → E} {s γ b : ℝ} {w : E}
    (hv : HasDerivAt v w s) (hn : DifferentiableAt ℝ (fun u => ‖v u‖) s)
    (hb : 0 ≤ b) (h : ⟪v s, w⟫ ≤ γ * ‖v s‖ ^ 2 + ‖v s‖ * b) :
    deriv (fun u => ‖v u‖) s ≤ γ * ‖v s‖ + b := by
  by_cases hz : v s = 0
  · have hm : IsLocalMin (fun u => ‖v u‖) s :=
      Eventually.of_forall fun u => by simpa only [hz, norm_zero] using norm_nonneg (v u)
    simpa only [hm.deriv_eq_zero, hz, norm_zero, mul_zero, zero_add] using hb
  have he := (hn.hasDerivAt.fun_pow 2).unique hv.norm_sq
  norm_num at he
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [h, he]

/-- Integrating factor argument for absolutely continuous paths. The
majorant may be any integrable scalar function. -/
private theorem integrate_comparison {v : ℝ → E} {b : ℝ → ℝ} {γ : ℝ}
    (ht : 0 ≤ t) (hv : AbsolutelyContinuousOnInterval v 0 t)
    (hb : IntervalIntegrable b volume 0 t)
    (h : ∀ᵐ s : ℝ, s ∈ Icc 0 t → ∃ w, HasDerivAt v w s ∧
      ⟪v s, w⟫ ≤ γ * ‖v s‖ ^ 2 + ‖v s‖ * b s ∧ 0 ≤ b s) :
    ‖v t‖ ≤ exp (γ * t) * ‖v 0‖ + ∫ s in (0:ℝ)..t, exp (γ * (t - s)) * b s := by
  let k := fun s => exp (γ * (t - s))
  have hk : ContDiff ℝ 1 k := by unfold k; fun_prop
  have dk (s : ℝ) : HasDerivAt k (k s * (γ * (0 - 1))) s :=
    (((hasDerivAt_const s t).sub (hasDerivAt_id' s)).const_mul γ).exp
  have hac : AbsolutelyContinuousOnInterval (fun u => ‖v u‖) 0 t :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hv
  have ac := (hk.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := t)).mul hac
  have hd := hac.ae_differentiableAt
  rw [uIcc_of_le ht] at hd
  have hle : deriv (k * (fun u => ‖v u‖)) ≤ᵐ[volume.restrict (Icc 0 t)]
      (fun u => k u * b u) := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_of_ae hd,
      ae_restrict_mem measurableSet_Icc] with s hs hd' hmem
    obtain ⟨w, hw, hinner, hn⟩ := hs hmem
    have hnorm := norm_deriv_le hw (hd' hmem) hn hinner
    rw [((dk s).mul (hd' hmem).hasDerivAt).deriv]
    linarith only [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ k s from (exp_pos _).le)]
  have hint := intervalIntegral.integral_mono_ae_restrict ht ac.intervalIntegrable_deriv
    (hb.continuousOn_mul hk.continuous.continuousOn) hle
  rw [ac.integral_deriv_eq_sub, Pi.mul_apply, Pi.mul_apply] at hint
  simp only [k, sub_self, mul_zero, exp_zero, one_mul, sub_zero] at hint
  exact sub_le_iff_le_add'.mp hint

variable {p} [CompleteSpace E]

/-- Integral Gronwall comparison with a scalar bound on the projected
source difference. No measurability of the norm on the full source space
is required to use a continuous majorant. -/
theorem gronwall (ha : Adapted r A) (hd : Damping (E := E) θₚ r.δ (r.γ + 2) r.K)
    (hx : Equation r A πₛ θₚ T x n) (hy : Equation r A πₛ θₚ T y m)
    (ht : t ∈ Icc 0 T) {b : ℝ → ℝ} (hb : IntervalIntegrable b volume 0 t)
    (hbm : ∀ s ∈ Icc 0 t, ‖πₛ (n s) - πₛ (m s)‖ ≤ b s) :
    dist (x t) (y t) ≤ exp (r.γ * t) * dist (x 0) (y 0) +
      ∫ s in (0:ℝ)..t, exp (r.γ * (t - s)) * b s := by
  have hx' := hx.restrict ht.2
  have hy' := hy.restrict ht.2
  have hk := (hd.range 0).1.trans (hd.range 0).2
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  apply integrate_comparison ht.1 ((hx'.ac ht.1).sub (hy'.ac ht.1)) hb
  filter_upwards [hx'.ae_deriv ht.1, hy'.ae_deriv ht.1] with s hs hs'
  intro hmem
  refine ⟨_, (hs hmem).sub (hs' hmem), ?_, (norm_nonneg _).trans (hbm s hmem)⟩
  exact (field_comparison p ha hk πₛ (x s).val (y s).val (n s) (m s)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hbm s hmem) (norm_nonneg _)) _)

omit [CompleteSpace E] in
/-- The equation itself supplies integrability of the projected source. -/
theorem Equation.projected_integrable (hd : Damping θ r.δ (r.γ + 2) r.K)
    (hx : Equation r A πₛ θ T x n) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => πₛ (n s)) volume 0 t := by
  have hv := ((hx.restrict ht.2).ac ht.1).continuousOn
  have hθ : Continuous θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K, r.Knn⟩) hd.lip).continuous
  have hf := ((A.continuous.comp_continuousOn hv).add
    ((hθ.comp_continuousOn hv).smul hv)).neg
  apply (hf.intervalIntegrable.sub (hx t ht).1).congr
  intro s _
  exact sub_sub_cancel (-(A (x s).val + θ (x s).val • (x s).val)) (πₛ (n s))

/-- Integral form before applying the projection norm bound. -/
theorem gronwall_projected (ha : Adapted r A) (hd : Damping (E := E) θₚ r.δ (r.γ + 2) r.K)
    (hx : Equation r A πₛ θₚ T x n) (hy : Equation r A πₛ θₚ T y m)
    (ht : t ∈ Icc 0 T) :
    dist (x t) (y t) ≤ exp (r.γ * t) * dist (x 0) (y 0) +
      ∫ s in (0:ℝ)..t, exp (r.γ * (t - s)) * ‖πₛ (n s) - πₛ (m s)‖ :=
  gronwall ha hd hx hy ht
    ((hx.projected_integrable hd ht).sub (hy.projected_integrable hd ht)).norm
    (fun _ _ => le_rfl)

/-- Exactly the comparison field of GraphBounds.toSystem. -/
theorem slowEstimate (ha : Adapted r A) (hp : ‖πₛ‖ ≤ r.C)
    (hd : Damping (E := E) θₚ r.δ (r.γ + 2) r.K)
    (hx : Equation r A πₛ θₚ T x n) (hy : Equation r A πₛ θₚ T y m)
    (t : ℝ) (ht : t ∈ Icc 0 T) (D : ℝ) (_hD : 0 ≤ D)
    (hn : ∀ s ∈ Icc 0 t, dist (n s) (m s) ≤ D * exp (r.μ * s)) :
    dist (x t) (y t) ≤ exp (r.γ * t) * dist (x 0) (y 0) +
      r.C * D * ∫ s in (0:ℝ)..t, exp (r.γ * (t - s)) * exp (r.μ * s) := by
  have hc : Continuous (fun s => r.C * D * exp (r.μ * s)) := by fun_prop
  have hbm (s : ℝ) (hs : s ∈ Icc 0 t) : ‖πₛ (n s) - πₛ (m s)‖ ≤ r.C * D * exp (r.μ * s) := by
    rw [← map_sub, mul_assoc]
    apply (πₛ.le_opNorm _).trans
    exact mul_le_mul hp (by simpa only [dist_eq_norm] using hn s hs) (norm_nonneg _) r.Cpos.le
  apply (gronwall ha hd hx hy ht (hc.intervalIntegrable _ _) hbm).trans_eq
  rw [← intervalIntegral.integral_const_mul]
  exact congrArg (_ + ·) (intervalIntegral.integral_congr fun _ _ => mul_left_comm _ _ _)

end ExactFluid.OuterCutoff.SlowSolver
