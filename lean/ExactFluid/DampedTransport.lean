-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedSource

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Integrated local energy along measurable characteristics. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


/-!
This route to the local estimate needs only velocity coercivity. The
logarithm of the spatial weight is Lipschitz along every characteristic.
We integrate before using the gap, so no finite ν-moment at time zero is required.
-/

open scoped NNReal

variable {ε l t a γ : ℝ}

def logW (l ε : ℝ) (x v : Velocity) (s : ℝ) :=
  2*l*s - 2*ε*‖x + s • v‖

theorem logW_lip (hl : 0 < l) (he : 0 < ε) (x v : Velocity) :
    LipschitzWith ⟨2*l + 2*ε*‖v‖,by positivity⟩ (logW l ε x v) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  have h := abs_norm_sub_norm_le (x + r • v) (x + s • v)
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs] at h
  rw [Real.dist_eq, Real.dist_eq]
  unfold logW
  rw [show 2*l*r - 2*ε*‖x+r • v‖ - (2*l*s - 2*ε*‖x+s • v‖) =
      2*l*(r-s) - 2*ε*(‖x+r • v‖ - ‖x+s • v‖) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*l), abs_mul (2*ε),
    abs_of_pos (by positivity : 0 < 2*ε)]
  change _ ≤ (2*l + 2*ε*‖v‖)*|r-s|
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*ε)]

theorem exp_ac {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 t) :
    AbsolutelyContinuousOnInterval (fun s => Real.exp (f s)) 0 t := by
  obtain ⟨B,hB⟩ := (isCompact_uIcc.bddAbove_image hf.continuousOn)
  have h : LipschitzOnWith ⟨Real.exp B,(Real.exp_pos _).le⟩ Real.exp (Iic B) := by
    refine (convex_Iic B).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) ?_
    intro x hx
    change ‖Real.exp x‖₊ ≤ _
    change ‖Real.exp x‖ ≤ Real.exp B
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hx
  exact h.comp_absolutelyContinuousOnInterval (fun s hs => hB ⟨s,hs,rfl⟩) hf

def trackW (l ε : ℝ) (x v : Velocity) (s : ℝ) :=
  Real.exp (logW l ε x v s) * (1/poly 2 v)^2

theorem trackW_eq (l ε : ℝ) (p : Point) (s : ℝ) :
    trackW l ε p.1 p.2 s = Real.exp (2*l*s) * (ρ ε (flow s p))^2 := by
  simp only [trackW, logW, ρ, flow, mul_pow, sq (Real.exp _), ← Real.exp_add, ← mul_assoc]
  ring_nf

private theorem scalar_algebra {w y d u : ℝ} (hw : 0 ≤ w) (hd : d ≤ 2*γ*a) :
    w*d*(y*y) + w*((-(a*y)+u)*y + y*(-(a*y)+u)) ≤
    2*w*(y*u) - 2*(1-γ)*w*(a*y^2) := by
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hw (sq_nonneg y))]

/-- Scalar integrated energy, valid without spatial derivatives of the datum. -/
theorem track_energy (hl : 0 < l) (he : 0 < ε) (ht : 0 ≤ t)
    (x v : Velocity) (hgap : 2*l + 2*ε*‖v‖ ≤ 2*γ*a)
    (y u : ℝ → ℝ) (hi : IntervalIntegrable (fun s => -(a*y s)+u s) volume 0 t)
    (hy : ∀ s ≥ 0, y s = y 0 + ∫ r in (0:ℝ)..s, -(a*y r)+u r)
    (hj : IntervalIntegrable (fun s => 2*trackW l ε x v s*(y s*u s)) volume 0 t)
    (hd : IntervalIntegrable (fun s => 2*(1-γ)*trackW l ε x v s*(a*y s^2)) volume 0 t) :
    trackW l ε x v t * y t ^ 2 +
      (∫ s in (0:ℝ)..t, 2*(1-γ)*trackW l ε x v s*(a*y s^2)) ≤
    trackW l ε x v 0 * y 0 ^ 2 +
      (∫ s in (0:ℝ)..t, 2*trackW l ε x v s*(y s*u s)) := by
  let f := logW l ε x v
  let w := trackW l ε x v
  let Y := fun s => y 0 + ∫ r in (0:ℝ)..s, -(a*y r)+u r
  let H := fun s => w s * (Y s * Y s)
  have hf := logW_lip hl he x v
  have hf' : AbsolutelyContinuousOnInterval f 0 t :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have ha : AbsolutelyContinuousOnInterval w 0 t :=
    (exp_ac hf').fun_mul (ContDiffOn.absolutelyContinuousOnInterval (by fun_prop))
  have h0 : AbsolutelyContinuousOnInterval (fun _ => y 0) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hY : AbsolutelyContinuousOnInterval Y 0 t := h0.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hH : AbsolutelyContinuousOnInterval H 0 t := ha.fun_mul (hY.fun_mul hY)
  have heq (s : ℝ) (hs : 0 ≤ s) : Y s = y s := (hy s hs).symm
  have hineq : (∫ s in (0:ℝ)..t, deriv H s) ≤
      ∫ s in (0:ℝ)..t, 2*w s*(y s*u s) - 2*(1-γ)*w s*(a*y s^2) := by
    apply intervalIntegral.integral_mono_ae_restrict ht hH.intervalIntegrable_deriv (hj.sub hd)
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hf'.ae_differentiableAt, hi.ae_hasDerivAt_integral] with s hs hs' hst
    have hst' : s ∈ uIcc (0:ℝ) t := by rwa [uIcc_of_le ht]
    have h₁ : HasDerivAt Y (-(a*y s)+u s) s :=
      (hs' hst' 0 (by simp)).const_add _
    have h₂ : HasDerivAt w (w s * deriv f s) s := by
      have h' := (hs hst').hasDerivAt.exp.mul_const ((1/poly 2 v)^2)
      rw [mul_right_comm] at h'
      exact h'
    have hd' : deriv f s ≤ 2*γ*a :=
      (le_abs_self _).trans ((norm_deriv_le_of_lipschitz (x₀ := s) hf).trans hgap)
    change deriv (w * (Y*Y)) s ≤ _
    rw [(h₂.mul (h₁.mul h₁)).deriv, Pi.mul_apply, heq s hst.1]
    exact scalar_algebra (by unfold w trackW; positivity) hd'
  rw [hH.integral_deriv_eq_sub, intervalIntegral.integral_sub hj hd] at hineq
  unfold H at hineq
  rw [heq t ht, heq 0 le_rfl] at hineq
  unfold w at hineq
  linarith only [hineq]

/-- The right side has only the gain term and is integrable. Integrating
the nonnegative loss first in time proves its joint integrability, even
for data for which the initial frequency energy diverges. -/
theorem integrated_comparison {μ : Measure ℝ} [SFinite μ]
    {e₀ e₁ : Density} {J D : Point → ℝ → ℝ}
    (i₀ : Integrable e₀) (i₁ : Integrable e₁)
    (ij : Integrable (Function.uncurry J) ((volume : Measure Point).prod μ))
    (md : Measurable (Function.uncurry D)) (hd : ∀ z r, 0 ≤ D z r)
    (id' : ∀ z, Integrable (D z) μ)
    (h : ∀ z, e₁ z + (∫ r, D z r ∂μ) ≤ e₀ z + (∫ r, J z r ∂μ))
    (hg : ∀ᵐ r ∂μ, Integrable (fun z => J z r) → Integrable (fun z => D z r) →
      (∫ z, J z r) ≤ ∫ z, D z r) :
    (∫ z, e₁ z) ≤ ∫ z, e₀ z := by
  have id : Integrable (Function.uncurry D) ((volume : Measure Point).prod μ) := by
    apply (integrable_prod_iff md.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ id', ?_⟩
    have hm : Measurable (fun z => ∫ r, D z r ∂μ) := integral_meas md
    have he (z : Point) : (∫ r, ‖Function.uncurry D (z,r)‖ ∂μ) = ∫ r, D z r ∂μ := by
      simp only [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (hd _ _)]
    simp_rw [he]
    apply ((i₀.add ij.integral_prod_left).sub i₁).mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hd z))]
    exact le_sub_iff_add_le'.mpr (h z)
  have hh := integral_mono (i₁.add id.integral_prod_left) (i₀.add ij.integral_prod_left)
    (show (e₁ + fun z => ∫ r, D z r ∂μ) ≤ (e₀ + fun z => ∫ r, J z r ∂μ) from h)
  have hk : (∫ r, ∫ z, J z r ∂volume ∂μ) ≤ ∫ r, ∫ z, D z r ∂volume ∂μ := by
    refine integral_mono_ae ij.integral_prod_right id.integral_prod_right ?_
    filter_upwards [hg,ij.prod_left_ae,id.prod_left_ae] with r hr hj hd'
    exact hr hj hd'
  simp only [Pi.add_apply] at hh
  rw [integral_add i₁ id.integral_prod_left, integral_add i₀ ij.integral_prod_left] at hh
  simp only [Function.uncurry] at hh
  rw [integral_integral_swap ij, integral_integral_swap id] at hh
  exact le_of_add_le_add_right (hh.trans (add_le_add_right hk _))

/-- The phase-space shear has unit Jacobian at every time. -/
theorem flow_preserving (r : ℝ) : MeasurePreserving (flow r) volume volume := by
  have hs : MeasurePreserving (fun p : Point => (p.1,p.2 + r • p.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure Velocity)).skew_product
      (g := fun v y => y + r • v) (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun v => (measurePreserving_add_right
        (volume : Measure Velocity) (r • v)).map_eq)
  exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)

theorem flow_embedding (r : ℝ) : MeasurableEmbedding (flow r) := by
  let e : Point ≃ᵐ Point :=
    { toFun := flow r
      invFun := flow (-r)
      left_inv := fun z => by simp [flow, neg_smul]
      right_inv := fun z => by simp [flow, neg_smul]
      measurable_toFun := (flow_preserving r).measurable
      measurable_invFun := (flow_preserving (-r)).measurable }
  exact e.measurableEmbedding

theorem space_time_weight (he : 0 < ε) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun a : Point × ℝ => (ρ ε (flow a.2 a.1))^2)
      ((volume : Measure Point).prod μ) := by
  have hi := (ρ_mem he).integrable_sq
  refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by unfold flow; fun_prop))).mpr ⟨?_,?_⟩
  · filter_upwards with r
    exact (flow_preserving r).integrable_comp_of_integrable hi
  · refine (integrable_const (∫ p, (ρ ε p)^2)).congr ?_
    filter_upwards with r
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact ((flow_preserving r).integral_comp (flow_embedding r) (fun p => (ρ ε p)^2)).symm

end
end ExactFluid.DampedCore
