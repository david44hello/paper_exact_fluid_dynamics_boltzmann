-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Basic

@[expose] public section
noncomputable section
namespace ExactFluid.Adapted

/-!
The map sending x to its weighted past orbit realizes the integrated
inner product in L². Integrating the derivative of its squared pointwise
norm proves the Lyapunov identity and injectivity at once. A choice of
orthonormal bases then puts the new coordinates back on E.
-/

open Real MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace

/-- The derivative at zero and the group law give strong continuity and
differentiability at every time. -/
structure SlowGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : ℝ → E →L[ℝ] E
  A : E →L[ℝ] E
  zero : ∀ x, S 0 x = x
  add : ∀ s t x, S (s+t) x = S s (S t x)
  gen : ∀ x, HasDerivAt (fun t => S t x) (A x) 0

namespace SlowGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (G : SlowGroup E) {γ : ℝ}

/-- Pointwise form of the backward operator bound, with a strict gap. -/
def Growth (γ : ℝ) : Prop :=
  ∃ a C : ℝ, a < γ ∧ ∀ t ≥ 0, ∀ x, ‖G.S (-t) x‖ ≤ C * exp (a*t) * ‖x‖

theorem growth_of_opNorm {a C : ℝ} (ha : a < γ)
    (h : ∀ t ≥ 0, ‖G.S (-t)‖ ≤ C * exp (a*t)) : G.Growth γ :=
  ⟨a,C,ha,fun t ht x => ((G.S (-t)).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg _))⟩

theorem deriv (x : E) (t : ℝ) :
    HasDerivAt (fun s => G.S s x) (G.S t (G.A x)) t := by
  have h := (G.S t).hasFDerivAt.comp_hasDerivAt 0 (G.gen x)
  rw [← sub_self t] at h
  simpa only [Function.comp_def, ← G.add, add_sub_cancel] using h.comp_sub_const t t

theorem continuous (x : E) : Continuous (fun t => G.S t x) :=
  continuous_iff_continuousAt.mpr fun t => (G.deriv x t).continuousAt

def orbit (γ : ℝ) (x : E) (t : ℝ) : E := exp (-γ*t) • G.S (-t) x

theorem orbit_continuous (γ : ℝ) (x : E) : Continuous (G.orbit γ x) :=
  (show Continuous (fun t : ℝ => exp (-γ*t)) by fun_prop).smul
    ((G.continuous x).comp continuous_neg)

theorem orbit_deriv (γ : ℝ) (x : E) (t : ℝ) :
    HasDerivAt (G.orbit γ x) (-G.orbit γ (γ • x + G.A x) t) t := by
  have h := (G.deriv x (-t)).scomp t (hasDerivAt_id' t).neg
  have he := ((hasDerivAt_id' t).const_mul (-γ)).exp
  apply (he.smul h).congr_deriv
  simp only [orbit, map_add, map_smul, Function.comp_apply, mul_one, neg_smul, one_smul]
  module

private theorem orbit_sq_le {a C : ℝ}
    (h : ∀ t ≥ 0, ∀ x, ‖G.S (-t) x‖ ≤ C * exp (a*t) * ‖x‖)
    (γ : ℝ) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖G.orbit γ x t‖^2 ≤ (C * ‖x‖)^2 * exp ((2*(a-γ))*t) := by
  rw [orbit, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ (exp (-γ*t) * (C * exp (a*t) * ‖x‖)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (h t ht x) (exp_pos _).le) _
    _ = _ := by
      rw [show 2*(a-γ)*t = (-γ*t + a*t) + (-γ*t + a*t) by ring, exp_add, exp_add]
      ring

theorem orbit_tendsto (h : G.Growth γ) (x : E) :
    Tendsto (fun t => ‖G.orbit γ x t‖^2) atTop (𝓝 0) := by
  obtain ⟨a,C,ha,hb⟩ := h
  have hl := (tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (show 2*(a-γ) < 0 by linarith) tendsto_id)).const_mul
      ((C * ‖x‖)^2)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact G.orbit_sq_le hb γ x ht

theorem orbit_memLp (h : G.Growth γ) (x : E) :
    MemLp (G.orbit γ x) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨a,C,ha,hb⟩ := h
  have hm := G.orbit_continuous γ x
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply ((integrableOn_exp_mul_Ioi (show 2*(a-γ) < 0 by linarith) 0).const_mul
    ((C * ‖x‖)^2)).mono' (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact G.orbit_sq_le hb γ x (le_of_lt ht)

def past (h : G.Growth γ) : E →ₗ[ℝ] Lp E 2 (volume.restrict (Ioi (0:ℝ))) where
  toFun x := (G.orbit_memLp h x).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(G.orbit_memLp h (x+y)).coeFn_toLp,
      Lp.coeFn_add ((G.orbit_memLp h x).toLp _) ((G.orbit_memLp h y).toLp _),
      (G.orbit_memLp h x).coeFn_toLp, (G.orbit_memLp h y).coeFn_toLp] with t he ha hx hy
    simp only [he, ha, Pi.add_apply, hx, hy, orbit, map_add, smul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(G.orbit_memLp h (c • x)).coeFn_toLp,
      Lp.coeFn_smul c ((G.orbit_memLp h x).toLp _),
      (G.orbit_memLp h x).coeFn_toLp] with t he ha hx
    simp only [RingHom.id_apply, he, ha, Pi.smul_apply, hx, orbit, map_smul, smul_comm c]

theorem past_ae (h : G.Growth γ) (x : E) :
    G.past h x =ᵐ[volume.restrict (Ioi 0)] G.orbit γ x :=
  (G.orbit_memLp h x).coeFn_toLp

theorem past_inner (h : G.Growth γ) (x y : E) :
    ⟪G.past h x, G.past h y⟫ = ∫ t in Ioi 0, ⟪G.orbit γ x t, G.orbit γ y t⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [G.past_ae h x, G.past_ae h y] with t hx hy
  rw [hx,hy]

theorem past_lyapunov (h : G.Growth γ) (x : E) :
    2 * ⟪G.past h x, G.past h (γ • x + G.A x)⟫ = ‖x‖^2 := by
  let y := γ • x + G.A x
  have hi : IntegrableOn (fun t => ⟪G.orbit γ x t, G.orbit γ y t⟫) (Ioi 0) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (G.past h x) (G.past h y)).congr
    filter_upwards [G.past_ae h x, G.past_ae h y] with t hx hy
    rw [hx,hy]
  have hd (t : ℝ) (_ : t ∈ Ici 0) :
      HasDerivAt (fun s => ‖G.orbit γ x s‖^2)
        ((-2) * ⟪G.orbit γ x t, G.orbit γ y t⟫) t := by
    simpa only [inner_neg_right, mul_neg, neg_mul, y] using (G.orbit_deriv γ x t).norm_sq
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.const_mul (-2)) (G.orbit_tendsto h x)
  rw [integral_const_mul, ← G.past_inner h, show G.orbit γ x 0 = x by simp [orbit, G.zero]] at ht
  change 2 * ⟪G.past h x, G.past h y⟫ = _
  linarith

theorem past_injective (h : G.Growth γ) : Function.Injective (G.past h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he := G.past_lyapunov h x
  rw [hx, inner_zero_left, mul_zero] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)

variable [FiniteDimensional ℝ E]

/-- The weighted past orbit is a continuous linear equivalence onto its
finite-dimensional range with the inherited Hilbert structure. -/
def toPast (h : G.Growth γ) : E ≃L[ℝ] LinearMap.range (G.past h) :=
  (LinearEquiv.ofInjective (G.past h) (G.past_injective h)).toContinuousLinearEquiv

/-- Return to E by an orthonormal basis identification of the range. -/
def identify (h : G.Growth γ) : LinearMap.range (G.past h) ≃ₗᵢ[ℝ] E :=
  (stdOrthonormalBasis ℝ _).equiv (stdOrthonormalBasis ℝ E)
    (finCongr (G.toPast h).symm.toLinearEquiv.finrank_eq)

/-- Apply this coordinate change to the slow vector before taking its norm. -/
def change (h : G.Growth γ) : E ≃L[ℝ] E :=
  (G.toPast h).trans (G.identify h).toContinuousLinearEquiv

theorem change_inner (h : G.Growth γ) (x y : E) :
    ⟪G.change h x, G.change h y⟫ = ⟪G.past h x, G.past h y⟫ :=
  (G.identify h).inner_map_map (G.toPast h x) (G.toPast h y)

/-- The adapted norm, starting with an invariant inner product. -/
theorem change_norm_sq (h : G.Growth γ) (x : E) :
    ‖G.change h x‖^2 = ∫ t in Ioi 0, exp (-2*γ*t) * ‖G.S (-t) x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, G.change_inner, G.past_inner]
  apply integral_congr_ae
  filter_upwards with t
  rw [real_inner_self_eq_norm_sq, orbit, norm_smul, Real.norm_of_nonneg (exp_pos _).le,
    mul_pow, show -2*γ*t = -γ*t + -γ*t by ring, exp_add, sq (exp _)]

/-- Applies simultaneously to every commuting translation. -/
theorem change_isometric (h : G.Growth γ) (T : E → E) (hi : ∀ x, ‖T x‖ = ‖x‖)
    (hc : ∀ t x, T (G.S t x) = G.S t (T x)) (x : E) :
    ‖G.change h (T x)‖ = ‖G.change h x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [G.change_norm_sq, G.change_norm_sq]
  simp_rw [← hc, hi]

theorem lyapunov (h : G.Growth γ) (x : E) :
    2 * (⟪G.change h (G.A x), G.change h x⟫ + γ * ‖G.change h x‖^2) = ‖x‖^2 := by
  have he := G.past_lyapunov h x
  rw [← G.change_inner h, map_add, map_smul, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm _ (G.change h x)] at he
  rwa [add_comm] at he

/-- The derivative of the weighted squared norm, computed using the integrated identity. -/
theorem weighted_deriv (h : G.Growth γ) (x : E) :
    HasDerivAt (fun t : ℝ => exp (2*γ*t) * ‖G.change h (G.S t x)‖^2) (‖x‖^2) 0 := by
  have h₁ := ((hasDerivAt_id' (0:ℝ)).const_mul (2*γ)).exp
  have h₂ := ((G.change h).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (G.gen x)).norm_sq
  apply (h₁.mul h₂).congr_deriv
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, G.zero, mul_zero, exp_zero,
    one_mul, mul_one, real_inner_comm _ (G.change h x)]
  linarith [G.lyapunov h x]

/-- Conjugate a linear map into the adapted coordinates. -/
def conjugate (h : G.Growth γ) (L : E →L[ℝ] E) : E →L[ℝ] E :=
  (G.change h).toContinuousLinearMap.comp (L.comp (G.change h).symm.toContinuousLinearMap)

theorem conjugate_apply (h : G.Growth γ) (L : E →L[ℝ] E) (x : E) :
    G.conjugate h L (G.change h x) = G.change h (L x) := by
  change G.change h (L ((G.change h).symm (G.change h x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem conjugate_isometry (h : G.Growth γ) (T : E →L[ℝ] E) (hi : ∀ x, ‖T x‖ = ‖x‖)
    (hc : ∀ t x, T (G.S t x) = G.S t (T x)) : Isometry (G.conjugate h T) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro y
  obtain ⟨x,rfl⟩ := (G.change h).surjective y
  rw [G.conjugate_apply]
  exact G.change_isometric h T hi hc x

/-- Equation (adapted) for the generator acting on the new coordinates. -/
theorem adapted (h : G.Growth γ) (y : E) :
    -γ * ‖y‖^2 ≤ ⟪G.conjugate h G.A y, y⟫ := by
  obtain ⟨x,rfl⟩ := (G.change h).surjective y
  rw [G.conjugate_apply]
  linarith [G.lyapunov h x, sq_nonneg ‖x‖]

theorem conjugate_gen (h : G.Growth γ) (y : E) :
    HasDerivAt (fun t => G.conjugate h (G.S t) y) (G.conjugate h G.A y) 0 :=
  (G.change h).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (G.gen ((G.change h).symm y))

end SlowGroup
end ExactFluid.Adapted
end
