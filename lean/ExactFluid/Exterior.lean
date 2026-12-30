-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FrequencySpectrum

@[expose] public section

noncomputable section
namespace ExactFluid.FrequencySpectrum
open MeasureTheory Set Filter Topology HighFrequency
open scoped ENNReal RealInnerProductSpace

/-! # The resolvent outside the closed range of the transport symbol

We prove the exterior inclusion in the spectral assertion following Theorem 4.1.
Write M for multiplication by the reciprocal of the shifted symbol and set
A = −M K. The graph equation is equivalent to (1 − A)x = M f on velocity L².
A fixed vector of A would solve the homogeneous equation on the physical
domain. The Riesz splitting at radius one therefore gives the bounded
resolvent (1 − A)⁻¹ M when the homogeneous equation has only the zero solution.
-/

private theorem measurable_rate (m : Maxwell) : Measurable (collisionRate m.value) := by
  have h : Measurable (Function.uncurry fun v w : Velocity => ‖v - w‖ * m.value w) := by
    unfold Function.uncurry Maxwell.value
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- The real part of the unshifted symbol controls the collision weight.
Both the shifted product and the term restoring the shift are in L². -/
private theorem domain_of_product (m : Maxwell) (k : Velocity) (z : ℂ) (x f : Y₀)
    (h : ∀ᵐ v, f v = (symbol m k v - z) * x v) : Physical.domain m x := by
  have hm := Complex.continuous_ofReal.measurable.comp (measurable_rate m)
  apply ((Lp.memLp f).add ((Lp.memLp x).const_mul z)).mono
    (hm.aestronglyMeasurable.mul (Lp.memLp x).aestronglyMeasurable)
  filter_upwards [h] with v hv
  rw [Pi.mul_apply, Function.comp_apply, Pi.add_apply, hv, sub_mul, sub_add_cancel,
    norm_mul, norm_mul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa [symbol, Real.norm_eq_abs] using Complex.abs_re_le_norm (symbol m k v)

/-- Off the closed range, the reciprocal is uniformly bounded. Hölder's
inequality gives a bounded multiplication operator on L² with the exact
inverse graph of the shifted free operator. -/
private theorem free_inverse (m : Maxwell) (k : Velocity) (z : ℂ)
    (hz : z ∉ closure (range (symbol m k))) :
    ∃ M : Y₀ →L[ℂ] Y₀, ∀ f x : Y₀, M f = x ↔
      Physical.domain m x ∧ ∀ᵐ v, f v = (symbol m k v - z) * x v := by
  rw [Metric.mem_closure_iff] at hz
  push Not at hz
  obtain ⟨δ, hδ, hd⟩ := hz
  have hsep (v : Velocity) : δ ≤ ‖symbol m k v - z‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact hd _ (mem_range_self v)
  have hne (v : Velocity) : symbol m k v - z ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hsep v))
  let g := fun v => (symbol m k v - z)⁻¹
  have hg : MemLp g ∞ volume := by
    have hm : Measurable g := by
      have h := measurable_rate m
      unfold g symbol
      fun_prop
    apply memLp_top_of_bound hm.aestronglyMeasurable δ⁻¹
    filter_upwards with v
    dsimp only [g]
    rw [norm_inv]
    exact inv_anti₀ hδ (hsep v)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let M : Y₀ →L[ℂ] Y₀ := B.holderL volume ∞ 2 2 (hg.toLp g)
  have hM (f : Y₀) : ∀ᵐ v, M f v = (symbol m k v - z)⁻¹ * f v := by
    filter_upwards [B.coeFn_holder (r := 2) (hg.toLp g) f, hg.coeFn_toLp] with v hv he
    rw [he] at hv
    exact hv
  refine ⟨M, fun f x => ?_⟩
  constructor
  · rintro rfl
    have h : ∀ᵐ v, f v = (symbol m k v - z) * M f v := by
      filter_upwards [hM f] with v hv
      rw [hv, mul_inv_cancel_left₀ (hne v)]
    exact ⟨domain_of_product m k z _ _ h, h⟩
  · rintro ⟨_, h⟩
    apply Lp.ext
    filter_upwards [hM f, h] with v hv he
    rw [hv, he, inv_mul_cancel_left₀ (hne v)]

/-- At radius one the Riesz splitting of a compact operator makes every
spectral point on the unit circle an eigenvalue. In particular a trivial
fixed space suffices to invert the identity minus the operator. -/
private theorem compact_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hc : IsCompactOperator A)
    (hr : SpectralSplit.RieszReduction.SingleOperatorRiesz E)
    (hfix : ∀ x, A x = x → x = 0) :
    ∃ S : E →L[ℂ] E, ∀ y x : E, S y = x ↔ y = x - A x := by
  obtain ⟨D⟩ := hr A 1 ⟨A, hc, by simp⟩
  have hb : Function.Bijective ⇑(1 - A) := by
    rw [← ContinuousLinearMap.isUnit_iff_bijective]
    by_contra h
    have hs : (1 : ℂ) ∈ spectrum ℂ A := by rwa [spectrum.mem_iff, map_one]
    obtain ⟨x, hn, hx⟩ := D.exists_eigen hs (by simp)
    rw [one_smul] at hx
    exact hn (hfix x hx)
  let e := ContinuousLinearEquiv.ofBijective (1 - A)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  exact ⟨e.symm.toContinuousLinearMap, fun _ _ => e.symm_apply_eq⟩

/-- Outside the closed symbol range, a point that is not an eigenvalue
of the compactly perturbed operator belongs to its resolvent set. -/
theorem exterior (m : Maxwell) (k : Velocity) (K : Y₀ →L[ℂ] Y₀) (z : ℂ)
    (hc : IsCompactOperator K) (hr : SpectralSplit.RieszReduction.SingleOperatorRiesz Y₀)
    (hne : NoEigen m k K z) (hz : z ∉ closure (range (symbol m k))) :
    Resolves m k K z := by
  obtain ⟨M, hM⟩ := free_inverse m k z hz
  let A := (-M).comp K
  have hgraph (f x : Y₀) : M f = x - A x ↔
      Physical.domain m x ∧ ∀ᵐ v, f v = K x v + (symbol m k v - z) * x v := by
    change M f = x - -M (K x) ↔ _
    rw [sub_neg_eq_add, ← sub_eq_iff_eq_add, ← map_sub, hM]
    apply and_congr_right
    intro _
    apply eventually_congr
    filter_upwards [Lp.coeFn_sub f (K x)] with v hv
    rw [hv, Pi.sub_apply, sub_eq_iff_eq_add']
  have hfix (x : Y₀) (hx : A x = x) : x = 0 := by
    obtain ⟨hd, he⟩ := (hgraph 0 x).mp (by rw [map_zero, hx, sub_self])
    apply hne x hd
    filter_upwards [he, Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv h0
    exact hv.symm.trans h0
  obtain ⟨S, hS⟩ := compact_inverse A (hc.clm_comp (-M)) hr hfix
  exact ⟨S.comp M, fun x f => (hS (M f) x).trans (hgraph f x)⟩

end ExactFluid.FrequencySpectrum
end
