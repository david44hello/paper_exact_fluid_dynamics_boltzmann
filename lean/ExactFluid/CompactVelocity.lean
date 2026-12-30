-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FrequencySpectrum

@[expose] public section

noncomputable section
namespace ExactFluid.FrequencySpectrum
open MeasureTheory Set Filter Topology HighFrequency
open scoped ComplexConjugate

/-!
# Compactness of the velocity collision operator

This proves the compactness assertion following Theorem 4.1. Each bounded
cutoff supplied by the Grad hypothesis has square-integrable rows
with uniformly bounded squared norms and bounded output support.
Bessel's inequality then bounds the sum of squared image norms on every
finite orthonormal family. This gives finite-rank approximation by
orthogonal projection. The Schur estimate controls the error in removing
the cutoff.
-/

namespace VelocityCutoff
open SpectralSplit.Flights

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Adjoin one unit vector orthogonal to the span of a finite family. -/
theorem extend_orthonormal {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℂ v)
    {y : E} (hy : ‖y‖ = 1) (ho : y ∈ (Submodule.span ℂ (range v))ᗮ) :
    Orthonormal ℂ (Fin.cons y v : Fin (n+1) → E) := by
  have h₀ (i : Fin n) : v i ∈ Submodule.span ℂ (range v) :=
    Submodule.subset_span (mem_range_self i)
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hy
    | succ i => simpa using hv.1 i
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · simpa using (Submodule.mem_orthogonal' _ _).mp ho _ (h₀ _)
  · simpa using (Submodule.mem_orthogonal _ _).mp ho _ (h₀ _)
  · simpa using hv.2 (show _ ≠ _ from fun h => hij (congrArg Fin.succ h))

/-- A uniform bound on finite sums of squared image norms forces small
operator norm on the orthogonal complement of some finite dimensional space. -/
theorem small_on_complement {T : E →L[ℂ] E} {D ε : ℝ}
    (hT : ∀ {n : ℕ} (v : Fin n → E), Orthonormal ℂ v → ∑ i, ‖T (v i)‖ ^ 2 ≤ D)
    (he : 0 < ε) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧ ∀ x ∈ Vᗮ, ‖T x‖ ≤ ε * ‖x‖ := by
  by_contra! h
  have bad (k : ℕ) : ∃ v : Fin k → E, Orthonormal ℂ v ∧ ∀ i, ε < ‖T (v i)‖ := by
    induction k with
    | zero => exact ⟨fun _ => 0, Orthonormal.of_isEmpty _, fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      let V := Submodule.span ℂ (range v)
      obtain ⟨x,hx,hxt⟩ := h V (FiniteDimensional.span_of_finite ℂ (finite_range v))
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr (by intro heq; simp [heq] at hxt)
      let c := (‖x‖ : ℂ)⁻¹
      have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
      have hnx : ‖c • x‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hxp.ne']
      refine ⟨_, extend_orthonormal hv hnx (Vᗮ.smul_mem c hx), ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, map_smul, norm_smul, hc, mul_comm, ← div_eq_mul_inv]
        exact (lt_div_iff₀ hxp).mpr hxt
      | succ i => simpa using hv' i
  obtain ⟨k,hk⟩ := exists_nat_gt (D / ε^2)
  obtain ⟨v,hv,hv'⟩ := bad k
  apply (not_le.mpr ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hk))
  refine le_trans ?_ (hT v hv)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ he.le (hv' i).le 2)

variable [CompleteSpace E]

/-- The finite orthonormal family criterion for Hilbert–Schmidt operators
implies compactness by approximation with finite-rank operators. -/
theorem compact_of_trace {T : E →L[ℂ] E} {D : ℝ}
    (hT : ∀ {n : ℕ} (v : Fin n → E), Orthonormal ℂ v → ∑ i, ‖T (v i)‖ ^ 2 ≤ D) :
    IsCompactOperator T := by
  let S := {F : E →L[ℂ] E | IsCompactOperator F}
  have hS : IsClosed S := isClosed_setOfPred_isCompactOperator
  change T ∈ S
  rw [← hS.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨V,hV,hsmall⟩ := small_on_complement hT (half_pos he)
  let _ := FiniteDimensional.proper ℂ V
  refine ⟨T.comp V.starProjection, ?_, ?_⟩
  · have hc := isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto
    exact hc.clm_comp (T.comp V.subtypeL)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro x
  change ‖T x - T (V.starProjection x)‖ ≤ _
  rw [← map_sub]
  apply (hsmall _ (V.sub_starProjection_mem_orthogonal x)).trans
  rw [← V.starProjection_orthogonal_val]
  exact mul_le_mul_of_nonneg_left (Vᗮ.norm_starProjection_apply_le x) (half_pos he).le

end Hilbert

/-- Bessel's inequality for integration against one complex kernel row. -/
theorem row_bessel {n : ℕ} {u : Fin n → Y₀} (hu : Orthonormal ℂ u)
    {f : Velocity → ℂ} (hf : MemLp f 2 volume) :
    (∑ i, ‖∫ w, f w * u i w‖ ^ 2) ≤ ∫ w, ‖f w‖ ^ 2 := by
  let x : Y₀ := hf.star.toLp _
  have hx : ∀ᵐ w, x w = conj (f w) := hf.star.coeFn_toLp
  have hi (i) : (∫ w, f w * u i w) = inner ℂ x (u i) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with w hw
    rw [RCLike.inner_apply', hw, starRingEnd_self_apply]
  have he (i) : ‖∫ w, f w * u i w‖ = ‖inner ℂ (u i) x‖ := by
    rw [hi i, ← inner_conj_symm, Complex.norm_conj]
  simp_rw [he]
  refine (hu.sum_inner_products_le x).trans_eq ?_
  rw [Physical.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hx] with w hw
  rw [hw, Complex.norm_conj]

variable {l : Velocity → Velocity → ℂ} {C M R : ℝ}

/-- A bounded row has squared integral at most its supremum bound times
its Schur bound. -/
theorem row_square (hl : Schur l C C) (hM : 0 ≤ M) (hb : ∀ v w, ‖l v w‖ ≤ M)
    (v : Velocity) : MemLp (l v) 2 volume ∧ (∫ w, ‖l v w‖ ^ 2) ≤ M * C := by
  have hm : Measurable (l v) := hl.measurable.comp measurable_prodMk_left
  have hi := (hl.row v).1.const_mul M
  have hle (w) : ‖l v w‖ ^ 2 ≤ M * ‖l v w‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb v w) (norm_nonneg _)
  have hs : Integrable (fun w => ‖l v w‖ ^ 2) := by
    apply hi.mono' (hm.norm.pow_const _).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle w
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hs,
    (integral_mono hs hi hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hl.row v).2 hM

/-- Integrating the row estimate over the output ball gives a uniform
trace bound for the cutoff operator. -/
theorem compact_cutoff {L : Y₀ →L[ℂ] Y₀}
    (hL : ∀ u : Y₀, ∀ᵐ v, L u v = ∫ w, l v w * u w)
    (hl : Schur l C C) (hM : 0 ≤ M) (hb : ∀ v w, ‖l v w‖ ≤ M)
    (hs : ∀ v, R < ‖v‖ → ∀ w, l v w = 0) : IsCompactOperator L := by
  let ball := Metric.closedBall (0 : Velocity) R
  let bound := ball.indicator (fun _ => M * C)
  have hi : Integrable bound := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  apply compact_of_trace (D := ∫ v, bound v)
  intro n u hu
  have hsq (i) : Integrable (fun v => ‖L (u i) v‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  simp_rw [Physical.norm_sq_integral]
  rw [← integral_finsetSum _ (fun i _ => hsq i)]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hsq i) hi
  filter_upwards [ae_all_iff.mpr (fun i => hL (u i))] with v hv
  simp_rw [hv]
  by_cases h : v ∈ ball
  · rw [show bound v = M * C from indicator_of_mem h _]
    obtain ⟨hm,hle⟩ := row_square hl hM hb v
    exact (row_bessel hu hm).trans hle
  · have hv' : R < ‖v‖ := by simpa [ball] using h
    rw [show bound v = 0 from indicator_of_notMem h _]
    simp [hs v hv']

/-- Schur's inequality for a velocity operator specified by its action
on representatives. -/
theorem schur_bound {a b : ℝ} (hl : Schur l a b) (ha : 0 < a) (hb : 0 ≤ b)
    {u y : Y₀} (h : ∀ᵐ v, y v = ∫ w, l v w * u w) :
    ‖y‖ ^ 2 ≤ a * b * ‖u‖ ^ 2 := by
  rw [Physical.norm_sq_integral, Physical.norm_sq_integral]
  exact (schur_fibre_full hl ha hb (f := u) (g := y)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
    ((Lp.stronglyMeasurable y).measurable.norm.pow_const _).aestronglyMeasurable
    (Lp.stronglyMeasurable u).measurable h).2.2

/-- Construct the bounded linear velocity operator of a Schur kernel. -/
theorem operator_of_schur (hl : Schur l C C) (hC : 0 < C) :
    ∃ L : Y₀ →L[ℂ] Y₀, ∀ u : Y₀, ∀ᵐ v, L u v = ∫ w, l v w * u w := by
  let g (u : Y₀) (v : Velocity) := ∫ w, l v w * u w
  have spec (u : Y₀) : MemLp (g u) 2 volume ∧
      ∀ᵐ v, Integrable (fun w => l v w * u w) := by
    have hu := (Lp.stronglyMeasurable u).measurable
    have hm : StronglyMeasurable (Function.uncurry (fun v w => l v w * u w)) :=
      (hl.measurable.mul (hu.comp measurable_snd)).stronglyMeasurable
    have hg : Measurable (g u) := hm.integral_prod_right.measurable
    have h := schur_fibre_full hl hC hC.le (f := u) (g := g u)
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp (Lp.memLp u))
      (hg.norm.pow_const _).aestronglyMeasurable hu (Eventually.of_forall fun _ => rfl)
    exact ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr h.2.1, h.1⟩
  let T (u : Y₀) : Y₀ := (spec u).1.toLp _
  have hT (u : Y₀) : ∀ᵐ v, T u v = ∫ w, l v w * u w := (spec u).1.coeFn_toLp
  let L : Y₀ →ₗ[ℂ] Y₀ :=
    { toFun := T
      map_add' := by
        intro u y
        apply Lp.ext
        filter_upwards [hT (u+y), hT u, hT y, Lp.coeFn_add (T u) (T y),
          (spec u).2, (spec y).2] with v h₁ h₂ h₃ h₄ hi hj
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, ← integral_add hi hj]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u y] with w hw
        rw [hw, Pi.add_apply, mul_add]
      map_smul' := by
        intro z u
        change T (z • u) = z • T u
        apply Lp.ext
        filter_upwards [hT (z • u), hT u, Lp.coeFn_smul z (T u)] with v h₁ h₂ h₃
        rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₂, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul z u] with w hw
        rw [hw, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hb (u : Y₀) : ‖L u‖ ≤ C * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq C]
    exact schur_bound hl hC hC.le (hT u)
  exact ⟨L.mkContinuous C hb, hT⟩

/-- Only the row error needs to be small. The column error remains
bounded by the sum of the two Schur constants, even for asymmetric cutoffs. -/
theorem schur_remainder {k : Velocity → Velocity → ℂ} {δ : ℝ}
    (hk : Schur k C C) (hl : Schur l C C)
    (hr : ∀ v, (∫ w, ‖k v w - l v w‖) ≤ δ) :
    Schur (fun v w => k v w - l v w) δ (C + C) := by
  refine ⟨hk.measurable.sub hl.measurable, ?_, ?_⟩
  · intro v
    have h₁ : Measurable (k v) := hk.measurable.comp measurable_prodMk_left
    have h₂ : Measurable (l v) := hl.measurable.comp measurable_prodMk_left
    exact ⟨((hk.row v).1.add (hl.row v).1).mono' (h₁.sub h₂).norm.aestronglyMeasurable
      (Eventually.of_forall fun w => by simpa using norm_sub_le (k v w) (l v w)), hr v⟩
  · intro w
    have h₁ : Measurable (fun v => k v w) := hk.measurable.comp measurable_prodMk_right
    have h₂ : Measurable (fun v => l v w) := hl.measurable.comp measurable_prodMk_right
    have hsum := (hk.col w).1.add (hl.col w).1
    have hi := hsum.mono' (h₁.sub h₂).norm.aestronglyMeasurable
      (Eventually.of_forall fun v => by simpa using norm_sub_le (k v w) (l v w))
    refine ⟨hi, (integral_mono hi hsum (fun _ => norm_sub_le _ _)).trans ?_⟩
    rw [integral_add' (hk.col w).1 (hl.col w).1]
    exact add_le_add (hk.col w).2 (hl.col w).2

end VelocityCutoff

open VelocityCutoff

/-- Compactness of the collision integral on the complex velocity Hilbert
space, as used in the spectral assertion following Theorem 4.1. -/
theorem compact_velocity {m : Maxwell} {A B C : ℝ} {K : Y₀ →L[ℂ] Y₀}
    (hA : 0 < A) (hB : 0 < B) (hK : Represents m A B K)
    (G : SpectralSplit.Flights.Grad (Physical.kernel m A B) C) :
    IsCompactOperator K := by
  let S := {F : Y₀ →L[ℂ] Y₀ | IsCompactOperator F}
  have hS : IsClosed S := isClosed_setOfPred_isCompactOperator
  change K ∈ S
  rw [← hS.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hC := G.positive
  -- The squared operator error is at most δ times the column bound 2C.
  let δ := (ε / 2) ^ 2 / (C + C)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨l,R,M,_,hM,hm,hb,hs,hdom,hr,_⟩ := G.approximants δ hδ
  have hl := G.dominated hm hdom
  obtain ⟨L,hL⟩ := operator_of_schur hl hC
  refine ⟨L, compact_cutoff hL hl hM hb (fun v hv w => hs v w (Or.inl hv)), ?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le
  intro u
  have hdiff : ∀ᵐ v, (K u - L u) v = ∫ w, (Physical.kernel m A B v w - l v w) * u w := by
    filter_upwards [hK u, hL u, Lp.coeFn_sub (K u) (L u)] with v hv hv' heq
    have hi : Integrable (fun w => l v w * u w) :=
      (row_square hl hM hb v).1.integrable_mul (Lp.memLp u)
    rw [heq, Pi.sub_apply, hv, hv',
      ← integral_sub (Physical.kernel_integrable m hA.le hB.le v u) hi]
    simp only [sub_mul]
  have h := schur_bound (schur_remainder G.schur hl hr) hδ (by positivity) hdiff
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← show δ * (C + C) = (ε / 2) ^ 2 from div_mul_cancel₀ _ (by positivity)]
  exact h

end ExactFluid.FrequencySpectrum
end
