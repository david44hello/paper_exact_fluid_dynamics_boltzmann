-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowSolverEstimate

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff.SlowSolver

open ExactFluid.Graph ExactFluid.Manifold MeasureTheory Set
open scoped RealInnerProductSpace NNReal Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {r : Rates} {A : E →L[ℝ] E} {πₛ : S →L[ℝ] E} {θ : E → ℝ}
variable {n : ℝ → S} {T : ℝ}

/-- Uniform Lipschitz bound in the state before composition with the
nonexpansive projection onto the disk. -/
private theorem state_lipschitz (A : E →L[ℝ] E) (πₛ : S →L[ℝ] E)
    (hd : Damping θ r.δ (r.γ + 2) r.K) :
    ∃ K : ℝ≥0, ∀ z : S, LipschitzWith K (fun v : Disk E r => field A πₛ θ v.val z) := by
  have hk := (hd.range 0).1.trans (hd.range 0).2
  have hK := r.Knn
  have hδ := r.δpos
  refine ⟨⟨‖A‖ + ((r.γ + 2) + r.K * (3 * r.δ)), by positivity⟩,
    fun z => LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  change dist (field A πₛ θ v.val z) (field A πₛ θ w.val z) ≤
    (‖A‖ + ((r.γ + 2) + r.K * (3 * r.δ))) * dist v.val w.val
  rw [field, field, dist_sub_right, dist_neg_neg, add_mul]
  apply (dist_add_add_le _ _ _ _).trans
  apply add_le_add
  · rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact A.le_opNorm _
  · apply (dist_triangle _ (θ v.val • w.val) _).trans
    rw [add_mul, mul_right_comm r.K]
    apply add_le_add
    · apply (dist_smul_le _ _ _).trans
      rw [Real.norm_of_nonneg (hd.range _).1]
      exact mul_le_mul_of_nonneg_right (hd.range _).2 dist_nonneg
    · rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
      exact mul_le_mul (hd.lip _ _) (disk_bound w) (norm_nonneg _)
        (mul_nonneg hK dist_nonneg)

private theorem projected_le (hsmall : ‖πₛ‖ * (r.ε * r.δ) ≤ 2 * r.δ)
    {z : S} (hz : ‖z‖ ≤ r.ε * r.δ) : ‖πₛ z‖ ≤ 2 * r.δ :=
  (πₛ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans hsmall)

/-- The annular inequality from Lemma 2.4(ii), with the age sign. -/
theorem inward (ha : Adapted r A) (hd : Damping θ r.δ (r.γ + 2) r.K)
    {v : E} {z : S} (hv : 2 * r.δ ≤ ‖v‖) (hz : ‖πₛ z‖ ≤ 2 * r.δ) :
    ⟪v, field A πₛ θ v z⟫ ≤ -(‖v‖ ^ 2) := by
  have h := ha v
  rw [real_inner_comm v] at h
  have hf := (real_inner_le_norm v (-πₛ z)).trans
    (mul_le_mul_of_nonneg_left (show ‖-πₛ z‖ ≤ ‖v‖ by rw [norm_neg]; exact hz.trans hv)
      (norm_nonneg v))
  rw [inner_neg_right] at hf
  rw [field, hd.on v hv, inner_sub_right, inner_neg_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [h, hf]

private theorem inward_clip (ha : Adapted r A) (hd : Damping θ r.δ (r.γ + 2) r.K)
    {v : E} {z : S} (hv : 3 * r.δ < ‖v‖) (hz : ‖πₛ z‖ ≤ 2 * r.δ) :
    ⟪v, field A πₛ θ (clip r v).val z⟫ < 0 := by
  have hr := radius_pos r
  have hp := hr.trans hv
  have hc : (clip r v).val = (3 * r.δ / ‖v‖) • v := by simp [clip, not_le.mpr hv]
  have he : ‖(clip r v).val‖ = 3 * r.δ := by
    rw [hc, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hp.le), div_mul_cancel₀ _ hp.ne']
  have hi := inward ha hd (v := (clip r v).val) (by rw [he]; linarith [r.δpos]) hz
  rw [he] at hi
  have hn := hi.trans_lt (neg_neg_of_pos (sq_pos_of_pos hr))
  nth_rw 1 [hc] at hn
  rw [real_inner_smul_left] at hn
  exact neg_of_mul_neg_right hn (div_nonneg hr.le hp.le)

/-- A maximum outside the ball would have strictly negative radial
derivative. The tangent toward time zero works also at the final time. -/
private theorem confined (ha : Adapted r A) (hd : Damping θ r.δ (r.γ + 2) r.K)
    (hn : ∀ s, ‖πₛ (n s)‖ ≤ 2 * r.δ) (hT : 0 ≤ T)
    {v : ℝ → E} (hv : ‖v 0‖ ≤ 3 * r.δ)
    (hder : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt v (field A πₛ θ (clip r (v s)).val (n s)) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 T, ‖v s‖ ≤ 3 * r.δ := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hc : ContinuousOn v (Icc 0 T) := fun s hs => (hder s hs).continuousWithinAt
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ (hc.norm.pow 2)
  have hbound : ‖v u‖ ≤ 3 * r.δ := by
    by_contra! h
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact h.not_ge hv)
    have hi := inward_clip ha hd h (hn u)
    have hcone := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (𝕜 := ℝ) 0 T).segment_subset hu h0)
    have he := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
      (hder u hu).norm_sq.hasFDerivWithinAt hcone
    change (0 - u) * (2 * ⟪v u, field A πₛ θ (clip r (v u)).val (n u)⟫) ≤ 0 at he
    exact he.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hu0) (by linarith only [hi]))
  intro s hs
  have hle : ‖v s‖ ^ 2 ≤ ‖v u‖ ^ 2 := hmax hs
  exact le_trans (le_of_sq_le_sq hle (norm_nonneg _)) hbound

variable [CompleteSpace E]

/-- Solve on the whole prescribed interval by using the bounded field
obtained by clipping its state argument. Its speed bound times T is a
Picard–Lindelöf radius, with no short-time restriction on T. -/
private theorem solve_clip (A : E →L[ℝ] E) (hd : Damping θ r.δ (r.γ + 2) r.K)
    (a : E) (hc : Continuous n) (hn : ∀ s, ‖πₛ (n s)‖ ≤ 2 * r.δ) (hT : 0 ≤ T) :
    ∃ v : ℝ → E, v 0 = a ∧ ∀ s ∈ Icc 0 T,
      HasDerivWithinAt v (field A πₛ θ (clip r (v s)).val (n s)) (Icc 0 T) s := by
  obtain ⟨K, hK⟩ := state_lipschitz A πₛ hd
  let f := fun (s : ℝ) (v : E) => field A πₛ θ (clip r v).val (n s)
  let L : ℝ≥0 := ⟨K * (3 * r.δ) + 2 * r.δ, by have := r.δpos; positivity⟩
  let R : ℝ≥0 := ⟨L * T, mul_nonneg L.coe_nonneg hT⟩
  have hpic : IsPicardLindelof f (⟨0, le_rfl, hT⟩ : Icc 0 T) a R 0 L (K * 1) := by
    constructor
    · intro s _hs
      exact ((hK (n s)).comp (clip_lipschitz r)).lipschitzOnWith
    · intro v _hv
      exact (continuous_const.sub (πₛ.continuous.comp hc)).continuousOn
    · intro s _hs v _hv
      have h := (hK (n s)).dist_le_mul (clip r v) (clip r 0)
      have hl : dist (clip r v) (clip r 0) ≤ 3 * r.δ := by
        rw [Subtype.dist_eq, clip_zero, dist_zero_right]
        exact disk_bound _
      have h0 : f s 0 = -πₛ (n s) := by simp [f, field]
      have h' : dist (f s v) (f s 0) ≤ K * (3 * r.δ) :=
        h.trans (mul_le_mul_of_nonneg_left hl K.coe_nonneg)
      apply (norm_le_norm_sub_add (f s v) (f s 0)).trans
      rw [← dist_eq_norm]
      exact add_le_add h' (by rw [h0, norm_neg]; exact hn s)
    · change (L : ℝ) * max (T - 0) (0 - 0) ≤ (L : ℝ) * T - ↑(0 : ℝ≥0)
      simp [max_eq_left hT]
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Existence with a small continuous source. Only this construction uses
continuity of the given source. -/
theorem solve (ha : Adapted r A) (hd : Damping θ r.δ (r.γ + 2) r.K)
    (hsmall : ‖πₛ‖ * (r.ε * r.δ) ≤ 2 * r.δ) (a : Disk E r)
    (n : ℝ → S) (hc : Continuous n) (hn : ∀ t, ‖n t‖ ≤ r.ε * r.δ)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ x : ℝ → Disk E r, ContinuousOn x (Icc 0 T) ∧ x 0 = a ∧ Equation r A πₛ θ T x n := by
  have hp := fun s => projected_le hsmall (hn s)
  obtain ⟨v, hv, hder⟩ := solve_clip A hd a.val hc hp hT
  have hc' : ContinuousOn v (Icc 0 T) := fun s hs => (hder s hs).continuousWithinAt
  have hconf := confined ha hd hp hT (by rw [hv]; exact disk_bound a) hder
  let x := fun s => clip r (v s)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) : (x s).val = v s := clip_of_le (hconf s hs)
  have hx : ContinuousOn x (Icc 0 T) := (clip_lipschitz r).continuous.comp_continuousOn hc'
  refine ⟨x, hx, by simp [x, hv], ?_⟩
  have hθ : Continuous θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K, r.Knn⟩) hd.lip).continuous
  have hval := continuous_subtypeVal.comp_continuousOn hx
  have hf : ContinuousOn (rhs A πₛ θ x n) (Icc 0 T) :=
    ((A.continuous.comp_continuousOn hval).add
      ((hθ.comp_continuousOn hval).smul hval)).neg.sub (πₛ.continuous.comp hc).continuousOn
  intro b hb
  have hsub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb.2
  have hi : IntervalIntegrable (rhs A πₛ θ x n) volume 0 b :=
    (hf.mono hsub).intervalIntegrable_of_Icc hb.1
  refine ⟨hi, ?_⟩
  rw [he b hb, he 0 ⟨le_rfl, hT⟩]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1 (hc'.mono hsub) _ hi
  intro s hs
  exact (hder s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
    (Icc_mem_nhds hs.1 (hs.2.trans_le hb.2))

end ExactFluid.OuterCutoff.SlowSolver
