-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MaxwellResidualProjection

@[expose] public section
noncomputable section
namespace ExactFluid.MaxwellResidual
open MeasureTheory Set Filter Topology MatchedMaxwell
open scoped RealInnerProductSpace ENNReal NNReal

variable {q : ℝ} {m : Maxwell} {M : Gas}

/-! A match has exactly the prescribed projection. Thus applying the
complementary projection kills the *whole* linear polynomial in the
Taylor estimate, even before linearizing the moment coordinates. -/

def Matches (q : ℝ) (u U : Gas) : Prop :=
  ∃ n : Maxwell, PlanarData.sameMoments q u n ∧ equilibrium q n U

theorem projection_match (hq : 6 < q) (h : equilibrium q m M) {u U : Gas}
    (hu : Matches q u U) : projection hq m M U = projection hq m M u := by
  obtain ⟨n,hn,hU⟩ := hu
  exact (projection_eq_iff hq h).mpr (equal_totals hn hU).symm

theorem matched_error (hq : 6 < q) (h : equilibrium q m M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ {u v U V : Gas}, dist u M < r → dist v M < r →
      Matches q u U → Matches q v V →
      ‖U - V - projection hq m M (u-v)‖ ≤ C * (dist u M + dist v M) * dist u v := by
  have hm := equilibrium_moments h
  let f := fun g => tilt m (totals q g)
  have h0 : f M = 0 := tilt_zero hm
  have hf : ContDiffAt ℝ 1 f M := (tilt_smooth hm).comp M (totals_smooth hq).contDiffAt
  obtain ⟨k,t,ht,hk⟩ := hf.exists_lipschitzOnWith
  have hsmall : ∀ᶠ u in 𝓝 M, u ∈ t ∧ ‖f u‖ < radius m / 2 :=
    (eventually_mem_set.mpr ht).and (hf.continuousAt.norm.eventually
      (gt_mem_nhds (by
        change ‖f M‖ < radius m / 2
        rw [h0, norm_zero]
        exact half_pos (radius_pos m))))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  obtain ⟨B,hB,hval⟩ := tilt_error hq m
  let R := ContinuousLinearMap.id ℝ Gas - projection hq m M
  let C := ‖R‖ * B * (k : ℝ)^2
  refine ⟨r,C+1,hr,by unfold C; positivity,?_⟩
  intro u v U V hu hv hU hV
  have hproj : projection hq m M (U-V) = projection hq m M (u-v) := by
    rw [map_sub,map_sub,projection_match hq h hU,projection_match hq h hV]
  obtain ⟨n,hn,hN⟩ := hU
  obtain ⟨p,hp,hP⟩ := hV
  obtain ⟨hu',h₁⟩ := hball u hu
  obtain ⟨hv',h₂⟩ := hball v hv
  have D : ‖U - V - tangent hq m (f u - f v)‖ ≤
      B * (‖f u‖ + ‖f v‖) * ‖f u - f v‖ :=
    hval (tilt_of_match m hn hN) (tilt_of_match m hp hP) h₁.le h₂.le
  have he : R (U - V - tangent hq m (f u - f v)) = U - V - projection hq m M (u-v) := by
    rw [map_sub]
    change U - V - projection hq m M (U-V) -
      (tangent hq m (f u - f v) - projection hq m M (tangent hq m (f u - f v))) = _
    rw [hproj,projection_fixed hq h,sub_self,sub_zero]
  have hfm (w : Gas) (hw : w ∈ t) : ‖f w‖ ≤ (k : ℝ) * dist w M := by
    simpa only [h0,dist_zero_right] using hk.dist_le_mul w hw M (mem_of_mem_nhds ht)
  have huv := hk.dist_le_mul u hu' v hv'
  rw [dist_eq_norm] at huv
  have hfuv := mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add (hfm u hu') (hfm v hv')) hB.le) huv (norm_nonneg _) (by positivity)
  rw [← he]
  apply (R.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left (D.trans hfuv) (norm_nonneg R)).trans
  unfold C
  linarith only [mul_nonneg (add_nonneg (dist_nonneg (x := u) (y := M))
    (dist_nonneg (x := v) (y := M))) (dist_nonneg (x := u) (y := v))]

/-- Any local selection of actual matches has the same strict derivative. -/
theorem matched_derivative (hq : 6 < q) (h : equilibrium q m M) {J : Gas → Gas}
    (hJ : ∀ᶠ u in 𝓝 M, Matches q u (J u)) :
    HasStrictFDerivAt J (projection hq m M) M := by
  have hm := equilibrium_moments h
  obtain ⟨G,_,hg,hn⟩ := chart hq h
  have hg' : HasStrictFDerivAt G (tangent hq m) (tilt m (momentMap hq M)) := by
    rw [momentMap_apply, tilt_zero hm]
    exact hg
  have ht := tilt_smooth hm
  have hd := ht.hasStrictFDerivAt (ht.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  rw [← momentMap_apply hq] at hd
  have hcomp := hd.comp M (momentMap hq).hasStrictFDerivAt
  have hn' : ∀ᶠ x in 𝓝 (tilt m (momentMap hq M)), IsTilt q m x (G x) := by
    rw [momentMap_apply, tilt_zero hm]
    exact hn
  have near : ∀ᶠ u in 𝓝 M, IsTilt q m (tilt m (momentMap hq u)) (G (tilt m (momentMap hq u))) :=
    hcomp.hasFDerivAt.continuousAt.eventually hn'
  have H := hg'.comp M hcomp
  rw [momentMap_apply] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hJ,near] with u hu hx
  obtain ⟨n,hn',he⟩ := hu
  rw [momentMap_apply] at hx ⊢
  exact tilt_unique hx (tilt_of_match m hn' he)

/-- A restriction of the local matching map, with its first-order data
and a quantitative two-point remainder on the same ball. -/
structure LocalMap (hq : 6 < q) (m : Maxwell) (M : Gas) (J : Gas → Gas)
    (r C : ℝ) (K : ℝ≥0) : Prop where
  radius_pos : 0 < r
  constant_pos : 0 < C
  center : J M = M
  lip : LipschitzOnWith K J (Metric.ball M r)
  spec : ∀ u ∈ Metric.ball M r, ∀ U, J u = U ↔ Matches q u U
  derivative : HasStrictFDerivAt J (projection hq m M) M
  error : ∀ u ∈ Metric.ball M r, ∀ v ∈ Metric.ball M r,
    ‖J u - J v - projection hq m M (u-v)‖ ≤ C * (dist u M + dist v M) * dist u v

theorem upgrade (hq : 6 < q) (h : equilibrium q m M)
    {J : Gas → Gas} {d : ℝ} {K : ℝ≥0} (hd : 0 < d) (h0 : J M = M)
    (hl : LipschitzOnWith K J (Metric.ball M d))
    (hs : ∀ u ∈ Metric.ball M d, ∀ U, J u = U ↔ Matches q u U) :
    ∃ r C, r ≤ d ∧ LocalMap hq m M J r C K := by
  have hj (u : Gas) (hu : u ∈ Metric.ball M d) : Matches q u (J u) := (hs u hu _).mp rfl
  obtain ⟨r,C,hr,hC,he⟩ := matched_error hq h
  have hsub : Metric.ball M (min d r) ⊆ Metric.ball M d :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsub' : Metric.ball M (min d r) ⊆ Metric.ball M r :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hnear : ∀ᶠ u in 𝓝 M, Matches q u (J u) := by
    filter_upwards [Metric.ball_mem_nhds M hd] with u hu using hj u hu
  exact ⟨min d r,C,min_le_left _ _, lt_min hd hr,hC,h0,hl.mono hsub,
    fun u hu => hs u (hsub hu),
    matched_derivative hq h hnear,
    fun u hu v hv => he (hsub' hu) (hsub' hv) (hj u (hsub hu)) (hj v (hsub hv))⟩

/-- The estimate for the J supplied by MatchedMaxwell.local_map. -/
theorem local_map_of_companion (hq : 6 < q) (h : equilibrium q m M)
    (relax : Proposition14 q M) : ∃ J r C K, LocalMap hq m M J r C K := by
  obtain ⟨d,K,J,hd,h0,hl,hs⟩ := MatchedMaxwell.local_map hq h relax
  obtain ⟨r,C,_,H⟩ := upgrade hq h hd h0 hl hs
  exact ⟨J,r,C,K,H⟩

/-- Direct Gaussian integration supplies the center identity, so the
analytic result needs no companion proposition. -/
theorem local_map (hq : 6 < q) (h : equilibrium q m M) :
    ∃ J r C K, LocalMap hq m M J r C K := by
  obtain ⟨d,K,J,hd,h0,hl,hs⟩ := local_map_of_match hq (equilibrium_moments h) h
  obtain ⟨r,C,_,H⟩ := upgrade hq h hd h0 hl hs
  exact ⟨J,r,C,K,H⟩

/-- The one-point identity and estimate for this particular J. -/
theorem LocalMap.residual {hq : 6 < q} {J : Gas → Gas} {r C : ℝ} {K : ℝ≥0}
    (L : LocalMap hq m M J r C K) (h : equilibrium q m M)
    {ξ : Gas} (ht : ξ ∈ (tangent hq m).range) (hξ : ‖ξ‖ < r) :
    Matches q (M+ξ) (J (M+ξ)) ∧ projection hq m M (J (M+ξ) - M) = ξ ∧
      ‖J (M+ξ) - M - ξ‖ ≤ C * ‖ξ‖^2 := by
  have hd : dist (M+ξ) M = ‖ξ‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hb : M+ξ ∈ Metric.ball M r := Metric.mem_ball.mpr (hd.trans_lt hξ)
  have hu := (L.spec _ hb _).mp rfl
  have he : projection hq m M ξ = ξ := by
    obtain ⟨x,rfl⟩ := ht
    exact projection_fixed hq h x
  refine ⟨hu,?_,?_⟩
  · rw [map_sub,projection_match hq h hu,map_add,he,add_sub_cancel_left]
  · have H := L.error _ hb M (Metric.mem_ball_self L.radius_pos)
    rw [L.center,add_sub_cancel_left,he,hd,dist_self,add_zero,mul_assoc,← sq] at H
    exact H

/-- Remark 2.8, in the intrinsic tangent subspace of the weighted Gas.
The unique matched state is stationary, has exactly the given conserved
component, and has a quadratically small complementary component. -/
theorem quadratic_residual (hq : 6 < q) (h : equilibrium q m M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ ξ ∈ (tangent hq m).range, ‖ξ‖ < r →
        ∃! U : Gas, Matches q (M+ξ) U ∧ solution q (fun _ => U) ∧
          projection hq m M (U-M) = ξ ∧
          ‖(ContinuousLinearMap.id ℝ Gas - projection hq m M) (U-M)‖ ≤ C * ‖ξ‖^2 := by
  obtain ⟨J,r,C,K,L⟩ := local_map hq h
  refine ⟨r,C,L.radius_pos,L.constant_pos,?_⟩
  intro ξ ht hξ
  obtain ⟨hu,he,hr⟩ := L.residual h ht hξ
  refine ⟨J (M+ξ),⟨hu,?_,he,?_⟩,?_⟩
  · obtain ⟨n,_,hn⟩ := hu
    exact stationary hn
  · change ‖J (M+ξ) - M - projection hq m M (J (M+ξ) - M)‖ ≤ _
    rwa [he]
  · intro V hv
    have hb : M+ξ ∈ Metric.ball M r := by
      rwa [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact ((L.spec _ hb V).mpr hv.1).symm

end ExactFluid.MaxwellResidual
end
