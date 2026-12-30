-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MaxwellResidualTangent

@[expose] public section
noncomputable section
namespace ExactFluid.MaxwellResidual
open MeasureTheory Set Filter Topology MatchedMaxwell
open scoped RealInnerProductSpace ENNReal NNReal

variable {q : ℝ} {m : Maxwell} {M : Gas}

/-- The full five-parameter exponential family through M. -/
theorem chart (hq : 6 < q) (h : equilibrium q m M) :
    ∃ G : Params → Gas, G 0 = M ∧ HasStrictFDerivAt G (tangent hq m) 0 ∧
      ∀ᶠ x in 𝓝 0, IsTilt q m x (G x) := by
  have ht := m.temp_pos
  have H (x : Params) : ∃ U : Gas,
      x.2.2 < 1/(2*m.temperature) → IsTilt q m x U := by
    by_cases hx : x.2.2 < 1/(2*m.temperature)
    · obtain ⟨T,ρ,hT,hρ,u,he⟩ := QuadraticShift.recenter m.temperature m.mass
        m.mean x.1 x.2.1 x.2.2 ht m.mass_pos hx
      let n : Maxwell := ⟨ρ,u,T,hρ,hT⟩
      obtain ⟨U,hU,_⟩ := maxwell_realization n (q := q) (by linarith)
      exact ⟨U,fun _ => hU.mono fun z hz => hz.trans (he z.2).symm⟩
    · exact ⟨M,fun hy => (hx hy).elim⟩
  choose G hG using H
  have near : ∀ᶠ x in 𝓝 (0 : Params), IsTilt q m x (G x) := by
    have hs : ∀ᶠ x in 𝓝 (0 : Params), x.2.2 < 1/(2*m.temperature) :=
      continuous_snd.snd.continuousAt.eventually
        (gt_mem_nhds (by simp; positivity))
    exact hs.mono hG
  refine ⟨G, tilt_unique near.self_of_nhds ?_, ?_, near⟩
  · simpa [IsTilt,evaluate,equilibrium] using h
  obtain ⟨r,hr,Hr⟩ := Metric.eventually_nhds_iff_ball.mp near
  obtain ⟨B,hB,herr⟩ := tilt_error hq m
  have Hs (x : Params) (hx : ‖x‖ ≤ min (r/2) (radius m / 2)) : IsTilt q m x (G x) :=
    Hr x (by rw [Metric.mem_ball,dist_zero_right]
             exact (hx.trans (min_le_left _ _)).trans_lt (half_lt_self hr))
  apply StrictLimit.strict G _ B (min (r/2) (radius m / 2)) hB
    (lt_min (half_pos hr) (half_pos (radius_pos m)))
  intro x y hx hy
  exact herr (Hs x hx) (Hs y hy) (hx.trans (min_le_right _ _)) (hy.trans (min_le_right _ _))

private theorem all_totals (hq : 6 < q) (h : equilibrium q m M) :
    ∀ᶠ p in 𝓝 (totals q M), ∃ U : Gas, totals q U = p ∧ IsTilt q m (tilt m p) U := by
  have hm := equilibrium_moments h
  have hρ : ∀ᶠ p in 𝓝 (totals q M), 0 < p 0 :=
    (continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (by change 0 < totals q M 0; rw [mass_eq hm]; exact m.mass_pos))
  have ht : ∀ᶠ p in 𝓝 (totals q M), 0 < temp p :=
    (primitive_smooth hm).2.continuousAt.eventually
      (lt_mem_nhds (by rw [temp_eq hm]; exact m.temp_pos))
  filter_upwards [hρ,ht] with p hp hT
  let n : Maxwell := ⟨p 0,mean p,temp p,hp,hT⟩
  obtain ⟨U,hU,_⟩ := maxwell_realization n (q := q) (by linarith)
  have hu := equilibrium_moments hU
  have he : totals q U = p := by
    have hvel (j : Fin 3) : n.mass * n.mean j = p j.succ.castSucc :=
      mul_div_cancel₀ _ hp.ne'
    funext j
    fin_cases j
    · exact mass_eq hu
    · exact (hu.2.1 0).trans (hvel 0)
    · exact (hu.2.1 1).trans (hvel 1)
    · exact (hu.2.1 2).trans (hvel 2)
    · refine hu.2.2.trans ?_
      change p 0 * (‖mean p‖^2 + 3*temp p) = p 4
      unfold temp
      field_simp
      ring
  exact ⟨U,he,he ▸ tilt_of_match m hu hU⟩

/-- Differentiating the exact moment identity gives a right inverse to
the moment matrix on the Gaussian tangent. -/
theorem moment_derivative (hq : 6 < q) (h : equilibrium q m M) :
    ((momentMap hq).comp (tangent hq m)).comp (fderiv ℝ (tilt m) (totals q M)) =
      ContinuousLinearMap.id ℝ Vec := by
  have hm := equilibrium_moments h
  obtain ⟨G,_,hG,hnear⟩ := chart hq h
  have hd := ((tilt_smooth hm).differentiableAt one_ne_zero).hasFDerivAt
  have he : (fun p => momentMap hq (G (tilt m p))) =ᶠ[𝓝 (totals q M)] id := by
    have hn : ∀ᶠ p in 𝓝 (totals q M), IsTilt q m (tilt m p) (G (tilt m p)) :=
      hd.continuousAt.eventually (by rw [tilt_zero hm]; exact hnear)
    filter_upwards [all_totals hq h,hn] with p hp hx
    obtain ⟨U,hu,hU⟩ := hp
    rw [momentMap_apply, tilt_unique hx hU, hu, id_eq]
  have hg : HasFDerivAt G (tangent hq m) (tilt m (totals q M)) := by
    rw [tilt_zero hm]
    exact hG.hasFDerivAt
  have H := ((momentMap hq).hasFDerivAt.comp _ hg).comp _ hd
  exact (H.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id _)

theorem params_dim : Module.finrank ℝ Params = 5 := by
  simp [Params, Velocity, Module.finrank_prod]

theorem moment_bijective (hq : 6 < q) (h : equilibrium q m M) :
    Function.Bijective ((momentMap hq).comp (tangent hq m)) := by
  have hs : Function.Surjective ((momentMap hq).comp (tangent hq m)) := by
    intro p
    exact ⟨_, DFunLike.congr_fun (moment_derivative hq h) p⟩
  have hd : Module.finrank ℝ Params = Module.finrank ℝ Vec := by
    rw [params_dim, Module.finrank_pi, Fintype.card_fin]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := ((momentMap hq).comp (tangent hq m)).toLinearMap)).mpr hs, hs⟩

/-- The conserved projection. First take moments, then apply the
differential of the logarithmic coefficients and the Gaussian tangent. -/
def projection (hq : 6 < q) (m : Maxwell) (M : Gas) : Gas →L[ℝ] Gas :=
  (tangent hq m).comp ((fderiv ℝ (tilt m) (totals q M)).comp (momentMap hq))

theorem projection_moments (hq : 6 < q) (h : equilibrium q m M) (g : Gas) :
    momentMap hq (projection hq m M g) = momentMap hq g :=
  DFunLike.congr_fun (moment_derivative hq h) (momentMap hq g)

theorem projection_fixed (hq : 6 < q) (h : equilibrium q m M) (x : Params) :
    projection hq m M (tangent hq m x) = tangent hq m x := by
  apply congrArg (tangent hq m)
  apply (moment_bijective hq h).injective
  exact projection_moments hq h _

theorem projection_idempotent (hq : 6 < q) (h : equilibrium q m M) (g : Gas) :
    projection hq m M (projection hq m M g) = projection hq m M g :=
  projection_fixed hq h _

theorem projection_eq_iff (hq : 6 < q) (h : equilibrium q m M) {u v : Gas} :
    projection hq m M u = projection hq m M v ↔ totals q u = totals q v := by
  rw [← momentMap_apply hq, ← momentMap_apply hq]
  constructor
  · intro he
    rw [← projection_moments hq h u, he, projection_moments hq h]
  · intro he
    simp only [projection, ContinuousLinearMap.comp_apply, he]

theorem tangent_injective (hq : 6 < q) (h : equilibrium q m M) :
    Function.Injective (tangent hq m) :=
  fun _ _ he => (moment_bijective hq h).injective (congrArg (momentMap hq) he)

theorem projection_range (hq : 6 < q) (h : equilibrium q m M) :
    (projection hq m M).range = (tangent hq m).range := by
  ext g
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,projection_fixed hq h x⟩

theorem projection_rank (hq : 6 < q) (h : equilibrium q m M) :
    Module.finrank ℝ (projection hq m M).range = 5 := by
  rw [projection_range hq h]
  exact (LinearMap.finrank_range_of_inj (f := (tangent hq m).toLinearMap)
    (tangent_injective hq h)).trans params_dim

end ExactFluid.MaxwellResidual
end
