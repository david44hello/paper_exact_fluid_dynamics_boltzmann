-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Remark 2.8, strict derivative and quadratic residual for the matched Maxwellian.
module
public import ExactFluid.MaxwellResidualEstimate
public import ExactFluid.MaxwellResidualFormula

@[expose] public section
noncomputable section
namespace ExactFluid.MaxwellResidual
open MeasureTheory Set Filter Topology MatchedMaxwell
open scoped RealInnerProductSpace ENNReal NNReal

variable {q : ℝ} {m : Maxwell} {M : Gas}

/-! # Remark 2.8 in slow coordinates

The analytic statement `quadratic_residual` uses just q > 6 and equilibrium.
`matched_derivative` and `projection_density` identify the derivative on Gas.
`five_dimensional` uses total moments as Euclidean coordinates, while
`conserved_projection` identifies the same projection in any conserved
splitting from MaxwellOnly. The graph statements assume a FluidGraph. -/

section Coordinates

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {c : Thermal.Coefficients E}

/-- The realizations used by MaxwellOnly take values in precisely the
class of Gaussian polynomials on which the derivative is the identity. -/
theorem realized_mem (hq : 6 < q) (hr : c.realizes m q i) (x : E) :
    i x ∈ (tangent hq m).range := by
  refine ⟨(c.a x,c.b x,c.d x),?_⟩
  change tangent hq m (c.a x,c.b x,c.d x) = i x
  apply Lp.ext
  filter_upwards [tangent_density hq m (c.a x,c.b x,c.d x),hr x] with z hz hi
  rw [Thermal.gas_weight (q := q) (tangent hq m _),Thermal.gas_weight (q := q) (i x),hz,hi]
  rfl

theorem realized_fixed (hq : 6 < q) (h : equilibrium q m M) (hr : c.realizes m q i) (x : E) :
    projection hq m M (i x) = i x := by
  obtain ⟨y,hy⟩ := realized_mem hq hr x
  rw [← hy]
  exact projection_fixed hq h y

/-- In a conserved splitting, the abstract slow projection agrees with
the derivative of the match. The hypothesis on the fast kernel is
exactly the conservation property used here. -/
theorem conserved_projection (hq : 6 < q) (h : equilibrium q m M) (hr : c.realizes m q i)
    (hi : ∀ x, P (i x) = x) (hf : ∀ g, P g = 0 → totals q g = 0) :
    i.comp P = projection hq m M := by
  apply ContinuousLinearMap.ext
  intro g
  have hz : P (g - i (P g)) = 0 := by rw [map_sub,hi,sub_self]
  have he := hf _ hz
  rw [← momentMap_apply hq,map_sub,sub_eq_zero,momentMap_apply,momentMap_apply] at he
  exact (realized_fixed hq h hr (P g)).symm.trans ((projection_eq_iff hq h).mpr he.symm)

variable {hq : 6 < q} {J : Gas → Gas} {r C : ℝ} {K : ℝ≥0}

/-- The matched family is itself a strict chart with derivative i at zero. -/
theorem LocalMap.slow_derivative (L : LocalMap hq m M J r C K)
    (h : equilibrium q m M) (hr : c.realizes m q i) :
    HasStrictFDerivAt (fun x => J (M + i x)) i 0 := by
  have hd : HasStrictFDerivAt J (projection hq m M) (M + i 0) := by
    simpa using L.derivative
  have he : (projection hq m M).comp i = i :=
    ContinuousLinearMap.ext fun x => realized_fixed hq h hr x
  have hc := hd.comp 0 (i.hasStrictFDerivAt.const_add M)
  rwa [he] at hc

/-- In arbitrary slow coordinates the constant acquires the squared
operator norm of the embedding. -/
theorem LocalMap.slow_residual (L : LocalMap hq m M J r C K)
    (h : equilibrium q m M) (hr : c.realizes m q i) :
    ∀ᶠ x in 𝓝 (0 : E), Matches q (M + i x) (J (M + i x)) ∧
      projection hq m M (J (M + i x) - M) = i x ∧
      ‖J (M + i x) - M - i x‖ ≤ C * ‖i‖^2 * ‖x‖^2 := by
  have hs : ∀ᶠ x in 𝓝 (0 : E), ‖i x‖ < r :=
    i.continuous.continuousAt.norm.eventually
      (gt_mem_nhds (by simpa using L.radius_pos))
  filter_upwards [hs] with x hx
  obtain ⟨hu,hp,he⟩ := L.residual h (realized_mem hq hr x) hx
  refine ⟨hu,hp,he.trans ?_⟩
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (i.le_opNorm _) 2)
    L.constant_pos.le

/-- The two conclusions of Remark 2.8 with the original coordinate
projection P and the original slow norm. No graph is required. -/
theorem LocalMap.conserved (L : LocalMap hq m M J r C K)
    (h : equilibrium q m M) (hr : c.realizes m q i)
    (hi : ∀ x, P (i x) = x) (hf : ∀ g, P g = 0 → totals q g = 0) :
    ∀ᶠ x in 𝓝 (0 : E), Matches q (M + i x) (J (M + i x)) ∧
      P (J (M + i x) - M) = x ∧
      ‖(ContinuousLinearMap.id ℝ Gas - i.comp P) (J (M + i x) - M)‖ ≤ C * ‖i‖^2 * ‖x‖^2 := by
  filter_upwards [L.slow_residual h hr] with x hx
  obtain ⟨hu,he,hb⟩ := hx
  rw [← conserved_projection hq h hr hi hf,ContinuousLinearMap.comp_apply] at he
  refine ⟨hu,(Function.LeftInverse.injective hi) he,?_⟩
  change ‖J (M + i x) - M - i (P (J (M + i x) - M))‖ ≤ _
  rwa [he]

/-- MaxwellOnly already puts a Maxwellian over each sufficiently small
slow point. When fast vectors have vanishing totals, this is exactly the
matched Maxwellian, and the section has a quadratic bound. -/
theorem LocalMap.graph [FiniteDimensional ℝ E] {δ γ : ℝ} {A : Box → E →ₗᵢ[ℝ] E}
    {s : E → Gas} (L : LocalMap hq m M J r C K)
    (h : equilibrium q m M) (hr : c.realizes m q i)
    (hg : FluidGraph q M i P δ γ A s) (hi : ∀ x, P (i x) = x)
    (hf : ∀ g, P g = 0 → totals q g = 0) :
    ∃ d > (0:ℝ), d ≤ δ ∧ ∀ x : E, ‖x‖ < d →
      J (M + i x) = M + i x + s x ∧ P (J (M + i x) - M) = x ∧
      Matches q (M + i x) (M + i x + s x) ∧ ‖s x‖ ≤ C * ‖i‖^2 * ‖x‖^2 := by
  obtain ⟨d,hd,hδ,he⟩ := Thermal.maxwellians_only c hq h hr hg hi
  obtain ⟨a,ha,hs⟩ := Metric.eventually_nhds_iff_ball.mp (L.slow_residual h hr)
  refine ⟨min d a,lt_min hd ha,(min_le_left _ _).trans hδ,?_⟩
  intro x hx
  have b (t : ℝ) (ht : min d a ≤ t) : x ∈ Metric.ball (0:E) t := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hx.trans_le ht
  obtain ⟨n,hn⟩ := he _ ⟨x,b d (min_le_left _ _),rfl⟩
  obtain ⟨hJ,_,hbound⟩ := hs x (b a (min_le_right _ _))
  have htot : totals q (M + i x + s x) = totals q (M + i x) := by
    rw [← momentMap_apply hq, map_add, momentMap_apply, momentMap_apply, hf _ (hg.fast x), add_zero]
  have heq : J (M + i x) = M + i x + s x := by
    obtain ⟨p,hp,hU⟩ := hJ
    have hV := tilt_of_match m (equilibrium_moments hn) hn
    rw [htot] at hV
    exact tilt_unique (tilt_of_match m hp hU) hV
  rw [heq,add_assoc,add_sub_cancel_left,add_sub_cancel_left] at hbound
  exact ⟨heq,heq.symm ▸ Manifold.coordinate M hi hg.fast x,heq ▸ hJ,hbound⟩

end Coordinates

/-! The concrete choice of slow coordinates requires no realization or
projection hypothesis. Coordinates are the five uncentered total moments
with their Euclidean norm. -/

abbrev Five := EuclideanSpace ℝ (Fin 5)

def coordinates : Five ≃L[ℝ] Vec :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)

def slow (hq : 6 < q) : Gas →L[ℝ] Five :=
  coordinates.symm.toContinuousLinearMap.comp (momentMap hq)

def coeff (q : ℝ) (m : Maxwell) (M : Gas) : Five →L[ℝ] Params :=
  (fderiv ℝ (tilt m) (totals q M)).comp coordinates.toContinuousLinearMap

def embedding (hq : 6 < q) (m : Maxwell) (M : Gas) : Five →L[ℝ] Gas :=
  (tangent hq m).comp (coeff q m M)

def coefficients (q : ℝ) (m : Maxwell) (M : Gas) : Thermal.Coefficients Five where
  a := (ContinuousLinearMap.fst ℝ ℝ (Velocity × ℝ)).comp (coeff q m M)
  b := (ContinuousLinearMap.fst ℝ Velocity ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Velocity × ℝ)).comp (coeff q m M))
  d := (ContinuousLinearMap.snd ℝ Velocity ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Velocity × ℝ)).comp (coeff q m M))

theorem embedding_realized (hq : 6 < q) (m : Maxwell) (M : Gas) :
    (coefficients q m M).realizes m q (embedding hq m M) :=
  fun x => tangent_density hq m (coeff q m M x)

theorem slow_embedding (hq : 6 < q) (h : equilibrium q m M) (x : Five) :
    slow hq (embedding hq m M x) = x := by
  have he : momentMap hq (embedding hq m M x) = coordinates x :=
    DFunLike.congr_fun (moment_derivative hq h) (coordinates x)
  change coordinates.symm (momentMap hq (embedding hq m M x)) = x
  rw [he,coordinates.symm_apply_apply]

theorem embedding_slow (hq : 6 < q) (m : Maxwell) (M g : Gas) :
    embedding hq m M (slow hq g) = projection hq m M g := by
  change tangent hq m (fderiv ℝ (tilt m) (totals q M)
    (coordinates (coordinates.symm (momentMap hq g)))) = _
  rw [coordinates.apply_symm_apply]
  rfl

theorem fast_totals (hq : 6 < q) (g : Gas) (hg : slow hq g = 0) : totals q g = 0 := by
  rw [← momentMap_apply hq]
  apply coordinates.symm.injective
  rw [map_zero]
  exact hg

/-- The matched chart in the five Euclidean coordinates, with its
strict derivative, exact slow coordinate and quadratic fast estimate. -/
theorem five_dimensional (hq : 6 < q) (h : equilibrium q m M) :
    ∃ (F : Five → Gas) (d C : ℝ), 0 < d ∧ 0 < C ∧ F 0 = M ∧
      HasStrictFDerivAt F (embedding hq m M) 0 ∧
      ∀ x : Five, ‖x‖ < d → Matches q (M + embedding hq m M x) (F x) ∧
        slow hq (F x - M) = x ∧ ‖F x - M - embedding hq m M x‖ ≤ C * ‖x‖^2 := by
  obtain ⟨J,r,C,K,L⟩ := local_map hq h
  have hr := embedding_realized hq m M
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff_ball.mp (L.slow_residual h hr)
  have hC := L.constant_pos
  refine ⟨fun x => J (M + embedding hq m M x),d,C * ‖embedding hq m M‖^2 + 1,
    hd,by positivity,by simpa using L.center,L.slow_derivative h hr,?_⟩
  intro x hx
  obtain ⟨hu,hp,he⟩ := hs x (by rwa [Metric.mem_ball, dist_zero_right])
  refine ⟨hu,?_,he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg _))⟩
  rw [← embedding_slow] at hp
  exact (Function.LeftInverse.injective (slow_embedding hq h)) hp

/-- The conclusion for any FluidGraph with these conserved coordinates.
Only the original graph hypothesis and equilibrium are needed. -/
theorem matched_graph (hq : 6 < q) (h : equilibrium q m M)
    {δ γ : ℝ} {A : Box → Five →ₗᵢ[ℝ] Five} {s : Five → Gas}
    (hg : FluidGraph q M (embedding hq m M) (slow hq) δ γ A s) :
    ∃ d C : ℝ, 0 < d ∧ d ≤ δ ∧ 0 < C ∧ ∀ x : Five, ‖x‖ < d →
      Matches q (M + embedding hq m M x) (M + embedding hq m M x + s x) ∧
      ‖s x‖ ≤ C * ‖x‖^2 := by
  obtain ⟨J,r,C,K,L⟩ := local_map hq h
  obtain ⟨d,hd,hδ,hs⟩ := L.graph h (embedding_realized hq m M) hg (slow_embedding hq h)
    (fast_totals hq)
  have hC := L.constant_pos
  refine ⟨d,C * ‖embedding hq m M‖^2 + 1,hd,hδ,by positivity,?_⟩
  intro x hx
  obtain ⟨_,_,hu,he⟩ := hs x hx
  exact ⟨hu,he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg _))⟩

end ExactFluid.MaxwellResidual
end
