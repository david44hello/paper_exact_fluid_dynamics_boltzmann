-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.SpectralCore

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

open ExactFluid.Spectrum
open scoped InnerProductSpace ComplexConjugate

theorem weight_pos (z : Phase) : 0 < weight z := by unfold weight; positivity

open MeasureTheory.Measure in
theorem weight_sq : Integrable (fun z : Phase => weight z ^ 2) := by
  have hv : Integrable (fun v : Velocity => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    norm_num [Velocity]
  have hh := hv.comp_snd (volume : Measure Box)
  have he (z : Phase) : (1 + ‖z.2‖ ^ 2) ^ (-(4:ℝ) / 2) = weight z ^ 2 := by
    rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (show 0 ≤ 1 + ‖z.2‖ ^ 2 by positivity),
      Real.rpow_natCast, weight, one_div, inv_pow]
  exact hh.congr (Eventually.of_forall he)

def Xball (r : ℝ) : Set Space := {x | ∀ᵐ z : Phase, ‖x z‖ ≤ r*weight z}

theorem Xball_closed (r : ℝ) : IsClosed (Xball r) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  obtain ⟨n,_,hn⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  have hall : ∀ᵐ z : Phase, ∀ k, ‖x (n k) z‖ ≤ r*weight z := ae_all_iff.mpr fun k => hx _
  filter_upwards [hall,hn] with z hz hz'
  exact le_of_tendsto hz'.norm (Eventually.of_forall hz)

theorem Xball_add {r s : ℝ} {x y : Space} (hx : x ∈ Xball r) (hy : y ∈ Xball s) :
    x+y ∈ Xball (r+s) := by
  unfold Xball at *
  filter_upwards [hx,hy,Lp.coeFn_add x y] with z hz hz' he
  rw [he,Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hz hz')

theorem Xball_scale {r : ℝ} {x : Space} (a : ℝ) (hx : x ∈ Xball r) :
    a • x ∈ Xball (|a| * r) := by
  unfold Xball at *
  filter_upwards [hx,Lp.coeFn_smul a x] with z hz he
  rw [he,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

def kineticX : Balls Space where
  ball := Xball
  zero := by
    intro r hr
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Phase)] with z hz
    rw [hz,Pi.zero_apply,norm_zero]
    exact mul_nonneg hr (weight_pos z).le
  mono := by
    intro r s hrs x hx
    filter_upwards [show ∀ᵐ z, ‖x z‖ ≤ r*weight z from hx] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right hrs (weight_pos z).le)
  add := Xball_add
  scale := Xball_scale
  closed := Xball_closed
  convex := by
    intro r x hx y hy a b ha hb he
    have h := Xball_add (Xball_scale a hx) (Xball_scale b hy)
    rwa [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, he, one_mul] at h

theorem sq_integrable (x : Space) : Integrable fun z => ‖x z‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)

theorem norm_sq (x : Space) : ‖x‖ ^ 2 = ∫ z, ‖x z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  have hi := L2.inner_def (𝕜:=ℂ) x x
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hi
  simpa only [Complex.ofReal_pow] using hi

theorem embedding : ∃ J ≥ (0:ℝ), ∀ r ≥ 0, ∀ x ∈ kineticX.ball r, ‖x‖ ≤ J*r := by
  let I := ∫ z : Phase, weight z ^ 2
  have hi : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  refine ⟨√I,Real.sqrt_nonneg _,?_⟩
  intro r hr x hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hi,norm_sq,mul_comm I,← integral_const_mul]
  exact integral_mono_ae (sq_integrable x) (weight_sq.const_mul _)
    (Filter.Eventually.mono (show ∀ᵐ z, ‖x z‖ ≤ r*weight z from hx) fun z hz => by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2)

theorem Xball_iff (m : Maxwell) (x : Space) (r : ℝ) :
    x ∈ kineticX.ball r ↔ ∀ᵐ z : Phase,
      (1 + ‖z.2‖^2) / √(m.value z.2) * ‖actual m x z‖ ≤ r := by
  change (∀ᵐ z, ‖x z‖ ≤ r*weight z) ↔ _
  apply eventually_congr
  filter_upwards with z
  have hp := Real.sqrt_pos.mpr (m.value_pos z.2)
  rw [actual, norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,weight,
    ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_assoc,div_mul_cancel₀ _ hp.ne',
    mul_comm]

section Compact

variable {n : ℕ} {B : ℝ} {T : Space →L[ℂ] Space}

private theorem comb_bound (hT : ∀ x, T x ∈ kineticX.ball (B*‖x‖)) (v : Fin n → Space) :
    ∀ᵐ z : Phase, ∀ c : Fin n → ℂ,
      ‖∑ i, c i * T (v i) z‖ ≤ B * ‖∑ i, c i • v i‖ * weight z := by
  let P := fun (z : Phase) (c : Fin n → ℂ) =>
    ‖∑ i, c i * T (v i) z‖ ≤ B * ‖∑ i, c i • v i‖ * weight z
  have h (c : Fin n → ℂ) : ∀ᵐ z : Phase, P z c := by
    have hs : ⇑(T (∑ i, c i • v i)) =ᵐ[volume] fun z => ∑ i, c i * T (v i) z := by
      simp only [map_sum,map_smul]
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (T (v i)))] with z hz
      simp only [Finset.sum_apply, hz, Pi.smul_apply, smul_eq_mul]
    have hb : ∀ᵐ z : Phase, ‖T (∑ i, c i • v i) z‖ ≤ B * ‖∑ i, c i • v i‖ * weight z :=
      hT _
    filter_upwards [hs,hb] with z he hz
    rw [he] at hz
    exact hz
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℂ)
  filter_upwards [show ∀ᵐ z : Phase, ∀ c ∈ D, P z c from
    (ae_ball_iff hD).mpr fun c _ => h c] with z hz
  have hc : IsClosed {c | P z c} := by
    unfold P
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact fun c => closure_minimal (show D ⊆ {c | P z c} from fun u hu => hz u hu) hc (hd c)

private theorem conj_mul_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← RCLike.inner_apply',inner_self_eq_norm_sq_to_K]
  simp

private theorem trace_pointwise (hT : ∀ x, T x ∈ kineticX.ball (B*‖x‖))
    {v : Fin n → Space} (hv : Orthonormal ℂ v) :
    ∀ᵐ z : Phase, (∑ i, ‖T (v i) z‖ ^ 2) ≤ B^2 * weight z ^ 2 := by
  filter_upwards [comb_bound hT v] with z hz
  let c := fun i => conj (T (v i) z)
  let x := ∑ i, c i • v i
  have h₁ : ‖x‖ ^ 2 = ∑ i, ‖T (v i) z‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hi : inner ℂ x x = _ := hv.inner_sum c c Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at hi
    simp only [conj_mul_sq, c, Complex.norm_conj] at hi
    simpa using hi
  have h₂ : ‖x‖^2 ≤ B*‖x‖*weight z := by
    have hl : (∑ i, c i * T (v i) z) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [h₁,Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => conj_mul_sq _
    have he := hz c
    rw [hl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at he
    exact he
  rw [← h₁]
  rcases (norm_nonneg x).eq_or_lt with he|he
  · rw [← he,zero_pow (by norm_num : (2:ℕ) ≠ 0)]; positivity
  have hb : ‖x‖ ≤ B*weight z := by
    apply le_of_mul_le_mul_right _ he
    linarith only [h₂]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Uniform finite trace bound. The exceptional null set is removed first
for a countable dense family of coefficients in each finite dimensional span. -/
theorem trace_le (hT : ∀ x, T x ∈ kineticX.ball (B*‖x‖))
    {v : Fin n → Space} (hv : Orthonormal ℂ v) :
    ∑ i, ‖T (v i)‖ ^ 2 ≤ B^2 * ∫ z : Phase, weight z ^ 2 := by
  simp_rw [norm_sq]
  rw [← integral_finsetSum _ (fun i _ => sq_integrable (T (v i))), ← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => sq_integrable _)
    (weight_sq.const_mul _) (trace_pointwise hT hv)

private theorem extend_orthonormal {v : Fin n → Space} (hv : Orthonormal ℂ v)
    {y : Space} (hy : ‖y‖ = 1) (ho : y ∈ (Submodule.span ℂ (range v))ᗮ) :
    Orthonormal ℂ (Fin.cons y v : Fin (n+1) → Space) := by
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

/-- A finite dimensional subspace suffices for any prescribed operator
accuracy. Otherwise one could successively select too many orthonormal
directions with large image, contradicting the trace bound. -/
theorem finite_approx (hT : ∀ x, T x ∈ kineticX.ball (B*‖x‖)) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Submodule ℂ Space, FiniteDimensional ℂ V ∧
      ∀ x ∈ Vᗮ, ‖T x‖ ≤ ε*‖x‖ := by
  by_contra! h
  have bad (k : ℕ) : ∃ v : Fin k → Space, Orthonormal ℂ v ∧ ∀ i, ε < ‖T (v i)‖ := by
    induction k with
    | zero => exact ⟨fun _ => 0, Orthonormal.of_isEmpty _, fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      let V := Submodule.span ℂ (range v)
      obtain ⟨x,hx,hxt⟩ := h V (FiniteDimensional.span_of_finite ℂ (finite_range v))
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr (by intro heq; simp [heq] at hxt)
      let c := (‖x‖ : ℂ)⁻¹
      have hc : ‖c‖ = ‖x‖⁻¹ := by simp [c]
      have hnx : ‖c • x‖ = 1 := by rw [norm_smul,hc, inv_mul_cancel₀ hxp.ne']
      refine ⟨_, extend_orthonormal hv hnx (Vᗮ.smul_mem c hx),?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, map_smul, norm_smul, hc,mul_comm,← div_eq_mul_inv]
        exact (lt_div_iff₀ hxp).mpr hxt
      | succ i => simpa using hv' i
  obtain ⟨k,hk⟩ := exists_nat_gt ((B^2 * ∫ z : Phase, weight z ^ 2)/ε^2)
  obtain ⟨v,hv,hv'⟩ := bad k
  apply (not_le.mpr ((div_lt_iff₀ (by positivity : 0 < ε^2)).mp hk))
  refine le_trans ?_ (trace_le hT hv)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ he.le (hv' i).le 2)

/-- A bounded linear operator from Y to X is compact as an operator on Y. -/
theorem smoothing_compact (hT : ∀ x, T x ∈ kineticX.ball (B*‖x‖)) : IsCompactOperator T := by
  let K := {F : Space →L[ℂ] Space | IsCompactOperator F}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  change T ∈ K
  rw [← hK.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨V,hV,hsmall⟩ := finite_approx hT (half_pos he)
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

end Compact

namespace Evolution
variable (P : Evolution Space)

/-- A separated sandwich only needs a smoothing estimate. No continuity in
operator norm or collective compactness in the flight time is assumed. -/
def SmoothingKernels : Prop :=
  ∀ d > (0:ℝ), ∃ L : Space →L[ℂ] Space,
    (∀ W : Balls Space, W = P.X ∨ W = ambient Space → ∀ r ≥ 0, ∀ y ∈ W.ball r,
      P.K y - L y ∈ W.ball (d*r)) ∧
    ∀ t ≥ 0, ∀ κ > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ u ∈ Icc κ t, ∀ y : Space,
      L (P.U u (L y)) ∈ P.X.ball (B*‖y‖)

def integrand (L : Space →L[ℂ] Space) (t : ℝ) (x : Space) (s r : ℝ) :=
  P.U (t-s) (L (P.U (s-r) (L (P.S r x))))

theorem continuous_integrand (L : Space →L[ℂ] Space) (t : ℝ) (x : Space) :
    Continuous (P.integrand L t x).uncurry := by
  apply P.freeCont.comp (f:=fun p : ℝ × ℝ =>
    (t-p.1,L (P.U (p.1-p.2) (L (P.S p.2 x)))))
  apply Continuous.prodMk (continuous_const.sub continuous_fst)
  apply L.continuous.comp (f:=fun p : ℝ × ℝ => P.U (p.1-p.2) (L (P.S p.2 x)))
  exact P.freeCont.comp ((continuous_fst.sub continuous_snd).prodMk
    (L.continuous.comp ((P.strong x).comp continuous_snd)))

def flight (L : Space →L[ℂ] Space) (t κ : ℝ) (x : Space) (s : ℝ) :=
  ∫ r in (0:ℝ)..max 0 (s-κ), P.integrand L t x s r

theorem continuous_flight (L : Space →L[ℂ] Space) (t κ : ℝ) (x : Space) :
    Continuous (P.flight L t κ x) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (P.continuous_integrand L t x) (continuous_const.max (continuous_id'.sub continuous_const))

theorem interval_integrand (L : Space →L[ℂ] Space) (t : ℝ) (x : Space) (s a b : ℝ) :
    IntervalIntegrable (P.integrand L t x s) volume a b :=
  ((P.continuous_integrand L t x).comp (continuous_const.prodMk continuous_id')).intervalIntegrable a b

def truncated (L : Space →L[ℂ] Space) (t κ : ℝ) : Space →ₗ[ℂ] Space where
  toFun x := ∫ s in (0:ℝ)..t, P.flight L t κ x s
  map_add' := by
    intro x y
    have h : P.flight L t κ (x+y) = fun s => P.flight L t κ x s + P.flight L t κ y s := by
      funext s
      unfold flight
      rw [← intervalIntegral.integral_add (P.interval_integrand L t x s _ _)
        (P.interval_integrand L t y s _ _)]
      simp only [integrand,map_add]
    rw [h, intervalIntegral.integral_add ((P.continuous_flight L t κ x).intervalIntegrable _ _)
      ((P.continuous_flight L t κ y).intervalIntegrable _ _)]
  map_smul' := by
    intro a x
    simp only [flight,integrand,map_smul,RingHom.id_apply,intervalIntegral.integral_smul]

theorem clipped_bound {W : Balls Space} {s κ M : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ κ)
    (hM : 0 ≤ M) {f : ℝ → Space}
    (hf : ∀ r ∈ Icc 0 s, κ ≤ s-r → f r ∈ W.ball M) :
    (∫ r in (0:ℝ)..max 0 (s-κ), f r) ∈ W.ball (s*M) := by
  rcases le_or_gt s κ with h|h
  · rw [max_eq_left (sub_nonpos.mpr h), intervalIntegral.integral_same]
    exact W.zero (mul_nonneg hs hM)
  rw [max_eq_right (sub_nonneg.mpr h.le)]
  refine W.mono (mul_le_mul_of_nonneg_right (show s-κ-0 ≤ s by linarith) hM)
    (W.integral hM (sub_nonneg.mpr h.le) ?_)
  intro r hr
  exact hf r ⟨hr.1,by linarith [hr.2]⟩ (by linarith [hr.2])

theorem truncated_bound {t κ B M : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ κ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) {L : Space →L[ℂ] Space}
    (hreg : ∀ u ∈ Icc κ t, ∀ y : Space, L (P.U u (L y)) ∈ P.X.ball (B*‖y‖))
    (hS : ∀ r ∈ Icc 0 t, ∀ x : Space, ‖P.S r x‖ ≤ M * ‖x‖) (x : Space) :
    P.truncated L t κ x ∈ P.X.ball (t*(t*(B*M))*‖x‖) := by
  change (∫ s in (0:ℝ)..t, P.flight L t κ x s) ∈ _
  rw [show t*(t*(B*M))*‖x‖ = (t-0)*(t*(B*(M*‖x‖))) by ring]
  apply P.X.integral (by positivity) ht
  intro s hs
  apply P.X.mono (mul_le_mul_of_nonneg_right hs.2 (by positivity))
  apply clipped_bound hs.1 hk (by positivity)
  intro r hr hgap
  apply P.free_contraction (sub_nonneg.mpr hs.2) (by positivity) (Or.inl rfl)
  apply P.X.mono (mul_le_mul_of_nonneg_left (hS r ⟨hr.1,hr.2.trans hs.2⟩ x) hB)
  exact hreg (s-r) ⟨hgap,(sub_le_self s hr.1).trans hs.2⟩ _

theorem compact_image (hX : P.X = kineticX) {F : Space →ₗ[ℂ] Space} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ x, F x ∈ P.X.ball (C*‖x‖)) :
    ∃ D : Set Space, IsCompact D ∧ D ⊆ P.X.ball C ∧ ∀ x, ‖x‖ ≤ 1 → F x ∈ D := by
  obtain ⟨J,hJ,hj⟩ := P.embedding
  let T := F.mkContinuous (J*C) (fun x => by
    rw [mul_assoc]; exact hj _ (by positivity) _ (hF x))
  have hc : IsCompactOperator T := smoothing_compact (B:=C) (by rw [← hX]; exact hF)
  refine ⟨closure (T '' Metric.closedBall 0 1), hc.isCompact_closure_image_closedBall 1,
    closure_minimal ?_ (P.X.closed C),fun x hx => subset_closure ⟨x,by simpa using hx,rfl⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact P.X.mono (mul_le_of_le_one_right hC (by simpa using hx)) (hF x)

theorem second_error {t κ M : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ κ) (hM : 0 ≤ M)
    {L : Space →L[ℂ] Space}
    {W : Balls Space} (hW : W = P.X ∨ W = ambient Space)
    (hL : ∀ u ≥ 0, ∀ r ≥ 0, ∀ y ∈ W.ball r,
      P.K (P.U u (P.K y)) - L (P.U u (L y)) ∈ W.ball (κ*r))
    {x : Space} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ s ∈ Icc 0 t, P.S s x ∈ W.ball (M*R)) :
    P.second t x - P.truncated L t κ x ∈
      W.ball (t * (t*(κ*(M*R)) + κ*(P.k*(P.k*(M*R))))) := by
  have hkn := P.knn
  have hfull : Continuous (fun s => ∫ r in (0:ℝ)..s, P.term t x s r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (P.continuous_integrand P.K t x) continuous_id'
  change (∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, P.term t x s r) -
    (∫ s in (0:ℝ)..t, P.flight L t κ x s) ∈ _
  rw [← intervalIntegral.integral_sub (hfull.intervalIntegrable 0 t)
    ((P.continuous_flight L t κ x).intervalIntegrable 0 t)]
  refine W.mono (by rw [sub_zero]) (W.integral (by positivity) ht ?_)
  intro s hs
  let b := max 0 (s-κ)
  have hb : 0 ≤ b := le_max_left _ _
  have hbs : b ≤ s := max_le hs.1 (sub_le_self _ hk)
  have hi (a c : ℝ) := (P.inner_cont t s x).intervalIntegrable (μ:=volume) a c
  have h₁ : (∫ r in (0:ℝ)..b, P.term t x s r) - P.flight L t κ x s ∈
      W.ball (t*(κ*(M*R))) := by
    unfold flight
    rw [← intervalIntegral.integral_sub (hi 0 b) (P.interval_integrand L t x s 0 b)]
    apply W.mono (mul_le_mul_of_nonneg_right hs.2 (by positivity))
    apply clipped_bound hs.1 hk (by positivity)
    intro r hr _
    unfold term integrand
    rw [← map_sub]
    exact P.free_contraction (sub_nonneg.mpr hs.2) (by positivity) hW
      (hL _ (sub_nonneg.mpr hr.2) _ (by positivity) _ (hS _ ⟨hr.1,hr.2.trans hs.2⟩))
  have h₂ : (∫ r in b..s, P.term t x s r) ∈ W.ball (κ*(P.k*(P.k*(M*R)))) := by
    refine W.mono (mul_le_mul_of_nonneg_right (show s-b ≤ κ by
      linarith [show s-κ ≤ b from le_max_right _ _]) (by positivity))
      (W.integral (by positivity) hbs ?_)
    intro r hr
    have hr₀ := hS r ⟨hb.trans hr.1,hr.2.trans hs.2⟩
    have hr₁ := P.kernel W hW _ (by positivity) _ hr₀
    have hr₂ := P.free_contraction (sub_nonneg.mpr hr.2) (by positivity) hW hr₁
    have hr₃ := P.kernel W hW _ (by positivity) _ hr₂
    exact P.free_contraction (sub_nonneg.mpr hs.2) (by positivity) hW hr₃
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b s),
    add_sub_right_comm]
  exact W.add h₁ h₂

/-- The concrete kinetic alternative to the collective compactness argument.
A pointwise separated-flight bound suffices. In particular the Hilbert-Schmidt
or compact character of any time integral is not an input. -/
theorem approximation_kinetic (hX : P.X = kineticX) (h : P.SmoothingKernels) :
    P.Approximation := by
  intro t ε ht he
  obtain ⟨M,hM,hS⟩ := P.bounded t ht
  have hk := P.knn
  let A := t * (t*M + P.k*(P.k*M))
  have hA : 0 ≤ A := by unfold A; positivity
  let κ := ε / (A+1)
  have hκ : 0 < κ := by unfold κ; positivity
  have hsmall : κ * A ≤ ε := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hκ.le)
    exact (div_mul_cancel₀ ε (by positivity : A+1 ≠ 0)).le
  let d := min 1 (κ/(2*P.k+1))
  have hd : 0 < d := by unfold d; positivity
  have hd₂ : d * (2*P.k+1) ≤ κ :=
    (le_div_iff₀ (by positivity : 0 < 2*P.k+1)).mp (min_le_right _ _)
  obtain ⟨L,hdiff,hreg⟩ := h d hd
  obtain ⟨B,hB,hL⟩ := hreg t ht κ hκ
  have htr := P.truncated_bound ht hκ.le hB hM hL
    (fun r hr x => hS (ambient Space) (Or.inr rfl) r hr _ (norm_nonneg x) x (le_refl ‖x‖))
  obtain ⟨D,hD,hDX,hF⟩ := P.compact_image hX (by positivity) htr
  refine ⟨D,hD,⟨_,by positivity,hDX⟩,?_⟩
  intro W hW R hR x hx hy
  have herr := P.second_error ht hκ.le hM (L:=L) hW
    (fun u hu r hr y hy => P.sandwich_error hd (min_le_left _ _) hd₂ hdiff hW hu hr hy)
    hR (fun s hs => hS W hW s hs R hR x hx)
  refine ⟨_,hF x hy,_,W.mono ?_ herr,add_sub_cancel _ _⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hsmall hR)
  unfold A
  exact le_of_eq (by ring)

/-- Spectral splitting on the conjugated kinetic spaces for Lemma 2.3. -/
theorem kinetic_split (hX : P.X = kineticX) (h : P.SmoothingKernels)
    (riesz : RieszTheorem) {bar γ : ℝ} (hbar : bar < P.ν) (hc : cut (flow P.S) bar γ) :
    (upperSpectrum (flow P.S) bar).Finite ∧
    ∃ (Q : Splitting P.S γ) (a b : ℝ),
      0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧ Estimates P Q a b :=
  P.split riesz (P.approximation_kinetic hX h) hbar hc

end Evolution

end ExactFluid.SpectralSplit
end
