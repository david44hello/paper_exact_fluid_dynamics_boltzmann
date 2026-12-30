-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Manifold
public import ExactFluid.PlanarData
public import ExactFluid.Fields
public import ExactFluid.MaxwellOnly

@[expose] public section
noncomputable section
namespace ExactFluid.MatchedMaxwell
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

/-! # Proposition 1.4 and the matched Maxwellian
Version 1.00. The theorem companion gives Manifold.Companion from
Proposition14, the reference equilibrium, and q > 6. At the center,
uniqueness and relaxation applied to the stationary solution give the
moment identity, so no Gaussian moment evaluation is needed.

For the two-point estimate matched_lipschitz, the five continuous linear
moments determine the coefficients of the log-density ratio. Small
coefficients leave enough Gaussian decay for a uniform weighted bound.
Theorem local_map gives a Lipschitz map on a full neighborhood in Gas. -/

variable {q : ℝ} {m : Maxwell} {M : Gas}

theorem stationary (h : equilibrium q m M) : solution q (fun _ => M) := by
  refine ⟨fun _ => ?_, fun _ => ⟨‖M‖, fun _ _ => le_rfl⟩, Manifold.equilibrium_signed h⟩
  exact (Lp.coeFn_nonneg M).mpr (Manifold.equilibrium_nonneg h)

theorem reference_match (h : equilibrium q m M) (relax : Proposition14 q M) :
    ∃ n : Maxwell, PlanarData.sameMoments q M n ∧ equilibrium q n M := by
  obtain ⟨r,C,l,hr,hC,hl,H⟩ := relax
  have hs := stationary h
  obtain ⟨F,n,N,_,_,hn,hN,hd,hu⟩ := H M (hs.1 0) (by simpa using hr.le)
  have he := hu _ hs rfl
  subst F
  let t : ℝ≥0 := ⟨(C+1)/l, by positivity⟩
  have ht : l * (t:ℝ) = C+1 := mul_div_cancel₀ _ hl.ne'
  have hc : C * Real.exp (-l * t) < 1 := by
    rw [neg_mul, ht, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (C+1)]
  have heq : M = N := by
    by_contra hne
    exact (lt_irrefl _ ((hd t).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr hne) hc)))
  exact ⟨n,hn,heq.symm ▸ hN⟩

abbrev Vec := Fin 5 → ℝ
abbrev Params := ℝ × Velocity × ℝ

def totals (q : ℝ) (u : Gas) : Vec :=
  fun j => ∫ z : Phase, invariantTest z.2 j * density q u z

theorem totals_smooth (hq : 6 < q) : ContDiff ℝ 1 (totals q) := by
  apply contDiff_pi.mpr
  intro j
  let test := fun z : Phase => (invariantTest z.2 j : ℂ)
  have hm : Measurable test :=
    Complex.continuous_ofReal.measurable.comp ((Fluid.measurable_test j).comp measurable_snd)
  have hb (z : Phase) : ‖test z‖ ≤ 3 * (1 + ‖z.2‖^3) := by
    rw [show test z = _ from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact (Fluid.bound_test z.2 j).trans ((le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1+‖z.2‖ by simp)).trans (Fluid.cubic_bound _ (norm_nonneg _)))
  obtain ⟨L,hL⟩ := Fluid.bounded_functional q hq test hm 3 (by norm_num) hb
  have he : (fun u => totals q u j) = (Complex.reCLM.comp L : Gas →L[ℝ] ℝ) := by
    funext u
    rw [ContinuousLinearMap.comp_apply, hL]
    simp only [test, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re, totals]
  rw [he]
  exact ContinuousLinearMap.contDiff _

def mean (p : Vec) : Velocity := WithLp.toLp 2 (fun i : Fin 3 => p i.succ.castSucc / p 0)

def temp (p : Vec) := (p 4 / p 0 - ‖mean p‖^2) / 3

def amp (p : Vec) := p 0 / (2 * Real.pi * temp p) ^ (3/2:ℝ)

/-- Coefficients of the log-density ratio in coordinates centered at m. -/
def tilt (m : Maxwell) (p : Vec) : Params :=
  (Real.log (amp p / Thermal.amplitude m) - ‖mean p - m.mean‖^2/(2*temp p),
   (temp p)⁻¹ • (mean p - m.mean),
   1/(2*m.temperature) - 1/(2*temp p))

variable {u : Gas} {n : Maxwell}

theorem mass_eq (h : PlanarData.sameMoments q u n) : totals q u 0 = n.mass := by
  simpa [totals,invariantTest,PlanarData.totalMass] using h.1

theorem mean_eq (h : PlanarData.sameMoments q u n) : mean (totals q u) = n.mean := by
  ext j
  change totals q u j.succ.castSucc / totals q u 0 = n.mean j
  have he : totals q u j.succ.castSucc = n.mass * n.mean j := by
    fin_cases j
    · exact h.2.1 0
    · exact h.2.1 1
    · exact h.2.1 2
  rw [he, mass_eq h, mul_div_cancel_left₀ _ n.mass_pos.ne']

theorem temp_eq (h : PlanarData.sameMoments q u n) : temp (totals q u) = n.temperature := by
  have he : totals q u 4 = n.mass * (‖n.mean‖^2 + 3*n.temperature) := h.2.2
  rw [temp,he,mean_eq h,mass_eq h,mul_div_cancel_left₀ _ n.mass_pos.ne']
  ring

theorem amp_eq (h : PlanarData.sameMoments q u n) : amp (totals q u) = Thermal.amplitude n := by
  rw [amp,mass_eq h,temp_eq h,Thermal.amplitude]

theorem tilt_zero (h : PlanarData.sameMoments q M m) : tilt m (totals q M) = 0 := by
  simp [tilt,mean_eq h,temp_eq h,amp_eq h,(Thermal.amplitude_pos m).ne']

theorem primitive_smooth (h : PlanarData.sameMoments q M m) :
    ContDiffAt ℝ 1 mean (totals q M) ∧ ContDiffAt ℝ 1 temp (totals q M) := by
  have hm : totals q M 0 ≠ 0 := by rw [mass_eq h]; exact m.mass_pos.ne'
  have hm' : ContDiffAt ℝ 1 mean (totals q M) := by
    apply (contDiffAt_piLp 2).mpr
    intro j
    change ContDiffAt ℝ 1 (fun p : Vec => p j.succ.castSucc / p 0) _
    fun_prop (disch := assumption)
  have ht' : ContDiffAt ℝ 1 temp (totals q M) := by
    unfold temp
    have hv : ContDiffAt ℝ 1 (fun p : Vec => p 4 / p 0) (totals q M) := by
      fun_prop (disch := assumption)
    exact (hv.sub (hm'.norm_sq ℝ)).div_const _
  exact ⟨hm',ht'⟩

theorem tilt_smooth (h : PlanarData.sameMoments q M m) :
    ContDiffAt ℝ 1 (tilt m) (totals q M) := by
  have ht : 0 < temp (totals q M) := by rw [temp_eq h]; exact m.temp_pos
  have ha : 0 < amp (totals q M) := by rw [amp_eq h]; exact Thermal.amplitude_pos m
  obtain ⟨hm',ht'⟩ := primitive_smooth h
  have ha' : ContDiffAt ℝ 1 amp (totals q M) := by
    unfold amp
    fun_prop (disch := first | positivity | left; positivity)
  have h0 := Thermal.amplitude_pos m
  unfold tilt
  have hv : ContDiffAt ℝ 1 (fun p => mean p - m.mean) (totals q M) := hm'.sub contDiffAt_const
  apply ContDiffAt.prodMk
  · apply ContDiffAt.sub (by fun_prop (disch := positivity))
    exact (hv.norm_sq ℝ).div (by fun_prop) (by positivity)
  · fun_prop (disch := positivity)

def evaluate (m : Maxwell) (p : Params) (w : Velocity) :=
  p.1 + inner ℝ p.2.1 (w-m.mean) + p.2.2 * ‖w-m.mean‖^2

theorem value_eq (m : Maxwell) (h : PlanarData.sameMoments q u n) (w : Velocity) :
    n.value w = m.value w * Real.exp (evaluate m (tilt m (totals q u)) w) := by
  have he : ‖w - n.mean‖^2 =
      ‖w-m.mean‖^2 - 2 * inner ℝ (n.mean-m.mean) (w-m.mean) + ‖n.mean-m.mean‖^2 := by
    rw [← real_inner_comm, ← norm_sub_sq_real, sub_sub_sub_cancel_right]
  have hlog := Real.exp_log (div_pos (Thermal.amplitude_pos n) (Thermal.amplitude_pos m))
  have hx : evaluate m (tilt m (totals q u)) w =
      Real.log (Thermal.amplitude n / Thermal.amplitude m) +
        (-‖w-n.mean‖^2/(2*n.temperature) - -‖w-m.mean‖^2/(2*m.temperature)) := by
    simp only [evaluate, tilt, mean_eq h, temp_eq h, amp_eq h, real_inner_smul_left, he]
    ring
  change Thermal.amplitude n * Real.exp _ = Thermal.amplitude m * Real.exp _ * _
  rw [hx, Real.exp_add, hlog, Real.exp_sub]
  have hp := Thermal.amplitude_pos m
  field_simp

theorem eval_sub (m : Maxwell) (x y : Params) (w : Velocity) :
    evaluate m (x-y) w = evaluate m x w - evaluate m y w := by
  simp only [evaluate,Prod.fst_sub,Prod.snd_sub,inner_sub_left]
  ring

theorem eval_bound (m : Maxwell) (x : Params) (w : Velocity) :
    |evaluate m x w| ≤ 2 * ‖x‖ * (1 + ‖w-m.mean‖^2) := by
  let r := ‖w-m.mean‖
  have h₁ : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h₂ : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le _).trans (norm_snd_le x)
  have h₃ : |x.2.2| ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
  have hb : |inner ℝ x.2.1 (w-m.mean)| ≤ ‖x‖ * r :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have hd : |x.2.2 * r^2| ≤ ‖x‖ * r^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ hb)) hd).trans ?_)
  change ‖x‖ + ‖x‖ * r + ‖x‖ * r^2 ≤ 2 * ‖x‖ * (1+r^2)
  have hr : r ≤ 1+r^2 := by nlinarith [sq_nonneg (r-1/2)]
  linarith only [mul_le_mul_of_nonneg_left hr (norm_nonneg x)]

theorem exp_lip {a b L : ℝ} (ha : a ≤ L) (hb : b ≤ L) :
    |Real.exp a - Real.exp b| ≤ Real.exp L * |a-b| := by
  have aux {x y : ℝ} (hx : x ≤ L) : Real.exp x - Real.exp y ≤ Real.exp L * |x-y| := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, sub_add_cancel] at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (abs_nonneg _))
    linarith only [h₁, mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (Real.exp_pos x).le]
  exact abs_sub_le_iff.mpr ⟨aux ha,by rw [abs_sub_comm a b]; exact aux hb⟩

def radius (m : Maxwell) := (1/(4*m.temperature)) / 2

theorem radius_pos (m : Maxwell) : 0 < radius m := by
  have := m.temp_pos
  unfold radius
  positivity

theorem velocity_lip (m : Maxwell) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : Params, ‖x‖ ≤ radius m → ‖y‖ ≤ radius m →
      ∀ w : Velocity, m.value w * |Real.exp (evaluate m x w) - Real.exp (evaluate m y w)| *
        bracket w ^ q ≤ C * ‖x-y‖ := by
  obtain ⟨B,hB,htail⟩ := Thermal.tail m hq
  have ht := m.temp_pos
  have ha := Thermal.amplitude_pos m
  let c := 1/(4*m.temperature)
  refine ⟨2 * Thermal.amplitude m * Real.exp c * B, by positivity, ?_⟩
  intro x y hx hy w
  let r := ‖w-m.mean‖
  let L := c * (1+r^2)
  have hb (z : Params) (hz : ‖z‖ ≤ radius m) : evaluate m z w ≤ L := by
    refine (le_abs_self _).trans ((eval_bound m z w).trans ?_)
    exact mul_le_mul_of_nonneg_right (by change ‖z‖ ≤ c/2 at hz; linarith) (by positivity)
  have hd : |evaluate m x w - evaluate m y w| ≤ 2 * ‖x-y‖ * (1+r^2)^2 := by
    rw [← eval_sub]
    exact (eval_bound m (x-y) w).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by simp) (by norm_num)) (by positivity))
  have hp := (Real.rpow_pos_of_pos (bracket_pos w) q).le
  have he : Real.exp (-r^2/(2*m.temperature)) * Real.exp L =
      Real.exp c * Real.exp (-r^2/(4*m.temperature)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold L c
    ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((exp_lip (hb x hx) (hb y hy)).trans
      (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)) (m.value_pos _).le) hp).trans ?_
  change Thermal.amplitude m * Real.exp (-r^2/(2*m.temperature)) *
    (Real.exp L * (2 * ‖x-y‖ * (1+r^2)^2)) * bracket w ^ q ≤ _
  rw [← mul_assoc, mul_assoc (Thermal.amplitude m), he]
  have h := mul_le_mul_of_nonneg_left (htail w)
    (show 0 ≤ 2 * Thermal.amplitude m * Real.exp c * ‖x-y‖ by positivity)
  unfold r
  linarith only [h]

/-- Two-point local Lipschitz control for the actual matched Gas states.
It applies to any choice of representatives with the prescribed moments. -/
theorem matched_lipschitz (hq : 6 < q) (href : PlanarData.sameMoments q M m) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ {u v : Gas} {n p : Maxwell} {U V : Gas},
        dist u M < r → dist v M < r →
        PlanarData.sameMoments q u n → PlanarData.sameMoments q v p →
        equilibrium q n U → equilibrium q p V → dist U V ≤ K * dist u v := by
  let f := fun g => tilt m (totals q g)
  have hf : ContDiffAt ℝ 1 f M := (tilt_smooth href).comp M (totals_smooth hq).contDiffAt
  obtain ⟨k,t,ht,hk⟩ := hf.exists_lipschitzOnWith
  have hsmall : ∀ᶠ u in 𝓝 M, u ∈ t ∧ ‖f u‖ < radius m :=
    (eventually_mem_set.mpr ht).and (hf.continuousAt.norm.eventually
      (gt_mem_nhds (by
        change ‖f M‖ < radius m
        rw [show f M = 0 from tilt_zero href, norm_zero]
        exact radius_pos m)))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  obtain ⟨B,hB,hval⟩ := velocity_lip m (q := q) (by linarith)
  refine ⟨r,B * k,hr,by positivity,?_⟩
  intro u v n p U V hu hv hnu hpv hU hV
  obtain ⟨hu',h₁⟩ := hball u hu
  obtain ⟨hv',h₂⟩ := hball v hv
  have hl := hk.dist_le_mul u hu' v hv'
  rw [dist_eq_norm] at hl
  rw [dist_eq_norm, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hB.le)
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [hU,hV,Lp.coeFn_sub U V] with z hz hw hs
  rw [hs,Pi.sub_apply,Thermal.gas_weight (q := q) U,Thermal.gas_weight (q := q) V,
    hz,hw,value_eq m hnu,value_eq m hpv,← sub_mul,← mul_sub,
    Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (m.value_pos _),
    abs_of_pos (Real.rpow_pos_of_pos (bracket_pos _) _)]
  exact hval (f u) (f v) h₁.le h₂.le z.2

/-- Proposition 1.4 implies exactly the companion input to the manifold
theorem. No independent moment identity or regularity of the match is needed. -/
theorem companion (hq : 6 < q) (h : equilibrium q m M) (relax : Proposition14 q M) :
    Manifold.Companion q M := by
  obtain ⟨p,hp,he⟩ := reference_match h relax
  obtain ⟨r,K,hr,hK,hLip⟩ := matched_lipschitz hq hp
  obtain ⟨r₀,C,l,hr₀,hC,hl,H⟩ := relax
  refine ⟨min r₀ r,C,K,l,lt_min hr₀ hr,hC,hK,hl,?_⟩
  intro u hu hd
  obtain ⟨F,n,N,hF,h0,hn,hN,hdec,_⟩ := H u hu (hd.le.trans (min_le_left _ _))
  exact ⟨F,n,N,hF,h0,hN,hLip (hd.trans_le (min_le_right _ _)) (by simpa using hr)
    hn hp hN he,hdec⟩

/-- Positive recovered mass and temperature suffice, even for signed data. -/
theorem realize_moments (hq : 0 ≤ q) (hm : 0 < totals q u 0) (ht : 0 < temp (totals q u)) :
    ∃ N : Gas, ∃ p : Maxwell, PlanarData.sameMoments q u p ∧ equilibrium q p N := by
  let p : Maxwell := ⟨totals q u 0,mean (totals q u),temp (totals q u),hm,ht⟩
  obtain ⟨N,hN,_⟩ := maxwell_realization p hq
  refine ⟨N,p,⟨?_,?_,?_⟩,hN⟩
  · change PlanarData.totalMass q u = totals q u 0
    simp [PlanarData.totalMass,totals,invariantTest]
  · intro j
    change _ = totals q u 0 * (totals q u j.succ.castSucc / totals q u 0)
    rw [mul_div_cancel₀ _ hm.ne']
    fin_cases j <;> rfl
  · change totals q u 4 = totals q u 0 * (‖mean (totals q u)‖^2 + 3 * temp (totals q u))
    unfold temp
    field_simp
    ring

/-- On an open Gas ball the matched Maxwellian is a genuine Lipschitz map.
The last equivalence uniquely specifies it there for all signed data. -/
theorem local_map_of_match (hq : 6 < q) {p : Maxwell}
    (hp : PlanarData.sameMoments q M p) (he : equilibrium q p M) :
    ∃ (r : ℝ) (K : ℝ≥0) (J : Gas → Gas), 0 < r ∧ J M = M ∧
      LipschitzOnWith K J (Metric.ball M r) ∧
      ∀ u ∈ Metric.ball M r, ∀ N : Gas,
        J u = N ↔ ∃ p : Maxwell, PlanarData.sameMoments q u p ∧ equilibrium q p N := by
  obtain ⟨r,K,hr,hK,hl⟩ := matched_lipschitz hq hp
  have hc := (totals_smooth hq).continuous.continuousAt (x := M)
  have hm : ∀ᶠ u in 𝓝 M, 0 < totals q u 0 :=
    ((continuous_apply 0).continuousAt.comp hc).eventually
      (lt_mem_nhds (by change 0 < totals q M 0; rw [mass_eq hp]; exact p.mass_pos))
  have ht : ∀ᶠ u in 𝓝 M, 0 < temp (totals q u) :=
    ((primitive_smooth hp).2.continuousAt.comp hc).eventually
      (lt_mem_nhds (by change 0 < temp (totals q M); rw [temp_eq hp]; exact p.temp_pos))
  obtain ⟨d,hd,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hm.and ht)
  let ρ := min d r
  have hρ : 0 < ρ := lt_min hd hr
  have exists_map (u : Gas) : ∃ N : Gas, u ∈ Metric.ball M ρ →
      ∃ p : Maxwell, PlanarData.sameMoments q u p ∧ equilibrium q p N := by
    by_cases hu : u ∈ Metric.ball M ρ
    · obtain ⟨hm',ht'⟩ := hball u (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _))
      obtain ⟨N,hN⟩ := realize_moments (q := q) (by linarith) hm' ht'
      exact ⟨N,fun _ => hN⟩
    · exact ⟨M,fun hu' => False.elim (hu hu')⟩
  choose J hJ using exists_map
  have near {u : Gas} (hu : u ∈ Metric.ball M ρ) : dist u M < r :=
    (Metric.mem_ball.mp hu).trans_le (min_le_right _ _)
  have spec (u : Gas) (hu : u ∈ Metric.ball M ρ) (N : Gas) :
      J u = N ↔ ∃ p : Maxwell, PlanarData.sameMoments q u p ∧ equilibrium q p N := by
    refine ⟨fun e => e ▸ hJ u hu, ?_⟩
    rintro ⟨n,hn,hN⟩
    obtain ⟨k,hk,heq⟩ := hJ u hu
    have hdist := hl (near hu) (near hu) hk hn heq hN
    simpa using hdist
  refine ⟨ρ,⟨K,hK⟩,J,hρ,(spec M (Metric.mem_ball_self hρ) M).mpr ⟨p,hp,he⟩,?_,spec⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  obtain ⟨k,hk,he₁⟩ := hJ u hu
  obtain ⟨l,hl',he₂⟩ := hJ v hv
  exact hl (near hu) (near hv) hk hl' he₁ he₂

/-- The companion proposition supplies the center identity for local_map_of_match. -/
theorem local_map (hq : 6 < q) (h : equilibrium q m M) (relax : Proposition14 q M) :
    ∃ (r : ℝ) (K : ℝ≥0) (J : Gas → Gas), 0 < r ∧ J M = M ∧
      LipschitzOnWith K J (Metric.ball M r) ∧
      ∀ u ∈ Metric.ball M r, ∀ N : Gas,
        J u = N ↔ ∃ p : Maxwell, PlanarData.sameMoments q u p ∧ equilibrium q p N := by
  obtain ⟨p,hp,he⟩ := reference_match h relax
  exact local_map_of_match hq hp he

end ExactFluid.MatchedMaxwell
end
