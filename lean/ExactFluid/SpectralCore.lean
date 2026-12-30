-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Spectrum

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Real
open scoped Pointwise

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The X balls are taken inside Y. Closedness in Y permits Bochner integration
in Y even when the flow fails to be strongly continuous on X. -/
structure Balls (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  ball : ℝ → Set Y
  zero : ∀ {r}, 0 ≤ r → 0 ∈ ball r
  mono : Monotone ball
  add : ∀ {r s x y}, x ∈ ball r → y ∈ ball s → x + y ∈ ball (r + s)
  scale : ∀ {r x} (a : ℝ), x ∈ ball r → a • x ∈ ball (|a| * r)
  closed : ∀ r, IsClosed (ball r)
  convex : ∀ r, Convex ℝ (ball r)

def ambient (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Balls Y where
  ball r := {x | ‖x‖ ≤ r}
  zero h := by simpa using h
  mono _ _ h _ hx := le_trans hx h
  add hx hy := (norm_add_le _ _).trans (add_le_add hx hy)
  scale a hx := by
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  closed r := isClosed_le continuous_norm continuous_const
  convex r := by simpa [Metric.closedBall, dist_zero_right] using
    convex_closedBall (0 : Y) r

variable [CompleteSpace Y]

/-- Integral bound for an arbitrary closed convex constraint. -/
theorem integral_factor {C : Set Y} (hc : IsClosed C) (hv : Convex ℝ C)
    (hz : 0 ∈ C) {a b : ℝ} (hab : a ≤ b) {f : ℝ → Y}
    (hf : ∀ s ∈ Icc a b, f s ∈ C) :
    ∃ y ∈ C, (∫ s in a..b, f s) = (b - a) • y := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases hi : IntegrableOn f (Ioc a b)
  · rcases hab.eq_or_lt with rfl|hlt
    · exact ⟨0, hz, by simp⟩
    have h0 : volume (Ioc a b) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne'
    refine ⟨_, hv.set_average_mem hc h0 (by finiteness) ?_ hi, ?_⟩
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hf s ⟨hs.1.le, hs.2⟩
    · rw [← measure_smul_setAverage f (by finiteness : volume (Ioc a b) ≠ ⊤),
        Real.volume_real_Ioc_of_le hab]
  · exact ⟨0, hz, by rw [integral_undef hi, smul_zero]⟩

theorem Balls.integral (W : Balls Y) {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b)
    {f : ℝ → Y} (hf : ∀ s ∈ Icc a b, f s ∈ W.ball r) :
    (∫ s in a..b, f s) ∈ W.ball ((b-a)*r) := by
  obtain ⟨y, hy, he⟩ := integral_factor (W.closed r) (W.convex r) (W.zero hr) hab hf
  rw [he]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using W.scale (b-a) hy

theorem integral_near {C : Set Y} (hc : IsCompact C) (hv : Convex ℝ C)
    (hz : 0 ∈ C) (W : Balls Y) {r b t : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : b ≤ t)
    {f : ℝ → Y} (hf : ∀ s ∈ Icc 0 b, f s ∈ C + W.ball r) :
    (∫ s in (0:ℝ)..b, f s) ∈ t • C + W.ball (t*r) := by
  obtain ⟨y, hy, he⟩ := integral_factor ((W.closed r).add_left_of_isCompact hc)
    (hv.add (W.convex r)) (add_zero (0:Y) ▸ Set.add_mem_add hz (W.zero hr) :
      (0:Y) ∈ C + W.ball r) hb hf
  rw [he, sub_zero]
  obtain ⟨z, hz', u, hu, rfl⟩ := hy
  rw [smul_add]
  apply Set.add_mem_add
  · rcases (hb.trans ht).eq_or_lt with h|h
    · have : b = 0 := by linarith
      exact ⟨z, hz', by rw [this, h]⟩
    refine ⟨(b/t) • z, hv.smul_mem_of_zero_mem hz hz'
      ⟨div_nonneg hb h.le, (div_le_one h).mpr ht⟩, ?_⟩
    dsimp only
    rw [smul_smul, mul_div_cancel₀ b h.ne']
  · refine W.mono (mul_le_mul_of_nonneg_right ht hr) ?_
    simpa only [abs_of_nonneg hb] using W.scale b hu

/-- Truncate the short middle flight. On the long flights the integrand lies
within d of a compact convex set. The error from short flights costs κ times M. -/
theorem double_near {C : Set Y} (hc : IsCompact C) (hv : Convex ℝ C) (hz : 0 ∈ C)
    (W : Balls Y) {t d κ M : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hk : 0 ≤ κ) (hM : 0 ≤ M)
    {f : ℝ → ℝ → Y} (hi : ∀ s ∈ Icc 0 t, IntervalIntegrable (f s) volume 0 s)
    (hshort : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 s, f s r ∈ W.ball M)
    (hlong : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 s, κ ≤ s-r → f s r ∈ C + W.ball d) :
    (∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, f s r) ∈
      t • t • C + W.ball (t * (t*d + κ*M)) := by
  refine integral_near (hc.smul t) (hv.smul t) ⟨0, hz, smul_zero _⟩ W
    (by positivity) ht le_rfl ?_
  intro s hs
  let b := max 0 (s-κ)
  have hb : 0 ≤ b := le_max_left _ _
  have hbs : b ≤ s := max_le hs.1 (sub_le_self s hk)
  have h₁ : (∫ r in (0:ℝ)..b, f s r) ∈ t • C + W.ball (t*d) := by
    rcases hb.eq_or_lt with h|h
    · rw [← h, intervalIntegral.integral_same]
      simpa using Set.add_mem_add (show (0:Y) ∈ t • C from ⟨0, hz, smul_zero _⟩)
        (W.zero (mul_nonneg ht hd))
    apply integral_near hc hv hz W hd hb (hbs.trans hs.2)
    intro r hr
    have hbk : b = s-κ := max_eq_right (by unfold b at h; grind)
    exact hlong s hs r ⟨hr.1, hr.2.trans hbs⟩ (by linarith [hr.2])
  have h₂ : (∫ r in b..s, f s r) ∈ W.ball (κ*M) := by
    apply W.mono (mul_le_mul_of_nonneg_right
      (show s-b ≤ κ by linarith [show s-κ ≤ b from le_max_right _ _]) hM)
    exact W.integral hM hbs fun r hr => hshort s hs r ⟨hb.trans hr.1, hr.2⟩
  have ha := (hi s hs).mono_set (show uIcc 0 b ⊆ uIcc 0 s by
    rw [uIcc_of_le hb, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hbs)
  rw [← intervalIntegral.integral_add_adjacent_intervals ha (ha.symm.trans (hi s hs))]
  obtain ⟨z, hzc, e, he, heq⟩ := h₁
  rw [← heq]
  change z + e + _ ∈ _
  rw [add_assoc]
  exact Set.add_mem_add hzc (W.add he h₂)

variable [NormedSpace ℂ Y]

/-- Single Duhamel formula and local bounds. Outside the half line one can
extend both propagators by their value at zero. -/
structure Evolution (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace ℂ Y] where
  X : Balls Y
  ν : ℝ
  νpos : 0 < ν
  k : ℝ
  knn : 0 ≤ k
  U : ℝ → Y →L[ℂ] Y
  S : ℝ → Y →L[ℂ] Y
  K : Y →L[ℂ] Y
  law : Semigroup.IsContinuousSemigroup (fun t => (S t).toLinearMap)
  freeCont : Continuous (fun p : ℝ × Y => U p.1 p.2)
  strong : ∀ x, Continuous (fun t => S t x)
  duhamel : ∀ t ≥ 0, ∀ x, S t x = U t x + ∫ s in (0:ℝ)..t, U (t-s) (K (S s x))
  embedding : ∃ J ≥ (0:ℝ), ∀ r ≥ 0, ∀ x ∈ X.ball r, ‖x‖ ≤ J*r
  free : ∀ W : Balls Y, W = X ∨ W = ambient Y → ∀ t ≥ 0, ∀ r ≥ 0, ∀ x ∈ W.ball r,
    U t x ∈ W.ball (exp (-ν*t)*r)
  kernel : ∀ W : Balls Y, W = X ∨ W = ambient Y → ∀ r ≥ 0, ∀ x ∈ W.ball r,
    K x ∈ W.ball (k*r)
  bounded : ∀ t ≥ 0, ∃ M ≥ (0:ℝ), ∀ W : Balls Y, W = X ∨ W = ambient Y →
    ∀ s ∈ Icc 0 t, ∀ r ≥ 0, ∀ x ∈ W.ball r, S s x ∈ W.ball (M*r)

namespace Evolution
variable (P : Evolution Y)

def first (t : ℝ) (x : Y) := P.U t x +
  ∫ s in (0:ℝ)..t, P.U (t-s) (P.K (P.U s x))

def term (t : ℝ) (x : Y) (s r : ℝ) :=
  P.U (t-s) (P.K (P.U (s-r) (P.K (P.S r x))))

def second (t : ℝ) (x : Y) :=
  ∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, P.term t x s r

omit [CompleteSpace Y] in
theorem free_apply {f : ℝ → Y} (hf : Continuous f) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun s => P.U (g s) (f s)) :=
  P.freeCont.comp (hg.prodMk hf)

omit [CompleteSpace Y] in
theorem inner_cont (t s : ℝ) (x : Y) : Continuous (P.term t x s) :=
  P.free_apply (P.K.continuous.comp
    (P.free_apply (P.K.continuous.comp (P.strong x))
      (continuous_const.sub continuous_id'))) continuous_const

theorem iterate [IsScalarTower ℝ ℂ Y] {t : ℝ} (ht : 0 ≤ t) (x : Y) :
    P.S t x = P.first t x + P.second t x := by
  let F := fun s : ℝ => P.U (t-s) (P.K (P.S s x))
  let G := fun s : ℝ => P.U (t-s) (P.K (P.U s x))
  have hF : Continuous F :=
    P.free_apply (P.K.continuous.comp (P.strong x)) (continuous_const.sub continuous_id')
  have hG : Continuous G :=
    P.free_apply (P.K.continuous.comp (P.free_apply continuous_const continuous_id'))
      (continuous_const.sub continuous_id')
  have he : P.second t x = ∫ s in (0:ℝ)..t, F s - G s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    let H := fun r : ℝ => P.U (s-r) (P.K (P.S r x))
    have hH : Continuous H :=
      P.free_apply (P.K.continuous.comp (P.strong x)) (continuous_const.sub continuous_id')
    change (∫ r in (0:ℝ)..s, P.U (t-s) (P.K (H r))) = P.U (t-s) (P.K (P.S s x)) - G s
    have hKH : Continuous (fun r => P.K (H r)) := P.K.continuous.comp hH
    unfold G
    rw [(P.U (t-s)).intervalIntegral_comp_comm (hKH.intervalIntegrable 0 s),
      P.K.intervalIntegral_comp_comm (hH.intervalIntegrable 0 s), P.duhamel s hs.1,
      map_add, map_add, add_sub_cancel_left]
  rw [he, intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    P.duhamel t ht]
  change P.U t x + (∫ s in (0:ℝ)..t, F s) =
    P.U t x + (∫ s in (0:ℝ)..t, G s) + _
  abel

def remainderRate (t : ℝ) := (1 + t * P.k) * exp (-P.ν*t)

theorem first_bound {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) {W : Balls Y}
    (hW : W = P.X ∨ W = ambient Y) {x : Y} (hx : x ∈ W.ball r) :
    P.first t x ∈ W.ball (P.remainderRate t * r) := by
  have hk := P.knn
  have h : (∫ s in (0:ℝ)..t, P.U (t-s) (P.K (P.U s x))) ∈
      W.ball ((t-0)*(P.k * exp (-P.ν*t)*r)) := by
    apply W.integral (by positivity) ht
    intro s hs
    have h₁ := P.kernel W hW _ (by positivity) _ (P.free W hW s hs.1 r hr x hx)
    have h₂ := P.free W hW (t-s) (sub_nonneg.mpr hs.2) _ (by positivity) _ h₁
    rwa [show exp (-P.ν*(t-s)) * (P.k * (exp (-P.ν*s)*r)) =
      P.k * exp (-P.ν*t)*r by
        rw [show -P.ν*t = -P.ν*(t-s) + -P.ν*s by ring, Real.exp_add]; ring] at h₂
  unfold first remainderRate
  convert W.add (P.free W hW t ht r hr x hx) h using 2
  ring

omit [CompleteSpace Y] in
theorem free_contraction {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) {W : Balls Y}
    (hW : W = P.X ∨ W = ambient Y) {x : Y} (hx : x ∈ W.ball r) :
    P.U t x ∈ W.ball r := by
  apply W.mono _ (P.free W hW t ht r hr x hx)
  exact mul_le_of_le_one_left hr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.νpos.le) ht))

/-- Approximate only the sandwich between the two outer propagators. The
compact set and X bound may depend on both the cutoff and the time window. -/
def Sandwich : Prop :=
  ∀ t ≥ 0, ∀ d > (0:ℝ), ∀ M ≥ (0:ℝ), ∃ C : Set Y, IsCompact C ∧
    (∃ B ≥ (0:ℝ), C ⊆ P.X.ball B) ∧
    ∀ W : Balls Y, W = P.X ∨ W = ambient Y → ∀ u ∈ Icc d t, ∀ r ≥ 0,
      ∀ y ∈ W.ball r, ‖y‖ ≤ M → P.K (P.U u (P.K y)) ∈ C + W.ball (d*r)

theorem transport_compact {t B : ℝ} (hB : 0 ≤ B) {C : Set Y} (hc : IsCompact C)
    (hX : C ⊆ P.X.ball B) :
    ∃ A : Set Y, IsCompact A ∧ Convex ℝ A ∧ 0 ∈ A ∧ A ⊆ P.X.ball B ∧
      ∀ s ∈ Icc 0 t, ∀ y ∈ C, P.U s y ∈ A := by
  let D := insert (0 : Y)
    ((fun p : ℝ × Y => P.U p.1 p.2) '' (Icc 0 t ×ˢ C))
  have hd : IsCompact D := ((isCompact_Icc.prod hc).image P.freeCont).insert _
  have hs : D ⊆ P.X.ball B := by
    rintro _ (rfl|⟨⟨s,y⟩, ⟨hs,hy⟩, rfl⟩)
    · exact P.X.zero hB
    · exact P.free_contraction hs.1 hB (Or.inl rfl) (hX hy)
  refine ⟨closure (convexHull ℝ D), TotallyBounded.isCompact_of_isClosed
    hd.totallyBounded.convexHull.closure isClosed_closure, (convex_convexHull ℝ D).closure,
    subset_closure (subset_convexHull ℝ D (mem_insert _ _)),
    closure_minimal (convexHull_min hs (P.X.convex B)) (P.X.closed B), ?_⟩
  intro s hs y hy
  exact subset_closure (subset_convexHull ℝ D
    (Or.inr ⟨(s,y), ⟨hs,hy⟩, rfl⟩))

/-- Simultaneous Y compact approximation and X smoothing with arbitrarily
small error on either scale. No norm measurability of an X orbit is needed. -/
def Approximation : Prop :=
  ∀ {t ε : ℝ}, 0 ≤ t → 0 < ε →
    ∃ C : Set Y, IsCompact C ∧ (∃ B ≥ (0:ℝ), C ⊆ P.X.ball B) ∧
      ∀ W : Balls Y, W = P.X ∨ W = ambient Y → ∀ R ≥ 0, ∀ x ∈ W.ball R,
        ‖x‖ ≤ 1 → P.second t x ∈ C + W.ball (ε*R)

theorem approximation (h : P.Sandwich) : P.Approximation := by
  intro t ε ht he
  obtain ⟨M,hM,hS⟩ := P.bounded t ht
  have hk := P.knn
  let L := t * (t*M + P.k*(P.k*M))
  have hL : 0 ≤ L := by unfold L; positivity
  let d := ε / (L+1)
  have hd : 0 < d := by unfold d; positivity
  have hsmall : d * L ≤ ε := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le)
    exact (div_mul_cancel₀ ε (by positivity : L+1 ≠ 0)).le
  obtain ⟨C,hc,⟨B,hB,hX⟩,hcut⟩ := h t ht d hd M hM
  obtain ⟨A,ha,hv,hz,hAX,hU⟩ := P.transport_compact (t:=t) hB hc hX
  refine ⟨t • t • A,(ha.smul t).smul t,⟨t*(t*B),by positivity,?_⟩,?_⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simpa only [abs_of_nonneg ht] using P.X.scale t (P.X.scale t (hAX hx))
  intro W hW R hR x hx hy
  have hs : t * (t*(d*(M*R)) + d*(P.k*(P.k*(M*R)))) ≤ ε*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hsmall hR)
    unfold L
    exact le_of_eq (by ring)
  refine Set.add_subset_add_left (W.mono hs) ?_
  refine double_near ha hv hz W ht (by positivity) hd.le (by positivity)
    (fun s _ => (P.inner_cont t s x).intervalIntegrable _ _) ?_ ?_
  · intro s hs' r hr
    have h₀ := hS W hW r ⟨hr.1, hr.2.trans hs'.2⟩ R hR x hx
    have h₁ := P.kernel W hW _ (by positivity) _ h₀
    have h₂ := P.free_contraction (sub_nonneg.mpr hr.2) (by positivity) hW h₁
    have h₃ := P.kernel W hW _ (by positivity) _ h₂
    exact P.free_contraction (sub_nonneg.mpr hs'.2) (by positivity) hW h₃
  · intro s hs' r hr hr'
    have hrT : r ∈ Icc 0 t := ⟨hr.1, hr.2.trans hs'.2⟩
    have h₀ := hS W hW r hrT R hR x hx
    have h₁ : ‖P.S r x‖ ≤ M*1 := hS (ambient Y) (Or.inr rfl) r hrT 1 zero_le_one x hy
    obtain ⟨z,hz',e,he',heq⟩ := hcut W hW (s-r)
      ⟨hr', (sub_le_self s hr.1).trans hs'.2⟩ _ (by positivity) _ h₀ (by simpa using h₁)
    unfold term
    rw [← heq, map_add]
    exact Set.add_mem_add (hU _ ⟨sub_nonneg.mpr hs'.2, sub_le_self t hs'.1⟩ _ hz')
      (P.free_contraction (sub_nonneg.mpr hs'.2) (by positivity) hW he')

theorem compact_second (h : P.Approximation) {t : ℝ} (ht : 0 ≤ t) :
    IsCompactOperator (P.second t) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ zero_lt_one,
    TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨C,hc,_,ha⟩ := h ht (half_pos he)
  obtain ⟨D,hd,hD⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded _ (half_pos he)
  refine ⟨D,hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hn : ‖x‖ ≤ 1 := by simpa using hx
  obtain ⟨y,hy,z,hz,heq⟩ := ha (ambient Y) (Or.inr rfl) 1 zero_le_one x hn hn
  obtain ⟨w,hw,hw'⟩ := mem_iUnion₂.mp (hD hy)
  refine mem_iUnion₂.mpr ⟨w,hw,Metric.mem_ball.mpr ?_⟩
  have hh : ‖z‖ ≤ ε/2*1 := hz
  rw [← heq]
  change dist (y+z) w < ε
  apply lt_of_le_of_lt (dist_triangle _ y _)
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith [Metric.mem_ball.mp hw']

/-- The cutoff hypothesis concerns a single kernel and its separated sandwich.
Only the sandwich needs to regularize in position. -/
def Cutoffs : Prop :=
  ∀ δ > (0:ℝ), ∃ L : Y →L[ℂ] Y,
    (∀ W : Balls Y, W = P.X ∨ W = ambient Y → ∀ r ≥ 0, ∀ y ∈ W.ball r,
      P.K y - L y ∈ W.ball (δ*r)) ∧
    ∀ t ≥ 0, ∀ κ > (0:ℝ), ∀ M ≥ (0:ℝ), ∃ C : Set Y, IsCompact C ∧
      (∃ B ≥ (0:ℝ), C ⊆ P.X.ball B) ∧
      ∀ u ∈ Icc κ t, ∀ y : Y, ‖y‖ ≤ M → L (P.U u (L y)) ∈ C

omit [CompleteSpace Y] in
theorem sandwich_error {δ d : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hδ₂ : δ * (2*P.k+1) ≤ d) {L : Y →L[ℂ] Y}
    (hdiff : ∀ W : Balls Y, W = P.X ∨ W = ambient Y → ∀ r ≥ 0, ∀ y ∈ W.ball r,
      P.K y - L y ∈ W.ball (δ*r))
    {W : Balls Y} (hW : W = P.X ∨ W = ambient Y) {u : ℝ} (hu' : 0 ≤ u)
    {r : ℝ} (hr : 0 ≤ r) {y : Y} (hy : y ∈ W.ball r) :
    P.K (P.U u (P.K y)) - L (P.U u (L y)) ∈ W.ball (d*r) := by
  have hk := P.knn
  have hLb {a : ℝ} (ha : 0 ≤ a) {z : Y} (hz : z ∈ W.ball a) :
      L z ∈ W.ball ((P.k+1)*a) := by
    have hb := W.add (P.kernel W hW a ha z hz)
      (W.scale (-1) (hdiff W hW a ha z hz))
    rw [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel, abs_neg, abs_one, one_mul] at hb
    exact W.mono (by nlinarith [mul_le_mul_of_nonneg_right hδ₁ ha]) hb
  have h₁ := hdiff W hW _ (by positivity) _
    (P.free_contraction hu' (by positivity) hW (P.kernel W hW r hr y hy))
  have h₂ := hLb (by positivity)
    (P.free_contraction hu' (by positivity) hW (hdiff W hW r hr y hy))
  convert W.mono (show δ*(P.k*r) + (P.k+1)*(δ*r) ≤ d*r by
    linarith only [mul_le_mul_of_nonneg_right hδ₂ hr]) (W.add h₁ h₂) using 1
  rw [map_sub,map_sub]
  abel

omit [CompleteSpace Y] in
theorem sandwich_of_cutoffs (h : P.Cutoffs) : P.Sandwich := by
  intro t ht d hd M hM
  have hk := P.knn
  let δ := min 1 (d / (2*P.k+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ * (2*P.k+1) ≤ d :=
    (le_div_iff₀ (by positivity : 0 < 2*P.k+1)).mp (min_le_right _ _)
  obtain ⟨L, hdiff, hreg⟩ := h δ hδ
  obtain ⟨C,hC,hX,hL⟩ := hreg t ht d hd M hM
  refine ⟨C,hC,hX,?_⟩
  intro W hW u hu r hr y hy hy'
  exact ⟨_,hL u hu y hy',_,P.sandwich_error hδ hδ₁ hδ₂ hdiff hW (hd.le.trans hu.1) hr hy,
    add_sub_cancel _ _⟩

/-- The entire one-step smoothing estimate. W may be X or Y. -/
def Step (t δ B : ℝ) : Prop :=
  ∀ W : Balls Y, W = P.X ∨ W = ambient Y → ∀ R ≥ 0, ∀ A ≥ 0,
    ∀ x ∈ W.ball R, ‖x‖ ≤ A → P.S t x ∈ P.X.ball (B*A) + W.ball (δ*R)

theorem smoothing [IsScalarTower ℝ ℂ Y] (h : P.Approximation) {t δ : ℝ} (ht : 0 ≤ t)
    (hd : P.remainderRate t < δ) : ∃ B ≥ 0, P.Step t δ B := by
  obtain ⟨C,_,⟨B,hB,hC⟩,hb⟩ := h ht (sub_pos.mpr hd)
  refine ⟨B,hB,?_⟩
  intro W hW R hR A hA x hx hy
  rcases hA.eq_or_lt with rfl|ha
  · have hk := P.knn
    have hδ : 0 ≤ δ := le_trans (by unfold remainderRate; positivity) hd.le
    rw [norm_le_zero_iff.mp hy,map_zero]
    simpa using Set.add_mem_add (P.X.zero (mul_nonneg hB (le_refl 0)))
      (W.zero (mul_nonneg hδ hR))
  let z := A⁻¹ • x
  have hz : z ∈ W.ball (A⁻¹ * R) := by
    simpa only [abs_of_pos (inv_pos.mpr ha)] using W.scale A⁻¹ hx
  have hzn : ‖z‖ ≤ 1 := by
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_le_one_of_le₀ hy ha.le
  obtain ⟨v,hv,e,he,heq⟩ := hb W hW _ (by positivity) z hz hzn
  have hfirst := P.first_bound ht (by positivity) hW hz
  have he' : P.first t z + e ∈ W.ball (δ * (A⁻¹ * R)) := by
    apply W.mono _ (W.add hfirst he)
    exact le_of_eq (by ring)
  have hv' := P.X.scale A (hC hv)
  have he'' := W.scale A he'
  rw [abs_of_pos ha, mul_comm] at hv'
  rw [abs_of_pos ha, show A * (δ * (A⁻¹ * R)) = δ * R by field_simp] at he''
  refine ⟨_,hv',_,he'',?_⟩
  change A • v + A • (P.first t z + e) = P.S t x
  change v + e = P.second t z at heq
  rw [← smul_add, add_left_comm, heq, ← P.iterate ht]
  change A • (P.S t).restrictScalars ℝ z = (P.S t).restrictScalars ℝ x
  rw [← map_smul]
  simp [z, smul_smul, ha.ne']

omit [CompleteSpace Y] in
theorem remainder_small {b : ℝ} (hb : b < P.ν) :
    Tendsto (fun t => P.remainderRate t * exp (b*t)) atTop (𝓝 0) := by
  have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ (sub_pos.mpr hb)
  have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (sub_pos.mpr hb)
  have h := h₀.add (h₁.const_mul P.k)
  simp only [Real.rpow_zero, one_mul, Real.rpow_one, mul_zero, add_zero] at h
  refine h.congr fun t => ?_
  unfold remainderRate
  rw [mul_assoc, ← Real.exp_add, show -P.ν*t + b*t = -(P.ν-b)*t by ring]
  ring

theorem step_exists [IsScalarTower ℝ ℂ Y] (h : P.Approximation)
    {b D : ℝ} (hb : b < P.ν) (hD : 0 < D) :
    ∃ t > (0:ℝ), ∃ δ > (0:ℝ), δ * (D * exp (b*t)) ≤ 1/2 ∧ ∃ B ≥ 0, P.Step t δ B := by
  have hc := (P.remainder_small hb).mul_const D
  rw [zero_mul] at hc
  obtain ⟨t,ht,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  let δ := (1/2)/(D * exp (b*t))
  have he : P.remainderRate t < δ := by
    apply (lt_div_iff₀ (by positivity : 0 < D * exp (b*t))).mpr
    rwa [mul_comm D, ← mul_assoc]
  exact ⟨t,ht,δ,by unfold δ; positivity,(div_mul_cancel₀ _ (by positivity :
    D * exp (b*t) ≠ 0)).le,P.smoothing h ht.le he⟩

omit [CompleteSpace Y] in
/-- A bounded backward orbit can be approximated with a uniform X bound
and a geometrically vanishing Y error. -/
theorem slow_approx {t δ B G : ℝ} (hd : 0 ≤ δ) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hs : P.Step t δ B) (hc : δ*G ≤ 1/2) {E : Set Y}
    (back : ∀ x ∈ E, ∃ y ∈ E, P.S t y = x ∧ ‖y‖ ≤ G * ‖x‖)
    (n : ℕ) (x : Y) (hx : x ∈ E) :
    ∃ z ∈ P.X.ball (6*B*G*‖x‖), ‖x-z‖ ≤ (1/2:ℝ)^n * ‖x‖ := by
  induction n generalizing x with
  | zero => exact ⟨0,P.X.zero (by positivity),by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,hyx,hy'⟩ := back x hx
    obtain ⟨z,hz,herr⟩ := ih y hy
    have he : ‖y-z‖ ≤ ‖y‖ := herr.trans (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num)))
    have hzn : ‖z‖ ≤ 2*‖y‖ := by
      linarith [show ‖z‖ ≤ ‖y‖ + ‖y-z‖ by simpa using norm_sub_le y (y-z)]
    obtain ⟨p,hp,q,hq,hpq⟩ := hs P.X (Or.inl rfl) _ (by positivity) _ (by positivity)
      z hz hzn
    obtain ⟨u,hu,v,hv,huv⟩ := hs (ambient Y) (Or.inr rfl) ((1/2:ℝ)^n * ‖y‖)
      (by positivity) ‖y‖ (norm_nonneg _) (y-z) herr he
    refine ⟨p+q+u,P.X.mono ?_ (P.X.add (P.X.add hp hq) hu),?_⟩
    · calc
        _ = (3*B + 6*B*(δ*G))*‖y‖ := by ring
        _ ≤ (3*B + 6*B*(1/2))* (G*‖x‖) := by gcongr
        _ = _ := by ring
    · change p+q = P.S t z at hpq
      change u+v = P.S t (y-z) at huv
      have hsub : x - (p+q+u) = v := by
        rw [map_sub,hyx] at huv
        rw [hpq, ← sub_sub, ← huv]
        abel
      rw [hsub]
      calc
        ‖v‖ ≤ δ*((1/2:ℝ)^n * ‖y‖) := hv
        _ ≤ δ*((1/2:ℝ)^n * (G*‖x‖)) := by gcongr
        _ = (1/2:ℝ)^n * (δ*G) * ‖x‖ := by ring
        _ ≤ (1/2:ℝ)^n * (1/2) * ‖x‖ := by gcongr
        _ = _ := by rw [pow_succ]

/-- The slow spectral subspace embeds continuously in X. This replaces
Duhamel from minus infinity by a finite-step argument on the same two norms. -/
theorem slow_X [IsScalarTower ℝ ℂ Y] (h : P.Approximation)
    {a D : ℝ} (ha : a < P.ν) (hD : 0 < D) {E : Set Y}
    (back : ∀ t ≥ 0, ∀ x ∈ E, ∃ y ∈ E, P.S t y = x ∧ ‖y‖ ≤ D*exp (a*t)*‖x‖) :
    ∃ A ≥ (0:ℝ), ∀ x ∈ E, x ∈ P.X.ball (A * ‖x‖) := by
  obtain ⟨t,ht,δ,hd,hc,B,hB,hs⟩ := P.step_exists h ha hD
  refine ⟨6*B*(D*exp (a*t)), by positivity, ?_⟩
  intro x hx
  rw [← (P.X.closed _).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ‖x‖
  rw [zero_mul] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  obtain ⟨z,hz,herr⟩ := P.slow_approx hd.le hB (by positivity) hs hc (back t ht.le) n x hx
  exact ⟨z,hz, by rw [dist_eq_norm]; exact herr.trans_lt hn⟩

/-- Propagate a Y estimate on a forward orbit to X with the same rate. -/
theorem fast_X [IsScalarTower ℝ ℂ Y] (h : P.Approximation)
    {b A H : ℝ} (hb : 0 ≤ b) (hb' : b < P.ν) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C ≥ (0:ℝ), ∀ R ≥ 0, ∀ x ∈ P.X.ball (A*R),
      (∀ s ≥ 0, ‖P.S s x‖ ≤ H*exp (-b*s)*R) →
      ∀ s ≥ 0, P.S s x ∈ P.X.ball (C*exp (-b*s)*R) := by
  obtain ⟨t,ht,δ,hd,hc,B,hB,hstep⟩ := P.step_exists h hb' zero_lt_one
  rw [one_mul] at hc
  obtain ⟨M,hM,hS⟩ := P.bounded t ht.le
  let C := (M*A + 2*B*H)*exp (b*t)
  have hC : 0 ≤ C := by unfold C; positivity
  have hclose : (B*H + δ*C)*exp (b*t) ≤ C := by
    have h₁ : B*H*exp (b*t) ≤ C/2 := by
      unfold C
      linarith only [show 0 ≤ M*A*exp (b*t) by positivity]
    linarith only [h₁,mul_le_mul_of_nonneg_left hc hC]
  refine ⟨C,hC,?_⟩
  intro R hR x hx hy s hs
  obtain ⟨n,hn⟩ := exists_nat_gt (s/t)
  have hn' := (div_lt_iff₀ ht).mp hn
  clear hn
  induction n generalizing s with
  | zero => simp at hn'; linarith
  | succ n ih =>
    by_cases hst : s ≤ t
    · have hh := hS P.X (Or.inl rfl) s ⟨hs,hst⟩ _ (by positivity) x hx
      refine P.X.mono ?_ hh
      have h₁ : 1 ≤ exp (b*t)*exp (-b*s) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [mul_le_mul_of_nonneg_left hst hb]
      calc
        _ = M*A*1*R := by ring
        _ ≤ (M*A+2*B*H)*(exp (b*t)*exp (-b*s))*R := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
        _ = _ := by unfold C; ring
    · have hu := sub_nonneg.mpr (le_of_not_ge hst)
      have hprev := ih (s-t) hu (by push_cast at hn'; linarith)
      obtain ⟨z,hz,e,he,heq⟩ := hstep P.X (Or.inl rfl) _ (by positivity) _ (by positivity)
        _ hprev (hy _ hu)
      have heq' : z+e = P.S s x := by
        change z+e = P.S t (P.S (s-t) x) at heq
        exact heq.trans ((P.law.add t (s-t) ht.le hu x).symm.trans
          (by rw [add_sub_cancel]; rfl))
      rw [← heq']
      refine P.X.mono ?_ (P.X.add hz he)
      calc
        _ = (B*H + δ*C)*exp (b*t)*exp (-b*s)*R := by
          rw [show -b*(s-t) = b*t + -b*s by ring, Real.exp_add]; ring
        _ ≤ _ := by gcongr

def firstOp [SMulCommClass ℝ ℂ Y] (t : ℝ) (ht : 0 ≤ t) : Y →L[ℂ] Y :=
  let f : Y →ₗ[ℂ] Y := {
    toFun := P.first t
    map_add' := by
      intro x y
      have hf (z : Y) : Continuous (fun s => P.U (t-s) (P.K (P.U s z))) :=
        P.free_apply (P.K.continuous.comp (P.free_apply continuous_const continuous_id'))
          (continuous_const.sub continuous_id')
      simp only [first, map_add, intervalIntegral.integral_add
        ((hf x).intervalIntegrable 0 t) ((hf y).intervalIntegrable 0 t)]
      abel
    map_smul' := by
      intro a x
      simp only [first, map_smul, RingHom.id_apply,intervalIntegral.integral_smul,smul_add] }
  f.mkContinuous (P.remainderRate t) fun x =>
    P.first_bound ht (norm_nonneg _) (Or.inr rfl) (le_refl ‖x‖)

theorem compact_difference [IsScalarTower ℝ ℂ Y] [SMulCommClass ℝ ℂ Y]
    (h : P.Approximation) {t : ℝ} (ht : 0 ≤ t) :
    IsCompactOperator (P.S t - P.firstOp t ht) := by
  have he : ⇑(P.S t - P.firstOp t ht) = P.second t := by
    funext x
    change P.S t x - P.first t x = _
    rw [P.iterate ht, add_sub_cancel_left]
  rw [he]
  exact P.compact_second h ht

/-- Testing the essential growth bound at any rate below ν by an actual
compact linear perturbation, including the smallness of the operator norm. -/
theorem essential_growth [IsScalarTower ℝ ℂ Y] [SMulCommClass ℝ ℂ Y]
    (h : P.Approximation) {b : ℝ} (hb : b < P.ν) :
    ∀ᶠ t in atTop, ∃ K : Y →L[ℂ] Y, IsCompactOperator K ∧ ‖P.S t - K‖ < exp (-b*t) := by
  filter_upwards [eventually_ge_atTop 0, (P.remainder_small hb).eventually
    (gt_mem_nhds zero_lt_one)] with t ht hs
  refine ⟨_,P.compact_difference h ht,?_⟩
  rw [sub_sub_cancel]
  have hk := P.knn
  apply lt_of_le_of_lt (show ‖P.firstOp t ht‖ ≤ P.remainderRate t from
    (P.firstOp t ht).opNorm_le_bound (by unfold remainderRate; positivity)
      (fun x => P.first_bound ht (norm_nonneg _) (Or.inr rfl) (le_refl ‖x‖)))
  rw [neg_mul, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
  exact hs

end Evolution

omit [NormedSpace ℝ Y] in
/-- Pure Banach algebra step. The strict spectral radius estimate is obtained
from pointwise information by compactness of the spectrum. -/
theorem powers (A : Y →L[ℂ] Y) {r : ℝ}
    (hs : ∀ z ∈ spectrum ℂ A, ‖z‖ < exp r) :
    ∃ D > (0:ℝ), ∀ n : ℕ, ∀ x : Y, ‖(A^n) x‖ ≤ D * exp (r*n) * ‖x‖ := by
  rcases subsingleton_or_nontrivial (Y →L[ℂ] Y) with h|h
  · refine ⟨1,zero_lt_one,fun n x => ?_⟩
    rw [Subsingleton.elim (A^n) 0]
    change ‖(0:Y)‖ ≤ _
    rw [norm_zero]
    positivity
  have hρ : spectralRadius ℂ A < ENNReal.ofReal (exp r) := by
    refine spectralRadius_lt_of_forall_lt_of_nonempty (spectrum.nonempty A) ?_
    intro z hz
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr (hs z hz)
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hρ
  obtain ⟨D,hD,hp⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A
    ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hρ)
  refine ⟨D,hD,fun n x => ?_⟩
  rw [mul_comm r,Real.exp_natCast_mul]
  exact ((A^n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _))

open ExactFluid.Spectrum

def Splitting.fast {S : CFlow} {γ : ℝ} (Q : Splitting S γ) : Space →L[ℂ] Space :=
  (S 1).comp (1 - Q.proj)

/-- Spectral decomposition for a quasi-compact C₀-semigroup.
See `rieszTheorem_of_singleOperatorRiesz` in RieszReduction.
It asserts finiteness, the Riesz decomposition and spectral mapping outside
the essential disk. No exponential estimates on powers or orbits are assumed. -/
def RieszTheorem : Prop :=
  ∀ (S : CFlow) (bar γ : ℝ), Semigroup.IsContinuousSemigroup (flow S) →
    (∃ t > (0:ℝ), ∃ K : Space →L[ℂ] Space, IsCompactOperator K ∧
      ‖S t - K‖ < exp (-bar*t)) →
    cut (flow S) bar γ →
    (upperSpectrum (flow S) bar).Finite ∧
    ∃ Q : Splitting S γ,
      (∀ z ∈ spectrum ℂ Q.J, z ≠ 0 → ∃ w : ℂ,
        eigen (flow S) w ∧ -γ < w.re ∧ z = Complex.exp (-w)) ∧
      (∀ z ∈ spectrum ℂ Q.fast, exp (-bar) < ‖z‖ → ∃ w : ℂ,
        eigen (flow S) w ∧ w.re ≤ -γ ∧ z = Complex.exp w)

namespace Splitting

variable {S : CFlow} {γ : ℝ} (Q : Splitting S γ)

include Q in
theorem invariant {t : ℝ} (ht : 0 ≤ t) {x : Space}
    (hx : x ∈ slowSpace (flow S) γ) : S t x ∈ slowSpace (flow S) γ := by
  have h := Q.mem (S t x)
  rwa [Q.comm t ht x, Q.fix x hx] at h

theorem pow_inv (h : Semigroup.IsContinuousSemigroup (flow S)) (n : ℕ)
    {x : Space} (hx : x ∈ slowSpace (flow S) γ) :
    (Q.J ^ n) x ∈ slowSpace (flow S) γ ∧ S n ((Q.J ^ n) x) = x ∧
    (Q.J ^ n) (S n x) = x := by
  induction n with
  | zero =>
    have h₀ : S 0 x = x := h.zero x
    simp [h₀,hx]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ']
      exact Q.inv_mem _
    · rw [pow_succ', Nat.cast_succ]
      change S (n+1) (Q.J ((Q.J ^ n) x)) = x
      have he : ∀ y, S (n+1) y = S n (S 1 y) := h.add n 1 hn zero_le_one
      rw [he,Q.right,Q.fix _ ih.1,ih.2.1]
    · rw [pow_succ, Nat.cast_succ, add_comm]
      have he : S (1+n) x = S 1 (S n x) := h.add 1 n zero_le_one hn x
      rw [he]
      change (Q.J ^ n) (Q.J (S 1 (S n x))) = x
      rw [Q.left,Q.fix _ (Q.invariant hn hx),ih.2.2]

theorem pow_fast (h : Semigroup.IsContinuousSemigroup (flow S)) (n : ℕ) {x : Space}
    (hx : Q.proj x = 0) : (Q.fast ^ n) x = S n x := by
  induction n with
  | zero =>
    have h₀ : S 0 x = x := h.zero x
    simp [h₀]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    rw [pow_succ', Nat.cast_succ, add_comm]
    change S 1 ((Q.fast ^ n) x - Q.proj ((Q.fast ^ n) x)) = _
    rw [ih,Q.comm _ hn,hx,map_zero,sub_zero]
    exact (h.add 1 n zero_le_one hn x).symm

/-- Interpolation using a forward fractional flight after an inverse
integer power. This defines the negative time map on the range of Q. -/
def backward (t : ℝ) : Space →L[ℂ] Space :=
  (S (⌈t⌉₊ - t)).comp (Q.J ^ ⌈t⌉₊)

theorem backward_spec (h : Semigroup.IsContinuousSemigroup (flow S))
    {t : ℝ} (ht : 0 ≤ t) {x : Space} (hx : x ∈ slowSpace (flow S) γ) :
    Q.backward t x ∈ slowSpace (flow S) γ ∧ S t (Q.backward t x) = x ∧
      Q.backward t (S t x) = x := by
  let n := ⌈t⌉₊
  have hr : 0 ≤ (n:ℝ)-t := sub_nonneg.mpr (Nat.le_ceil _)
  have he (z : Space) : S t (S (n-t) z) = S n z := by
    have H : S (t+(n-t)) z = S t (S (n-t) z) := h.add _ _ ht hr z
    rwa [add_sub_cancel, eq_comm] at H
  refine ⟨Q.invariant hr (Q.pow_inv h n hx).1, (he _).trans (Q.pow_inv h n hx).2.1, ?_⟩
  have hu := Q.pow_inv h n (Q.invariant ht hx)
  have hz : S n (Q.backward t (S t x)) = S n x := by
    have hc (z : Space) : S n (S (n-t) z) = S (n-t) (S n z) :=
      (h.add n (n-t) (Nat.cast_nonneg _) hr z).symm.trans
        (by rw [add_comm]; exact h.add _ _ hr (Nat.cast_nonneg _) z)
    change S n (S (n-t) ((Q.J ^ n) (S t x))) = _
    rw [hc,hu.2.1]
    have H : S ((n-t)+t) x = S (n-t) (S t x) := h.add _ _ hr ht x
    rwa [sub_add_cancel, eq_comm] at H
  have hmem : Q.backward t (S t x) ∈ slowSpace (flow S) γ := Q.invariant hr hu.1
  rw [← (Q.pow_inv h n hmem).2.2,hz,(Q.pow_inv h n hx).2.2]

end Splitting

namespace Evolution
variable (P : Evolution Space) {γ : ℝ} (Q : Splitting P.S γ)

theorem small_times :
    ∃ M > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖P.S t x‖ ≤ M*‖x‖ := by
  obtain ⟨M,hM,h⟩ := P.bounded 1 zero_le_one
  refine ⟨M+1, by positivity, ?_⟩
  intro t ht x
  exact le_trans (show ‖P.S t x‖ ≤ M*‖x‖ from
    h (ambient Space) (Or.inr rfl) t ht ‖x‖ (norm_nonneg _) x (le_refl ‖x‖))
      (by gcongr; linarith)

theorem slow_Y {a : ℝ} (ha : 0 < a)
    (hs : ∀ z ∈ spectrum ℂ Q.J, ‖z‖ < exp a) :
    ∃ D > (0:ℝ), ∀ t ≥ 0, ∀ x : Space, ‖Q.backward t x‖ ≤ D*exp (a*t)*‖x‖ := by
  obtain ⟨M,hM,h⟩ := P.small_times
  obtain ⟨D,hD,hp⟩ := powers Q.J hs
  refine ⟨M*D*exp a, by positivity, ?_⟩
  intro t ht x
  have hu := Nat.ceil_lt_add_one ht
  calc
    _ ≤ M * ‖(Q.J ^ ⌈t⌉₊) x‖ :=
      h _ ⟨sub_nonneg.mpr (Nat.le_ceil _), by linarith⟩ _
    _ ≤ M * (D*exp (a*⌈t⌉₊)*‖x‖) := by gcongr; exact hp _ _
    _ ≤ M * (D*exp (a*(t+1))*‖x‖) := by gcongr
    _ = _ := by rw [mul_add,mul_one,Real.exp_add]; ring

theorem fast_Y {b : ℝ} (hb : 0 < b)
    (hs : ∀ z ∈ spectrum ℂ Q.fast, ‖z‖ < exp (-b)) :
    ∃ D > (0:ℝ), ∀ t ≥ 0, ∀ x, Q.proj x = 0 →
      ‖P.S t x‖ ≤ D*exp (-b*t)*‖x‖ := by
  obtain ⟨M,hM,h⟩ := P.small_times
  obtain ⟨D,hD,hp⟩ := powers Q.fast hs
  refine ⟨M*D*exp b, by positivity, ?_⟩
  intro t ht x hx
  have hu := Nat.lt_floor_add_one t
  let n := ⌊t⌋₊
  have hr : t - n ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht), by unfold n; linarith⟩
  have he : P.S ((t-n)+n) x = P.S (t-n) (P.S n x) :=
    P.law.add _ _ hr.1 (Nat.cast_nonneg n) x
  rw [sub_add_cancel, ← Q.pow_fast P.law n hx] at he
  rw [he]
  calc
    _ ≤ M * ‖(Q.fast ^ n) x‖ := h _ hr _
    _ ≤ M * (D*exp (-b*n)*‖x‖) := by gcongr; exact hp _ _
    _ ≤ M * (D*exp (b + -b*t)*‖x‖) := by
      gcongr
      linarith only [mul_le_mul_of_nonneg_left hr.2 hb.le]
    _ = _ := by rw [Real.exp_add]; ring

end Evolution

/-- Homogeneous estimates of Lemma 2.3. The X ball notation works also
when only the class of essentially bounded representatives is available. -/
structure Estimates (P : Evolution Space) {γ : ℝ} (Q : Splitting P.S γ) (a b : ℝ) : Prop where
  backward : ∃ D > (0:ℝ), ∀ t ≥ 0, ∀ x : Space, ‖Q.backward t x‖ ≤ D*exp (a*t)*‖x‖
  forward : ∃ H > (0:ℝ), ∀ t ≥ 0, ∀ x, Q.proj x = 0 →
    ‖P.S t x‖ ≤ H * exp (-b*t)*‖x‖
  regular : ∃ A ≥ (0:ℝ), ∀ x ∈ slowSpace (flow P.S) γ, x ∈ P.X.ball (A*‖x‖)
  projection : ∃ C ≥ (0:ℝ), ∀ R ≥ 0, ∀ x ∈ P.X.ball R, Q.proj x ∈ P.X.ball (C*R)
  decay : ∃ C ≥ (0:ℝ), ∀ t ≥ 0, ∀ R ≥ 0, ∀ x ∈ P.X.ball R,
    P.S t (x - Q.proj x) ∈ P.X.ball (C * exp (-b*t) * R)

namespace Evolution
variable (P : Evolution Space) {γ : ℝ} (Q : Splitting P.S γ)

theorem lift_estimates (h : P.Approximation) {a b : ℝ}
    (ha : 0 < a) (ha' : a < P.ν) (hb : 0 < b) (hb' : b < P.ν)
    (hs : ∀ z ∈ spectrum ℂ Q.J, ‖z‖ < exp a)
    (hf : ∀ z ∈ spectrum ℂ Q.fast, ‖z‖ < exp (-b)) :
    Estimates P Q a b := by
  obtain ⟨D,hD,hslow⟩ := P.slow_Y Q ha hs
  obtain ⟨H,hH,hfast⟩ := P.fast_Y Q hb hf
  have back : ∀ t ≥ 0, ∀ x ∈ slowSpace (flow P.S) γ,
      ∃ y ∈ slowSpace (flow P.S) γ, P.S t y = x ∧ ‖y‖ ≤ D*exp (a*t)*‖x‖ := by
    intro t ht x hx
    obtain ⟨hmem,hinv,_⟩ := Q.backward_spec P.law ht hx
    exact ⟨Q.backward t x,hmem,hinv,hslow t ht x⟩
  obtain ⟨A,hA,hreg⟩ := P.slow_X h ha' hD back
  obtain ⟨J,hJ,hj⟩ := P.embedding
  let L := A*‖Q.proj‖*J
  have hL : 0 ≤ L := by unfold L; positivity
  have hp : ∀ R ≥ 0, ∀ x ∈ P.X.ball R, Q.proj x ∈ P.X.ball (L*R) := by
    intro R hR x hx
    refine P.X.mono ?_ (hreg _ (Q.mem x))
    calc
      _ ≤ A*(‖Q.proj‖*(J*R)) := by
        gcongr
        exact (Q.proj.le_opNorm x).trans (mul_le_mul_of_nonneg_left
          (hj R hR x hx) (norm_nonneg _))
      _ = _ := by unfold L; ring
  refine ⟨⟨D,hD,hslow⟩,⟨H,hH,hfast⟩,⟨A,hA,hreg⟩,⟨L,hL,hp⟩,?_⟩
  obtain ⟨C,hC,hF⟩ := P.fast_X h hb.le hb' (show 0 ≤ 1+L by positivity)
    (show 0 ≤ H*J*(1+L) by positivity)
  refine ⟨C,hC,?_⟩
  intro t ht R hR x hx
  have hd : x - Q.proj x ∈ P.X.ball ((1+L)*R) := by
    have hm := P.X.add hx (P.X.scale (-1) (hp R hR x hx))
    rwa [abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg,
      show R + L*R = (1+L)*R by ring] at hm
  apply hF R hR _ hd _ t ht
  intro s hs'
  apply (hfast s hs' _ (by rw [map_sub,Q.fix _ (Q.mem x),sub_self])).trans
  calc
    _ ≤ H * exp (-b*s) * (J*((1+L)*R)) :=
      mul_le_mul_of_nonneg_left (hj _ (by positivity) _ hd) (by positivity)
    _ = _ := by ring

/-- Lemma 2.3 through the homogeneous estimates. The spectral
input here is RieszTheorem. The linear flow used by Spectrum is exactly
the flow underlying P.S. -/
theorem split (riesz : RieszTheorem) (h : P.Approximation) {bar : ℝ}
    (hbar : bar < P.ν) (hc : cut (flow P.S) bar γ) :
    (upperSpectrum (flow P.S) bar).Finite ∧
    ∃ (Q : Splitting P.S γ) (a b : ℝ),
      0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧ Estimates P Q a b := by
  obtain ⟨t,ht,hK⟩ := ((eventually_gt_atTop (0:ℝ)).and (P.essential_growth h hbar)).exists
  obtain ⟨hfin,Q,hJ,hF⟩ := riesz P.S bar γ P.law ⟨t,ht,hK⟩ hc
  obtain ⟨a,b,ha,hag,hgb,hb,hs,hf⟩ := gap hfin hc
  refine ⟨hfin,Q,a,b,ha,hag,hgb,hb,P.lift_estimates Q h ha (by linarith)
    (by linarith) (by linarith) ?_ ?_⟩
  · intro z hz
    by_cases hzero : z = 0
    · simpa [hzero] using exp_pos a
    obtain ⟨w,hw,hw',rfl⟩ := hJ z hz hzero
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_exp.mpr (hs w hw hw')
  · intro z hz
    rcases le_or_gt ‖z‖ (exp (-bar)) with hl|hl
    · exact hl.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hb))
    obtain ⟨w,hw,hw',rfl⟩ := hF z hz hl
    rw [Complex.norm_exp]
    exact Real.exp_lt_exp.mpr (by linarith [hf w hw hw'])

end Evolution

end ExactFluid.SpectralSplit
end
