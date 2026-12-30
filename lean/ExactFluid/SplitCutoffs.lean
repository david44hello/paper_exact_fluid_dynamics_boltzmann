-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitConvolution

@[expose] public section
noncomputable section
namespace ExactFluid.SplitBridge
open MeasureTheory Set Filter Topology MemoryPDE SplitProjection
open scoped ENNReal RealInnerProductSpace
open Real (exp)

variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E}
open SpectralSplit
open Spectrum (Space)
variable {P : Evolution Space} {γ a b V η T t C : ℝ} {Q : Splitting P.S γ}
  {θ : ℝ → ℝ}


open LinearSource
variable {x : Gas} {N g : ℝ → Gas} {n f : Rep} {d l : ℝ}

def damped (θ : ℝ → ℝ) (f : Rep) : Rep := fun u => LinearSource.damp θ u.1 0 * f u

theorem damped_step (h : Damping T θ) (ht : t ∈ Icc 0 T) (m : Maxwell) (f : Rep)
    (z : Phase) :
    step m θ univ (damped θ f) (t,z) =
      LinearSource.damp θ t 0 * step m 0 univ f (t,z) := by
  unfold step D
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have he : LinearSource.damp 0 t s = 1 := by simp [LinearSource.damp]
  simp only [kernelTime,line,applyK,indicator_univ,damped,K_mul,he,one_mul]
  rw [← damp_chain h le_rfl hs.1.le hs.2.le ht.2]
  ring

theorem damped_mild (h : Damping T θ) (hf : Mild q m T 0 univ x 0 f) :
    Mild q m T θ univ x 0 (damped θ f) := by
  obtain ⟨⟨b,hb⟩,he⟩ := hf
  refine ⟨⟨b,?_,hb.nn,?_⟩,?_⟩
  · exact ((LinearSource.damp_meas h.meas).comp
      (measurable_fst.prodMk measurable_const)).mul hb.meas
  · intro t ht
    filter_upwards [hb.le t ht] with z hz
    simp only [Memory.weight,neg_zero,zero_mul,Real.exp_zero,one_mul,damped,abs_mul,
      abs_of_pos (show 0 < LinearSource.damp θ t 0 from Real.exp_pos _)] at hz ⊢
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (abs_nonneg _) (h.le_one le_rfl ht.2)) (poly_pos _ _).le).trans hz
  · intro t ht
    filter_upwards [he t ht] with z hz
    have hd (φ : ℝ → ℝ) : D m φ 0 (t,z) = 0 := by simp [D,kernelTime,line]
    rw [Pi.add_apply,damped_step h ht]
    simp only [damped,hz,Pi.add_apply,free,initial,hd,add_zero,
      show LinearSource.damp 0 t 0 = 1 by simp [LinearSource.damp]]
    ring

theorem zero_source (q : ℝ) (m : Maxwell) (T : ℝ) :
    LinearSource.Source q m T 0 0 0 := by
  refine ⟨measurable_const,le_rfl,by simp,fun _ _ => ?_⟩
  filter_upwards with z
  simp [density]

theorem homogeneous_Y (H : Control q m univ l η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : LocalX m (flow P.S) T C) (hr : Restriction L P)
    (h : Damping T θ) (hT : 0 ≤ T)
    {u : Y} (hu : stateInY q m x u) (ha : 0 ≤ a) (hx : SplitProjection.XBound u a) :
    ∃ g, Equation q m univ T θ x 0 g ∧ ∀ t ∈ Icc 0 T,
      stateInY q m (g t) (SplitProjection.damp θ t 0 • L.S t u) := by
  obtain ⟨f,hf,he⟩ := homogeneous H hS hX ha
    ((x_iff m _ _).mpr ((up_X u a).mpr hx)) (x := x) (by
      filter_upwards [actual_down m (up u),state_density hu] with z hz he
      rw [down_up] at hz
      exact hz.symm.trans he.symm)
  obtain ⟨g,hg,hg'⟩ := H.exists_solution hT h x (zero_source q m T)
  have hh := (damped_mild h hf).unique (solve_mild H h x (zero_source q m T).star) H h
  refine ⟨g,hg,fun t ht => ?_⟩
  rw [hr.apply ht.1,SplitBridge.damp_eq _ ht.1]
  filter_upwards [hh t ht,hg' t ht,he t ht,actual_down m (P.S t (up u)),
    Lp.coeFn_smul (LinearSource.damp θ t 0) (down (P.S t (up u)))] with z hd hg hz ha he
  change f (t,z) = (Spectrum.actual m (P.S t (up u)) z).re at hz
  change LinearSource.damp θ t 0 * f (t,z) = _ at hd
  rw [hz,← ha,hg] at hd
  rw [he,Pi.smul_apply,smul_eq_mul,← div_eq_iff (poly_pos q z.2).ne',mul_assoc]
  exact hd.symm.trans (by rw [mul_comm (rootM m z)])

theorem forcing_Y (H : Control q m univ l η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : LocalX m (flow P.S) T C) (hr : Restriction L P)
    (h : Damping T θ) (hn : LinearSource.Source q m T N n d)
    (hg : Equation q m univ T θ 0 N g)
    {F : ℝ → Y} (hF : ∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s))
    (ha : 0 ≤ a) (hx : ∀ s ∈ Icc 0 T, SplitProjection.XBound (F s) a) (ht : t ∈ Icc 0 T) :
    let v := fun s => SplitProjection.damp θ t s • L.S (t-s) (F s)
    IntervalIntegrable v volume 0 t ∧ stateInY q m (g t) (∫ s in (0 : ℝ)..t, v s) := by
  let U := fun s => up (F s)
  let Z := solve q m θ univ 0 n
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) : LinearSource.XBound m (U s) a :=
    (x_iff _ _ _).mpr ((up_X _ _).mpr (hx s hs))
  have he (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∀ᵐ z, Spectrum.actual m (U s) z = (n (s,z) : ℂ) := by
    filter_upwards [hn.rep s hs,source_density (hF s hs),up_ae (F s)] with z hz hb he
    simp only [U,Spectrum.actual,he,hz,hb,Complex.ofReal_mul,rootM]
  obtain ⟨D,hD,hd⟩ := X_poly H.R.exponent m
  have hB : Bound q 0 T n (D*a) := by
    refine ⟨hn.meas,mul_nonneg hD.le ha,fun s hs => ?_⟩
    filter_upwards [hu s hs,he s hs,hd] with z hz he hc
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hz
    simp only [Memory.weight,neg_zero,zero_mul,Real.exp_zero,one_mul]
    refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz hD.le
  obtain ⟨X,hXr,_⟩ := hB.pack
  have hZ : Mild q m T θ univ 0 n Z := solve_mild H h _ hn.star
  have hc : Convolution m (flow P.S) T θ n Z U (orbitRep m θ n) := by
    refine ⟨orbitRep_meas _ h.meas hB.meas,he,?_,fun _ ht => response_formula H h hB hZ ht⟩
    intro r hr s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans hr.2⟩
    obtain ⟨f,hf,he'⟩ := homogeneous H hS hX ha (hu s hs') (x := X s) (by
      filter_upwards [he s hs',hXr s hs'] with z h₁ h₂
      rw [h₁,Complex.ofReal_re,h₂])
    filter_upwards [orbitRep_eq H h hB hs hr.2 hf (hXr s hs'),he' (r-s)
      ⟨sub_nonneg.mpr hs.2.le,(sub_le_self _ hs.1.le).trans hr.2⟩] with z h₁ h₂
    exact h₁.trans h₂
  obtain ⟨_,hb⟩ := hZ.1
  have hy := convolution_Y h hr hX hc ha hu hb.meas ht
  simp only [U,down_up] at hy
  refine ⟨hy.1,?_⟩
  filter_upwards [hg.rep H hn t ht,hy.2] with z hz he'
  change Z (t,z) = g t z / poly q z.2 at hz
  rw [hz,mul_comm] at he'
  exact (div_eq_iff (poly_pos _ _).ne').mp he'


theorem state_add {x y : Gas} {u v : Y} (hx : stateInY q m x u) (hy : stateInY q m y v) :
    stateInY q m (x+y) (u+v) := by
  filter_upwards [hx,hy,Lp.coeFn_add x y,Lp.coeFn_add u v] with z hz hw hu hv
  simp only [hu,hv,Pi.add_apply,hz,hw,add_mul]

/-- The Y variation of constants for arbitrary X-bounded forcing.
The zero-datum residual is identified by the actual impulse formula. -/
theorem equation_Y (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : LocalX m (flow P.S) T C) (hr : Restriction L P) (hT : 0 ≤ T)
    (hg : Equation q m univ T θ x N g)
    {u : Y} {F : ℝ → Y} (hu : stateInY q m x u)
    (hF : ∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s))
    (ha : 0 ≤ a) (hx : SplitProjection.XBound u a)
    (hb : 0 ≤ b) (hf : ∀ s ∈ Icc 0 T, SplitProjection.XBound (F s) b) :
    ∃ y, (∀ s ∈ Icc 0 T, stateInY q m (g s) (y s)) ∧ L.MildY θ T u F y := by
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  obtain ⟨n,_,_,_,hn,_⟩ := hg.2
  obtain ⟨w,hw,he⟩ := homogeneous_Y H hS hX hr hg.1 hT hu ha hx
  have hd : Equation q m univ T θ 0 N (g-w) := by
    have hh := equation_sub A hg hw
    simp only [sub_self,Pi.zero_apply,sub_zero] at hh
    exact hh
  have hZ := fun t ht => forcing_Y H hS hX hr hg.1 hn hd hF hb hf (t := t) ht
  refine ⟨fun t => SplitProjection.damp θ t 0 • L.S t u +
    ∫ s in (0:ℝ)..t, SplitProjection.damp θ t s • L.S (t-s) (F s), ?_,
      fun t ht => ⟨(hZ t ht).1,rfl⟩⟩
  intro s hs
  have h' := state_add (he s hs) (hZ s hs).2
  simpa only [Pi.sub_apply,add_sub_cancel] using h'

def truncate (n : Rep) (k : ℕ) : Rep :=
  (Prod.snd ⁻¹' patch k).indicator n

theorem truncate_source (hn : LinearSource.Source q m T N n b) (k : ℕ) :
    LinearSource.Source q m T (fun s => cut (N s) k) (truncate n k) b := by
  refine ⟨hn.meas.indicator ((patch_meas k).preimage measurable_snd),hn.nn,
    fun s hs => (cut_le _ _).trans (hn.bd s hs),fun s hs => ?_⟩
  filter_upwards [hn.rep s hs,cut_eq (N s) k] with z hz he
  by_cases h : z ∈ patch k <;> simp [truncate,h,hz,density,he]

theorem truncate_limit (n : Rep) : Lim T (truncate n) n := by
  intro s _
  filter_upwards with z
  obtain ⟨j,hj⟩ := exists_nat_ge ‖z.2‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with k hk
  have h : z ∈ patch k := hj.trans (Nat.cast_le.mpr hk)
  simp [truncate,h]

theorem compact_X (q : ℝ) (m : Maxwell) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ u : Gas, ‖u‖ ≤ B → ∀ y, sourceInY q m (cut u k) y →
      SplitProjection.XBound y M := by
  obtain ⟨D,hd⟩ := patch_bound q m k
  refine ⟨B * |D| * (1 + (k:ℝ)^2),by positivity,?_⟩
  intro u hu y hy
  filter_upwards [hy,cut_eq u k,gas_ae u] with z hz hc hb
  by_cases h : z ∈ patch k
  · rw [hz,hc,indicator_of_mem h,abs_mul,abs_of_pos (factor_pos _ _ _),
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have hk : ‖z.2‖ ≤ (k : ℝ) := h
    exact mul_le_mul (mul_le_mul (hb.trans hu) ((hd z h).trans (le_abs_self _))
      (factor_pos _ _ _).le hB) (by gcongr) (by positivity) (by positivity)
  · rw [hz,hc,indicator_of_notMem h,zero_mul,abs_zero]
    positivity

theorem cut_Y (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : LocalX m (flow P.S) T C) (hr : Restriction L P) (hT : 0 ≤ T)
    (hn : LinearSource.Source q m T N n b) (k : ℕ)
    (hg : Equation q m univ T θ (cut x k) (fun s => cut (N s) k) g) :
    ∃ (u : Y) (F y : ℝ → Y), stateInY q m (cut x k) u ∧
      (∀ s ∈ Icc 0 T, sourceInY q m (cut (N s) k) (F s)) ∧
      (∀ t ∈ Icc 0 T, stateInY q m (g t) (y t)) ∧ L.MildY θ T u F y := by
  obtain ⟨u,hu⟩ := cut_state q m x k
  obtain ⟨a,ha,hx⟩ := compact_X q m (norm_nonneg (J m x)) k
  obtain ⟨B,hB,hb⟩ := compact_X q m hn.nn k
  choose F hF using fun s => cut_repr q m (N s) k
  have hi := (state_iff _ _ _ _).mp hu
  rw [cut_J] at hi
  obtain ⟨y,hy⟩ := equation_Y A hS hX hr hT hg hu (F := F) (fun s _ => (hF s).1)
    ha (hx _ le_rfl _ hi) hB (fun s hs => hb _ (hn.bd s hs) _ (hF s).1)
  exact ⟨u,F,y,hu,fun s _ => (hF s).1,hy⟩

theorem solution_limit (A : Setup q m V η) (hg : Equation q m univ T θ x N g)
    (hn : LinearSource.Source q m T N n b)
    {G : ℕ → ℝ → Gas} (hG : ∀ k, Equation q m univ T θ (cut x k)
      (fun s => cut (N s) k) (G k)) (ht : t ∈ Icc 0 T) :
    BoundedLimit (fun k => G k t) (g t) := by
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  have hrep (k : ℕ) := (hG k).rep H (truncate_source hn k)
  have hx : ∀ᵐ z, Tendsto (fun k => density q (cut x k) z) atTop (𝓝 (density q x z)) := by
    filter_upwards [(cut_limit x).ae] with z hz using hz.div_const _
  obtain ⟨_,he,M,hM⟩ := A.convergence hg.1 le_rfl (cut_le x) hn.star
    (fun k => (truncate_source hn k).star) hx (truncate_limit n)
  refine ⟨⟨M,fun k => (hrep k).bound ht (hM k).2.nn ?_⟩,?_⟩
  · simpa [Memory.weight] using (hM k).2.le t ht
  · filter_upwards [he t ht,hg.rep H hn t ht,ae_all_iff.mpr (fun k => hrep k t ht)]
      with z hz he' hG'
    have hh := hz.mul_const (poly q z.2)
    have hc (u : Gas) : density q u z * poly q z.2 = u z :=
      div_mul_cancel₀ _ (poly_pos _ _).ne'
    simp only [hG',he',hc] at hh
    exact hh

/-- Lemma 2.2 actually yields convergence along the whole cutoff sequence. -/
theorem cutoffs (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hx : P.X = kineticX) (hr : Restriction L P) (hT : 0 ≤ T)
    (hg : Equation q m univ T θ x N g) :
    Nonempty (Cutoffs q m L θ T x N g) := by
  obtain ⟨_,hX⟩ := localX P hx m hT
  obtain ⟨n,_,_,_,hn,_⟩ := hg.2
  choose G hG using fun k => A.transport hT hg.1 (cut x k) (truncate_source hn k)
  refine ⟨⟨G,fun k => cut_Y A hS hX hr hT hn k (hG k).1,?_⟩⟩
  intro s hs k hk
  have hl := solution_limit A hg hn (G := G) (fun k => (hG k).1) hs
  obtain ⟨B,hB⟩ := hl.bounded
  refine ⟨id,⟨B,fun j => hB (k j)⟩,?_⟩
  filter_upwards [hl.ae] with z hz using hz.comp hk

end ExactFluid.SplitBridge
end
