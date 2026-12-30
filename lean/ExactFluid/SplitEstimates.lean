-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitVolterra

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


open LinearSource (Setup Rep)

/-- Physical conjugation on real Y. -/
def realDensity (m : Maxwell) (u : Y) : State := fun z => rootM m z * u z

theorem realDensity_meas (m : Maxwell) (u : Y) : Measurable (realDensity m u) :=
  (show Measurable (rootM m) by unfold rootM; fun_prop).mul (Lp.stronglyMeasurable u).measurable

/-- The core on Y is precisely the low-output-velocity part of K. This
identification is on Hilbert vectors alone and imposes no X or Gas bound. -/
def CoreAction (m : Maxwell) (V : ℝ) (L : Flow E) : Prop :=
  ∀ u, ∀ᵐ z : Phase, realDensity m (L.K u) z =
    LinearSource.core m V (fun p => realDensity m u p.2) (0,z)

theorem core_on_bound (A : Setup q m V η) (hK : CoreAction m V L)
    {f : Rep} {u : Y} (hf : LinearSource.Bound q 0 T f b) (ht : t ∈ Icc 0 T)
    (hu : ∀ᵐ z, f (t,z) = realDensity m u z) :
    ∀ᵐ z, realDensity m (L.K u) z = LinearSource.core m V f (t,z) := by
  let g : Rep := fun p => realDensity m u p.2
  let F : Rep := fun p => f (t,p.2)
  have hg : Measurable g := (realDensity_meas _ _).comp measurable_snd
  have hF : LinearSource.Bound q 0 0 F b := by
    refine ⟨hf.meas.comp (measurable_const.prodMk measurable_snd),hf.nn,fun s _ => ?_⟩
    simpa [Memory.weight,F] using hf.le _ ht
  have he : LinearSource.EqAt 0 g F := fun _ _ => hu.mono fun _ hz => hz.symm
  have h0 : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  filter_upwards [hK u,hF.applyK_congr (m := m) A.R MeasurableSet.univ hg he 0 h0,
    hF.applyK_congr (m := m) A.R (LinearSource.tail_meas V) hg he 0 h0] with z hz he₁ he₂
  rw [hz]
  exact congrArg₂ (· - ·) he₁ he₂

theorem core_estimate (A : Setup q m V η) (hK : CoreAction m V L) :
    ∃ D ≥ (0 : ℝ), ∀ x B, 0 ≤ B → DataBound q m x B → ‖L.K x‖ ≤ D * B := by
  obtain ⟨J,hJ,hj⟩ := SpectralSplit.embedding
  obtain ⟨D,hD,hd⟩ := LinearSource.core_bound A.R m V
  refine ⟨J*D,by positivity,fun x B hb hx => ?_⟩
  have he : ∀ᵐ z, |realDensity m x z| * poly q z.2 ≤ B := by
    filter_upwards [hx] with z hz
    rwa [realDensity,abs_mul,abs_of_pos (root_pos _ _),mul_comm (rootM m z)]
  have hc := hd (f := fun p => realDensity m x p.2) (t := 0)
    ((realDensity_meas _ _).comp measurable_snd) hb he
  rw [← up_norm,mul_assoc]
  apply hj _ (mul_nonneg hD hb)
  apply (x_iff m _ _).mp
  filter_upwards [hK x,hc,up_ae (L.K x)] with z hz h he
  rw [← hz] at h
  simpa only [Spectrum.actual,he,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    realDensity,rootM] using h.2

theorem state_unique {x y : Y} {g : Gas} (hx : stateInY q m g x) (hy : stateInY q m g y) :
    x = y := by
  apply Lp.ext
  filter_upwards [state_density hx,state_density hy] with z h h'
  exact mul_left_cancel₀ (root_pos _ _).ne' (h.symm.trans h')

theorem state_bound {x : Y} {g : Gas} (hx : stateInY q m g x) {B : ℝ} (hg : ‖g‖ ≤ B) :
    DataBound q m x B := by
  filter_upwards [hx,gas_ae g] with z he hz
  rw [he,abs_mul,abs_mul,abs_of_pos (root_pos _ _),abs_of_pos (poly_pos _ _)] at hz
  exact hz.trans hg

variable {x : Gas} {N g : ℝ → Gas} {n : Rep}

/-- For zero damping, comparison with the lifted W,Z solution identifies
any continuous candidate satisfying the Hilbert-space perturbation identity.
There is no assumption that the candidate is polynomially bounded. -/
theorem small_bound (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hr : Restriction L P) (hK : CoreAction m V L)
    (hX : LinearSource.LocalX m (flow P.S) T C) (hT : 0 ≤ T)
    (hn : LinearSource.Source q m T N n b)
    {u : Y} {F : ℝ → Y} {d B : ℝ} (hu : stateInY q m x u)
    (hF : ∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s))
    (hd : 0 ≤ d) (hx : XBound u d)
    (hB : 0 ≤ B) (hf : ∀ s ∈ Icc 0 T, XBound (F s) B)
    {v : ℝ → Y} (hv : Continuous v)
    (hj : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => L.S (t-s) (L.K (v s))) volume 0 t)
    (he : ∀ t ∈ Icc 0 T, L.S t u + (∫ s in (0:ℝ)..t, L.S (t-s) (F s)) =
      v t + (∫ s in (0:ℝ)..t, L.S (t-s) (L.K (v s))))
    (ha : 0 ≤ a) (hrate : ∀ z, a ≤ η * nu m z) :
    DataBound q m (v T) ((exp (-a*T) * ‖x‖ + LinearSource.past a T N) / η) := by
  have h := LinearSource.zero_damping T
  obtain ⟨g,hg,_⟩ := A.transport hT h x hn
  obtain ⟨y,hy,hY⟩ := equation_Y A hS hX hr hT hg hu hF hd hx hB hf
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  have hrep := hg.rep H hn
  obtain ⟨_,_,hw,hz,heq,_,W,hW,hle⟩ := A.lemma22 h x hn
  obtain ⟨_,hw'⟩ := hw.1
  obtain ⟨_,hz'⟩ := hz.1
  obtain ⟨U,p,hc,M,hM,hU⟩ := A.Z_formula h hS hX hw' hz
  let G := fun s => down (U s)
  let Z := fun t => ∫ s in (0:ℝ)..t, L.S (t-s) (G s)
  let w := fun t => y t - Z t
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s => L.S (t-s) (G s)) volume 0 t ∧
      stateInY q m (g t - W t) (Z t) := by
    have hy' := convolution_Y h hr hX hc hM hU hz'.meas ht
    simp only [SplitProjection.damp,Pi.zero_apply,intervalIntegral.integral_zero,
      neg_zero,Real.exp_zero,one_smul] at hy'
    refine ⟨hy'.1,?_⟩
    filter_upwards [Lp.coeFn_sub (g t) (W t),hrep t ht,hW t ht,heq t ht,hy'.2]
      with z hsub hu' hw0 he0 hy0
    rw [hu',Pi.add_apply,hw0,hy0] at he0
    change g t z / poly q z.2 = W t z / poly q z.2 + _ at he0
    rw [hsub,Pi.sub_apply,← div_eq_iff (poly_pos q z.2).ne',sub_div,he0,add_sub_cancel_left,mul_comm]
  have hwY (t : ℝ) (ht : t ∈ Icc 0 T) : stateInY q m (W t) (w t) := by
    simpa only [sub_sub_cancel,w] using (hy t ht).sub (hi t ht).2
  have hk (t : ℝ) (ht : t ∈ Icc 0 T) : G t = L.K (w t) := by
    have ha' := core_on_bound A hK hw' ht (u := w t)
      (by filter_upwards [hW t ht,state_density (hwY t ht)] with z h₁ h₂ using h₁.trans h₂)
    apply Lp.ext
    filter_upwards [hc.source t ht,actual_down m (U t),ha'] with z he' hr' ha''
    apply mul_left_cancel₀ (root_pos m z).ne'
    change rootM m z * down (U t) z = realDensity m (L.K (w t)) z
    rw [hr',he',Complex.ofReal_re,ha'']
  have hb : ∃ B, ∀ s ∈ Icc 0 T, ‖G s‖ ≤ B := by
    obtain ⟨J,_,hJ⟩ := SpectralSplit.embedding
    refine ⟨J*M,fun s hs => ?_⟩
    rw [← up_norm]
    exact hJ M hM _ ((up_X _ _).mpr (x_down (hU s hs)))
  have hwv : EqOn w v (Icc 0 T) := by
    refine perturbation_unique hr hT hv hb hk (fun t ht => (hi t ht).1) hj ?_
    intro t ht
    change y t - Z t + Z t = _
    rw [sub_add_cancel,← he t ht]
    simpa [SplitProjection.damp] using (hY t ht).2
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  rw [← hwv ht]
  exact state_bound (hwY T ht) (by simpa [Memory.weight] using hle a ha hrate T ht)


/-! ## Passage to the entire Hilbert domain -/

def mask (u : Y) (k : ℕ) : Y :=
  ((Lp.memLp u).indicator (patch_meas k).nullMeasurableSet).toLp _

theorem mask_eq (u : Y) (k : ℕ) : ⇑(mask u k) =ᵐ[volume] (patch k).indicator (⇑u) :=
  MemLp.coeFn_toLp _

theorem mask_bound (u : Y) (k : ℕ) : ‖mask u k‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_eq u k] with z hz
  by_cases h : z ∈ patch k <;> simp [hz,h]

theorem mask_limit (u : Y) : Tendsto (mask u) atTop (𝓝 u) := by
  let f := fun k z => inner ℝ ((mask u k - u) z) ((mask u k - u) z)
  have h : Tendsto (fun k => ∫ z, f k z) atTop (𝓝 (∫ _ : Phase, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun z => ‖inner ℝ (u z) (u z)‖)
      (fun _ => (L2.integrable_inner (𝕜 := ℝ) _ _).1) (L2.integrable_inner (𝕜 := ℝ) u u).norm
    · intro k
      filter_upwards [Lp.coeFn_sub (mask u k) u,mask_eq u k] with z he hz
      simp only [he,hz,Pi.sub_apply]
      by_cases h : z ∈ patch k <;> simp [h,sq_nonneg]
    · filter_upwards [ae_all_iff.mpr (mask_eq u),
        ae_all_iff.mpr (fun k => Lp.coeFn_sub (mask u k) u)] with z hz he
      obtain ⟨j,hj⟩ := exists_nat_ge ‖z.2‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with k hk
      have h : z ∈ patch k := hj.trans (Nat.cast_le.mpr hk)
      simp only [he,Pi.sub_apply,hz]
      simp [h]
  change Tendsto (fun k => inner ℝ (mask u k - u) (mask u k - u)) _ _ at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [real_inner_self_eq_norm_sq,Real.sqrt_sq] using h.sqrt

theorem mask_state {u : Y} (h : stateInY q m x u) (k : ℕ) :
    stateInY q m (cut x k) (mask u k) := by
  filter_upwards [h,cut_eq x k,mask_eq u k] with z hz hx hu
  by_cases hp : z ∈ patch k <;> simp [hx,hu,hp,hz]

theorem mask_source {u : Y} (h : sourceInY q m x u) (k : ℕ) :
    sourceInY q m (cut x k) (mask u k) := by
  filter_upwards [h,cut_eq x k,mask_eq u k] with z hz hx hu
  by_cases hp : z ∈ patch k <;> simp [hx,hu,hp,hz]

theorem of_data_bound {u : Y} (hb : 0 ≤ b) (h : DataBound q m u b) :
    ∃ x : Gas, ‖x‖ ≤ b ∧ stateInY q m x u := by
  have hm : Measurable (fun z => realDensity m u z * poly q z.2) :=
    (realDensity_meas _ _).mul ((measurable_poly _).comp measurable_snd)
  have hi := memLp_top_of_bound (μ := volume) hm.aestronglyMeasurable b (by
    filter_upwards [h] with z hz
    rwa [realDensity,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (root_pos _ _),
      abs_of_pos (poly_pos _ _),mul_comm (rootM m z)])
  have hx : stateInY q m (hi.toLp _) u := by
    filter_upwards [hi.coeFn_toLp] with z hz
    rw [hz,realDensity,mul_comm (rootM m z)]
  exact ⟨_,h.gas_norm hb hx,hx⟩

theorem of_star_bound {u : Y} (hb : 0 ≤ b) (h : StarBound q m u b) :
    ∃ x : Gas, ‖x‖ ≤ b ∧ sourceInY q m x u := by
  have hm : Measurable (fun z => u z / factor q m z) :=
    (Lp.stronglyMeasurable u).measurable.div (meas_factor _ _)
  have hh : ∀ᵐ z, ‖u z / factor q m z‖ ≤ b := by
    filter_upwards [h] with z hz
    rwa [Real.norm_eq_abs,abs_div,abs_of_pos (factor_pos _ _ _),div_le_iff₀ (factor_pos _ _ _)]
  have hi := memLp_top_of_bound hm.aestronglyMeasurable b hh
  refine ⟨hi.toLp _,Lp.norm_le_of_ae_bound_top hb ?_,?_⟩
  · filter_upwards [hi.coeFn_toLp,hh] with z hz he
    rwa [hz]
  · filter_upwards [hi.coeFn_toLp] with z hz
    rw [hz,div_mul_cancel₀ _ (factor_pos _ _ _).ne']

theorem constant_source (q : ℝ) (m : Maxwell) (T : ℝ) (x : Gas) {B : ℝ}
    (hB : 0 ≤ B) (hx : ‖x‖ ≤ B) :
    LinearSource.Source q m T (fun _ => x)
      (fun p => density q x p.2 * nu m p.2.2) B := by
  refine ⟨?_,hB,fun _ _ => hx,fun _ _ => Eventually.of_forall (fun _ => rfl)⟩
  exact ((((Lp.stronglyMeasurable x).measurable.div
    ((measurable_poly q).comp measurable_snd)).mul
      ((measurable_nu m).comp measurable_snd))).comp measurable_snd

theorem past_const_le (ha : 0 ≤ a) (x : Gas) : LinearSource.past a T (fun _ => x) ≤ ‖x‖ := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨s,hs,rfl⟩)
  · exact norm_nonneg _
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hs.2.le)))

theorem data_closed {u : ℕ → Y} {y : Y} (h : Tendsto u atTop (𝓝 y))
    (hu : ∀ n, DataBound q m (u n) b) : DataBound q m y b :=
  (DataBound.closed q m).mem_of_tendsto
    (h.prodMk_nhds (tendsto_const_nhds (x := b))) (Eventually.of_forall hu)


/-- The homogeneous small-semigroup estimate in the polynomial norm.
Only the linear theory for bounded representatives and compact cutoffs enters. -/
theorem data_estimate (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hx : P.X = kineticX) (hr : Restriction L P) (hK : CoreAction m V L)
    (ha : 0 ≤ a) (hrate : ∀ z, a ≤ η * nu m z) (ht : 0 ≤ T)
    {u : Y} (hb : 0 ≤ b) (hu : DataBound q m u b) :
    DataBound q m (L.U T u) (η⁻¹ * exp (-a*T) * b) := by
  obtain ⟨x,hb',he⟩ := of_data_bound hb hu
  obtain ⟨_,hX⟩ := localX P hx m ht
  refine data_closed (((L.U T).continuous.tendsto _).comp (mask_limit u)) ?_
  intro k
  obtain ⟨D,hD,h⟩ := compact_X q m (norm_nonneg (J m x)) k
  have hx' := (state_iff _ _ _ _).mp (mask_state he k)
  rw [cut_J] at hx'
  have hz : sourceInY q m 0 0 := by filter_upwards with z; simp
  have hz' : XBound 0 0 := by filter_upwards with z; simp
  have hU := small_bound A hS hr hK hX ht (zero_source q m T) (mask_state he k)
    (F := fun _ => 0) (fun _ _ => hz) hD (h _ le_rfl _ hx') le_rfl (fun _ _ => hz')
    (L.cont (mask u k)) (fun t hs => L.integ t hs.1 _)
    (fun t hs => by simpa only [map_zero,intervalIntegral.integral_zero,add_zero]
      using L.duhamel t hs.1 (mask u k)) ha hrate
  filter_upwards [hU] with z h
  refine h.trans ?_
  have hp : LinearSource.past a T 0 ≤ 0 := by
    exact (past_const_le ha (0 : Gas)).trans_eq norm_zero
  have hη := A.pos
  rw [div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((add_le_of_nonpos_right hp).trans (mul_le_mul_of_nonneg_left
      ((cut_le _ _).trans hb') (Real.exp_pos _).le)) (by positivity)

/-- The sole Y decay input for the small semigroup. -/
def SmallDecay (L : Flow E) (β D : ℝ) : Prop :=
  ∀ t ≥ (0:ℝ), ∀ u, ‖L.U t u‖ ≤ D * exp (-β*t) * ‖u‖

theorem mask_primitive {D β : ℝ} (hD : 0 ≤ D) (hd : SmallDecay L β D)
    (ht : 0 ≤ T) (u : Y) :
    Tendsto (fun k => L.primitive (mask u k) T) atTop (𝓝 (L.primitive u T)) := by
  unfold Flow.primitive
  simp only [intervalIntegral.integral_of_le ht]
  apply tendsto_integral_of_dominated_convergence
    (fun s => D * exp (-β*s) * ‖u‖)
    (fun k => (L.cont (mask u k)).aestronglyMeasurable)
    ((show Continuous (fun s => D * exp (-β*s) * ‖u‖) by fun_prop).intervalIntegrable 0 T).1
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hd _ hs.1.le _).trans (mul_le_mul_of_nonneg_left (mask_bound _ _) (by positivity))
  exact Eventually.of_forall fun s => ((L.U s).continuous.tendsto _).comp (mask_limit u)

/-- The finite-time primitive estimate with an arbitrary starred Hilbert
source. No boundedness in the state norm is required. -/
theorem force_estimate (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hx : P.X = kineticX) (hr : Restriction L P) (hK : CoreAction m V L)
    {D β : ℝ} (hD : 0 ≤ D) (hd : SmallDecay L β D) (ht : 0 ≤ T)
    {u : Y} (hb : 0 ≤ b) (hu : StarBound q m u b) :
    DataBound q m (L.primitive u T) (η⁻¹ * b) := by
  obtain ⟨x,hb',he⟩ := of_star_bound hb hu
  obtain ⟨_,hX⟩ := localX P hx m ht
  refine data_closed (mask_primitive hD hd ht u) ?_
  intro k
  obtain ⟨M,hM,h⟩ := compact_X q m hb k
  have hz : stateInY q m 0 0 := by filter_upwards with z; simp
  have hz' : XBound 0 0 := by filter_upwards with z; simp
  have hη := A.pos
  have hn := constant_source q m T (cut x k) hb ((cut_le _ _).trans hb')
  have hU := small_bound A hS hr hK hX ht hn hz (F := fun _ => mask u k)
    (fun _ _ => mask_source he k) le_rfl hz' hM (fun _ _ => h x hb' _ (mask_source he k))
    (primitive_cont L (mask u k)) (fun _ hs => (primitive_duhamel hr _ hs.1).1)
    (fun s hs => by rw [map_zero,zero_add]; exact (primitive_duhamel hr _ hs.1).2)
    (a := 0) le_rfl (fun z => mul_nonneg hη.le ((frequency m).nu_pos z).le)
  filter_upwards [hU] with z hz
  refine hz.trans ?_
  rw [norm_zero,mul_zero,zero_add,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((past_const_le le_rfl _).trans ((cut_le _ _).trans hb')) (by positivity)

/-- All five estimates for the source extension, including the primitive at
constant forcing. The only quantitative assumption on U here is Y decay. -/
theorem estimates {F : Flow (realSlow P.S γ)} (A : Setup q m V η)
    (hS : Spectrum.linearFlow m (flow P.S)) (hx : P.X = kineticX)
    (hs : RealEstimates P Q m q a b) (hr : Matches Q F) (hK : CoreAction m V F)
    {D β : ℝ} (hD : 0 ≤ D) (hd : SmallDecay F β D)
    (ha : 0 < a) (hab : a < β) (hrate : ∀ z, β ≤ η * nu m z) :
    ∃ H : F.Estimates q m, H.a = a ∧ H.b = β := by
  obtain ⟨J,hJ,hj⟩ := hr.slow hs
  obtain ⟨K,hk,hk'⟩ := core_estimate A hK
  have hη := A.pos
  let C := J+D+K+η⁻¹
  have he : 0 ≤ η⁻¹ := by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hjc : J ≤ C := by unfold C; linarith
  have hdc : D ≤ C := by unfold C; linarith
  have hkc : K ≤ C := by unfold C; linarith
  have hηc : η⁻¹ ≤ C := by unfold C; linarith
  refine ⟨⟨a,β,C,ha,hab,hC,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro t ht x
    exact (hj t ht x).trans (by gcongr)
  · intro t ht x
    exact (hd t ht x).trans (by gcongr)
  · intro x B hB h
    exact (hk' _ _ hB h).trans (by gcongr)
  · intro x B hB h t ht
    filter_upwards [data_estimate A hS hx hr.restrict hK (ha.trans hab).le hrate ht hB h]
      with z hz
    exact hz.trans (by gcongr)
  · intro x B hB h t ht
    filter_upwards [force_estimate A hS hx hr.restrict hK hD hd ht hB h] with z hz
    exact hz.trans (by gcongr)

end ExactFluid.SplitBridge
end
