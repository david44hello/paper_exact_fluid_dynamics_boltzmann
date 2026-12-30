-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitEstimates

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


/-! ## The Hilbert mild equation implies the kinetic equation

For regularized data this was proved in the forward direction in SplitCutoffs.
For general Hilbert vectors the cutoff solutions converge in Y by dominated
convergence. Their physical limits at each fixed time are unique. -/

open LinearSource (Setup Rep Equation Damping)

variable {x : Gas} {N g : ℝ → Gas} {n : Rep}
  {u : Y} {F y : ℝ → Y}

theorem source_unique {v : Y} (h : sourceInY q m x u) (h' : sourceInY q m x v) :
    u = v := by
  apply Lp.ext
  filter_upwards [h,h'] with z hz he using hz.trans he.symm

theorem state_ext {g : Gas} (h : stateInY q m x u) (h' : stateInY q m g u) : x = g := by
  apply Lp.ext
  filter_upwards [h,h'] with z hz he using hz.trans he.symm

def impulse (L : Flow E) (θ : ℝ → ℝ) (F : ℝ → Y) (t s : ℝ) :=
  SplitProjection.damp θ t s • L.S (t-s) (F s)

theorem cut_impulse (hr : Restriction L P) (h : Damping T θ) (ht : t ∈ Icc 0 T)
    (hi : IntervalIntegrable F volume 0 T)
    (hm : ∀ k, IntervalIntegrable (impulse L θ (fun s => mask (F s) k) t) volume 0 t) :
    Tendsto (fun k => ∫ s in (0:ℝ)..t, impulse L θ (fun r => mask (F r) k) t s)
      atTop (𝓝 (∫ s in (0:ℝ)..t, impulse L θ F t s)) := by
  obtain ⟨M,hM,hb⟩ := hr.bound ht.1
  simp only [intervalIntegral.integral_of_le ht.1]
  apply tendsto_integral_of_dominated_convergence (fun s => M * ‖F s‖)
    (fun k => (hm k).1.1) ((subinterval hi ht).1.norm.const_mul M)
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [impulse,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < SplitProjection.damp θ t s from Real.exp_pos _)]
    have he := damp_le (θ := θ) (fun r hr => h.nn r ⟨hr.1,hr.2.trans ht.2⟩) ⟨hs.1.le,hs.2⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans
      ((hb _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1.le⟩ _).trans
        (mul_le_mul_of_nonneg_left (mask_bound _ _) hM))
  · filter_upwards with s
    exact (((L.S (t-s)).continuous.tendsto _).comp (mask_limit (F s))).const_smul _

theorem limit_compatibility {v : ℕ → Y} {p : ℕ → Gas}
    (h : ∀ k, stateInY q m (p k) (v k)) (hp : BoundedLimit p x)
    (hv : Tendsto v atTop (𝓝 u)) : stateInY q m x u := by
  obtain ⟨k,hk,he⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [hp.ae,he,ae_all_iff.mpr h] with z hz he' hu
  refine tendsto_nhds_unique (hz.comp hk.tendsto_atTop) ?_
  exact (((he'.mul_const _).mul_const _).congr' (Eventually.of_forall fun j => (hu (k j)).symm))

theorem identify (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : P.X = kineticX) (hr : Restriction L P) (hsol : Equation q m univ T θ x N g)
    (hu : stateInY q m x u) (hF : ∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s))
    (hi : IntervalIntegrable F volume 0 T) (hy : L.MildY θ T u F y)
    (ht : t ∈ Icc 0 T) : stateInY q m (g t) (y t) := by
  have hT := ht.1.trans ht.2
  have h := hsol.1
  obtain ⟨_,hX'⟩ := localX P hX m hT
  obtain ⟨n,_,_,_,hn,_⟩ := hsol.2
  choose G hG using fun k => A.transport hT h (cut x k) (truncate_source hn k)
  let f := fun k => impulse L θ (fun s => mask (F s) k) t
  let v := fun k => SplitProjection.damp θ t 0 • L.S t (mask u k) + ∫ s in (0:ℝ)..t, f k s
  have hv (k : ℕ) : IntervalIntegrable (f k) volume 0 t ∧ stateInY q m (G k t) (v k) := by
    obtain ⟨xk,Nk,yk,hx,hn,hg,hk⟩ := cut_Y A hS hX' hr hT hn k (hG k).1
    obtain ⟨hk',he⟩ := hk t ht
    obtain ⟨hfi,hfe⟩ := transport (ContinuousLinearMap.id ℝ Y) ht.1 hk' (g := f k) (by
      intro s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
      rw [source_unique (hn s hs') (mask_source (hF s hs') k)]
      rfl)
    have he' : yk t = v k := by
      unfold v
      rw [he, state_unique hx (mask_state hu k),← hfe]
      rfl
    exact ⟨hfi,he' ▸ hg t ht⟩
  have htend : Tendsto v atTop (𝓝 (y t)) := by
    rw [(hy t ht).2]
    exact ((((L.S t).continuous.tendsto _).comp (mask_limit u)).const_smul _).add
      (cut_impulse hr h ht hi (fun k => (hv k).1))
  exact limit_compatibility (fun k => (hv k).2)
    (solution_limit A hsol hn (G := G) (fun k => (hG k).1) ht) htend


/-- A strongly measurable Hilbert path admits a jointly measurable
representative with the prescribed class at each time. We approximate
from a fixed countable dense subset with summable L² errors. -/
theorem joint_Y (hf : StronglyMeasurable F) :
    ∃ p : Rep, Measurable p ∧ ∀ s, ∀ᵐ z, p (s,z) = F s z := by
  classical
  let : SecondCountableTopology Y := countableY
  let d := TopologicalSpace.denseSeq ↥Y
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let r := fun k : ℕ => (1/2 : ℝ)^k
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have ex (k : ℕ) (s : ℝ) : ∃ j, dist (F s) (d j) < r k :=
    hd.exists_dist_lt _ (hr k)
  let j := fun k s => Nat.find (ex k s)
  have hm (k : ℕ) : Measurable (j k) :=
    measurable_find (p := fun s l => dist (F s) (d l) < r k) (ex k)
      (fun l => measurableSet_lt (hf.dist stronglyMeasurable_const).measurable measurable_const)
  let p := fun k (u : ℝ × Phase) => d (j k u.1) u.2
  have hp (k : ℕ) : Measurable (p k) := by
    have he : Measurable (fun u : Phase × ℕ => d u.2 u.1) :=
      measurable_from_prod_countable_left (fun i => (Lp.stronglyMeasurable (d i)).measurable)
    exact he.comp (measurable_snd.prodMk ((hm k).comp measurable_fst))
  refine ⟨fun u => limsup (fun k => p k u) atTop,Measurable.limsup hp,fun s => ?_⟩
  let e := fun k => d (j k s) - F s
  have hsum : Summable (fun k => ‖e k‖) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    have h' : dist (F s) (d (j k s)) < r k := Nat.find_spec (ex k s)
    rw [dist_comm,dist_eq_norm] at h'
    exact h'.le
  have he : (∑' k, eLpNorm (⇑(e k)) 2 volume) ≠ ∞ := by
    simpa only [Lp.eNorm_def] using tsum_eNorm_ne_top_iff_summable_norm.mpr hsum
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (f := fun k => ⇑(e k)) he,ae_all_iff.mpr (fun k => Lp.coeFn_sub (d (j k s)) (F s))]
    with z hz heq
  apply Tendsto.limsup_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu := hz.tendsto_atTop_zero
  simp only [e,heq,Pi.sub_apply] at hu
  exact hu

/-- The linear source module asks for a jointly measurable representative
at every time, whereas Y integration only knows an a.e. time class.
Keep the null-time freedom explicit. States still agree at every time. -/
def Solution (q : ℝ) (m : Maxwell) (T : ℝ) (θ : ℝ → ℝ)
    (x : Gas) (N g : ℝ → Gas) : Prop :=
  ∃ M : ℝ → Gas, M =ᵐ[volume.restrict (Icc 0 T)] N ∧ Equation q m univ T θ x M g

theorem solution_of_equation (hg : Equation q m univ T θ x N g) :
    Solution q m T θ x N g := ⟨N,EventuallyEq.rfl,hg⟩

theorem good_times {R : ℝ → Prop} (h : ∀ᵐ s ∂volume.restrict (Icc 0 T), R s) :
    ∃ S : Set ℝ, MeasurableSet S ∧ (∀ᵐ s : ℝ, s ∈ S) ∧ ∀ s ∈ Icc 0 T, s ∈ S → R s := by
  rw [ae_restrict_iff' measurableSet_Icc,ae_iff] at h
  obtain ⟨s,hs,hm,hz⟩ := exists_measurable_superset_of_null h
  refine ⟨sᶜ,hm.compl,?_,fun t ht he => ?_⟩
  · simpa [ae_iff]
  · by_contra hf
    exact he (hs (show ¬(t ∈ Icc 0 T → R t) from fun h' => hf (h' ht)))

theorem source_of_Y (hi : IntervalIntegrable F volume 0 T)
    (hF : ∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s)) (hT : 0 ≤ T)
    (hN : ∀ s ∈ Icc 0 T, ‖N s‖ ≤ b) :
    ∃ (S : Set ℝ) (n : Rep), (∀ᵐ s : ℝ, s ∈ S) ∧
      LinearSource.Source q m T (S.indicator N) n b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hi
  obtain ⟨p,hp,he⟩ := joint_Y hi.1.stronglyMeasurable_mk
  obtain ⟨S,hS,hs,hg⟩ := good_times hi.1.ae_eq_mk
  let n : Rep := fun u => rootM m u.2 * p u
  have hm : Measurable n := (show Measurable (fun u : ℝ × Phase => rootM m u.2) by
    unfold rootM; fun_prop).mul hp
  have hb := (norm_nonneg _).trans (hN 0 ⟨le_rfl,hT⟩)
  refine ⟨S,(Prod.fst ⁻¹' S).indicator n,hs,
    hm.indicator (hS.preimage measurable_fst),hb,?_,?_⟩
  · intro s h'
    by_cases h : s ∈ S
    · rw [indicator_of_mem h]; exact hN _ h'
    · simpa [h] using hb
  · intro s h'
    by_cases h : s ∈ S
    · filter_upwards [he s,source_density (hF s h')] with z hz he'
      rw [indicator_of_mem (show (s,z) ∈ Prod.fst ⁻¹' S from h),indicator_of_mem h]
      change rootM m z * p (s,z) = _
      rw [hz,← hg s h' h,he']
    · filter_upwards with z
      simp [h,density]

theorem equation_of_Y (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : P.X = kineticX) (hr : Restriction L P) (hT : 0 ≤ T) (h : Damping T θ)
    (hu : stateInY q m x u) (hF : ∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s))
    (hg : ∀ t ∈ Icc 0 T, stateInY q m (g t) (y t))
    (hi : IntervalIntegrable F volume 0 T) (hy : L.MildY θ T u F y)
    (hn : LinearSource.Source q m T N n b) : Equation q m univ T θ x N g := by
  obtain ⟨g',he,_⟩ := A.transport hT h x hn
  have hgg (s : ℝ) (hs : s ∈ Icc 0 T) : g s = g' s :=
    state_ext (hg _ hs) (identify A hS hX hr he hu hF hi hy hs)
  obtain ⟨h,n,f,d,B,hn,hb,hr,ha⟩ := he
  exact ⟨h,n,f,d,B,hn,hb,fun s hs => by rw [hgg _ hs]; exact hr s hs,ha⟩


theorem linear_laws (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hX : P.X = kineticX) (hr : Restriction L P) (hT : 0 ≤ T) (h : Damping T θ) :
    LinearLaws q m L θ T (Solution q m T θ) where
  ofY := by
    rintro x N g u F y hu hF hg ⟨B,hb⟩ hi _ _ hy
    obtain ⟨S,n,hfull,hn⟩ := source_of_Y hi hF hT hb
    have he : ∀ᵐ s : ℝ, F s = S.indicator F s :=
      hfull.mono fun _ hs => (indicator_of_mem hs _).symm
    refine ⟨S.indicator N,ae_restrict_of_ae
      (hfull.mono fun _ hs => indicator_of_mem hs _),?_⟩
    refine equation_of_Y A hS hX hr hT h hu (F := S.indicator F) ?_ hg
      (hi.congr_ae (ae_restrict_of_ae he)) ?_ hn
    · intro s hs
      by_cases h' : s ∈ S
      · rw [indicator_of_mem h',indicator_of_mem h']; exact hF s hs
      · rw [indicator_of_notMem h',indicator_of_notMem h']
        filter_upwards with z; simp
    · intro t ht
      have hf : ∀ᵐ s : ℝ, impulse L θ F t s = impulse L θ (S.indicator F) t s := by
        filter_upwards [he] with s hs
        unfold impulse
        rw [hs]
      refine ⟨(hy _ ht).1.congr_ae (ae_restrict_of_ae hf),?_⟩
      rw [(hy _ ht).2]
      exact congrArg (SplitProjection.damp θ t 0 • L.S t u + ·) (intervalIntegral.integral_congr_ae (hf.mono fun _ h' _ => h'))
  sub := by
    rintro x N g x' N' g' ⟨M,he,hg⟩ ⟨M',he',hg'⟩
    exact ⟨fun t => M t - M' t,he.sub he',equation_sub A hg hg'⟩

theorem mask_equation {S : Set ℝ} (hs : MeasurableSet S) (hf : ∀ᵐ t : ℝ, t ∈ S)
    (hg : Equation q m univ T θ x N g) :
    Equation q m univ T θ x (S.indicator N) g := by
  obtain ⟨h,n,f,d,B,hn,hb,hr,ha⟩ := hg
  let p := (Prod.fst ⁻¹' S).indicator n
  have hp : LinearSource.Source q m T (S.indicator N) p d := by
    refine ⟨hn.meas.indicator (hs.preimage measurable_fst),hn.nn,?_,?_⟩
    · intro s ht
      by_cases h' : s ∈ S
      · rw [indicator_of_mem h']; exact hn.bd s ht
      · simpa [h'] using hn.nn
    intro s ht
    by_cases h' : s ∈ S
    · filter_upwards [hn.rep s ht] with z hz
      simp [p,h',hz]
    · filter_upwards with z
      simp [p,h',density]
  refine ⟨h,p,f,d,B,hp,hb,hr,?_⟩
  filter_upwards [ha] with z hz
  intro t ht
  have he : ∀ᵐ s : ℝ, LinearSource.rhs m θ univ f n z s =
      LinearSource.rhs m θ univ f p z s := by
    filter_upwards [hf] with s hs
    simp [LinearSource.rhs,LinearSource.line,p,hs]
  exact ⟨(hz t ht).1.congr_ae (ae_restrict_of_ae he),
    (hz t ht).2.trans (congrArg (density q x z + ·)
      (intervalIntegral.integral_congr_ae (he.mono fun _ h' _ => h')))⟩

theorem Solution.equation (A : Setup q m V η) (hT : 0 ≤ T)
    (hg : Solution q m T θ x N g) (hn : LinearSource.Source q m T N n b) :
    Equation q m univ T θ x N g := by
  obtain ⟨M,he,hg⟩ := hg
  obtain ⟨S,hs,hfull,heq⟩ := good_times he
  obtain ⟨g',hg',_⟩ := A.transport hT hg.1 x hn
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  have he' : Set.EqOn (S.indicator M) (S.indicator N) (Icc 0 T) := by
    intro t ht
    by_cases h : t ∈ S
    · simp [h,heq t ht h]
    · simp [h]
  have hm : Equation q m univ T θ x (S.indicator N) g := by
    obtain ⟨hd,p,f,d,B,hp,hb,hr,ha⟩ := mask_equation hs hfull hg
    exact ⟨hd,p,f,d,B,⟨hp.meas,hp.nn,fun s ht => by rw [← he' ht]; exact hp.bd s ht,
      fun s ht => by rw [← he' ht]; exact hp.rep s ht⟩,hb,hr,ha⟩
  have hu := hm.unique (mask_equation hs hfull hg') H
  obtain ⟨hd,p,f,d,B,hp,hb,hr,ha⟩ := hg'
  exact ⟨hd,p,f,d,B,hp,hb,fun s ht => by rw [hu ht]; exact hr s ht,ha⟩

/-- Killing the exceptional times only decreases the pointwise budget.
Hence the same W,Z constants work for the a.e.-in-time formulation. -/
theorem solution_wz (hw : WZLaw q m L θ a C T (Equation q m univ T θ)) :
    WZLaw q m L θ a C T (Solution q m T θ) := by
  rintro x N g ⟨M,he,hg⟩
  obtain ⟨S,hs,hfull,heq⟩ := good_times he
  obtain ⟨w⟩ := hw (mask_equation hs hfull hg)
  refine ⟨⟨w.W,w.F,?_,w.core,w.integrable,w.remainder⟩⟩
  intro s hst B hB hn
  apply w.small s hst B hB
  intro r hr
  by_cases h : r ∈ S
  · rw [indicator_of_mem h,heq r ⟨hr.1.le,hr.2.le.trans hst.2⟩ h]
    exact hn r hr
  · simpa [h] using hB

end ExactFluid.SplitBridge
end
