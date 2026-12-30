-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitDual

@[expose] public section
noncomputable section
namespace ExactFluid.SplitProjection
open MeasureTheory Set Filter Topology MemoryPDE
open scoped ENNReal RealInnerProductSpace
open Real (exp)

variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E}

/-- Identification of slow coordinates in the two spaces (earlier splitting). -/
structure Lift (q : ℝ) (m : Maxwell) (L : Flow E) where
  i : E →L[ℝ] Gas
  j : E →L[ℝ] Y
  same : ∀ e, stateInY q m (i e) (j e)
  retract : ∀ e, L.P (j e) = e
  invariant : ∀ t, 0 ≤ t → ∀ e, L.S t (j e) = j (L.R t e)

/-- Continuous projection in starred coordinates, and its compatibility with Y. -/
structure Split (q : ℝ) (m : Maxwell) (L : Flow E) extends Lift q m L where
  src : Gas →L[ℝ] E
  agree : ∀ {u x}, sourceInY q m u x → src u = L.P x
  limit : ∀ {u v}, BoundedLimit u v → Tendsto (fun n => src (u n)) atTop (𝓝 (src v))

def split [FiniteDimensional ℝ E] [CompleteSpace E] {ι : Type*} [Fintype ι]
    (H : L.Estimates q m) (e : Module.Basis ι ℝ E) (I : Lift q m L) : Split q m L where
  toLift := I
  src := H.starEstimate.extend e
  agree := H.starEstimate.agree e
  limit := H.starEstimate.limit e

namespace Split
variable (D : Split q m L)
def data := D.src.comp (J m)
def fast := ContinuousLinearMap.id ℝ Gas - D.i.comp D.data
def fastSrc := ContinuousLinearMap.id ℝ Gas - (J m).comp (D.i.comp D.src)
def fastY := ContinuousLinearMap.id ℝ Y - D.j.comp L.P

theorem data_agree {u : Gas} {x : Y} (hu : stateInY q m u x) : D.data u = L.P x :=
  D.agree ((state_iff _ _ _ _).mp hu)

theorem data_limit {u : ℕ → Gas} {v : Gas} (hu : BoundedLimit u v) :
    Tendsto (fun n => D.data (u n)) atTop (𝓝 (D.data v)) :=
  D.limit (hu.map_J m)

@[simp] theorem data_i (e : E) : D.data (D.i e) = e :=
  (D.data_agree (D.same e)).trans (D.retract e)

@[simp] theorem data_fast (x : Gas) : D.data (D.fast x) = 0 := by
  change D.data (x - D.i (D.data x)) = 0
  rw [map_sub, D.data_i, sub_self]

@[simp] theorem src_fast (x : Gas) : D.src (D.fastSrc x) = 0 := by
  change D.src (x - J m (D.i (D.src x))) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (D.data_i _).symm

theorem fastSrc_bound (x : Gas) : ‖D.fastSrc x‖ ≤ ‖D.fastSrc‖ * ‖x‖ := D.fastSrc.le_opNorm x

theorem fast_commutes {t : ℝ} (ht : 0 ≤ t) (x : Y) :
    D.fastY (L.S t x) = L.S t (D.fastY x) := by
  change L.S t x - D.j (L.P (L.S t x)) = L.S t (x - D.j (L.P x))
  rw [map_sub, L.intertwine _ ht, D.invariant _ ht]
end Split

/-! ## Propagation in slow coordinates

The integrating factor puts all time-dependent sources in a single integral
with variable upper endpoint. This gives an a.e. derivative for measurable
sources, with no time differentiability of the cutoff solutions required. -/

variable {θ : ℝ → ℝ} {T t : ℝ}

def phase (θ : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, θ s
def damp (θ : ℝ → ℝ) (t s : ℝ) := exp (-(∫ r in s..t, θ r))

theorem subinterval {G : Type*} [NormedAddCommGroup G] {f : ℝ → G}
    (h : IntervalIntegrable f volume 0 T) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 t := by
  apply h.mono_set
  rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  exact Icc_subset_Icc le_rfl ht.2

theorem damp_eq (h : IntervalIntegrable θ volume 0 t) {s : ℝ} (hs : s ∈ Icc 0 t) :
    damp θ t s = exp (phase θ s - phase θ t) := by
  have hi := subinterval h hs
  have he := intervalIntegral.integral_add_adjacent_intervals hi (hi.symm.trans h)
  unfold damp phase
  congr 1
  linarith

theorem damp_le (hn : ∀ s ∈ Icc 0 t, 0 ≤ θ s) {s : ℝ} (hs : s ∈ Icc 0 t) :
    damp θ t s ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg hs.2 fun r hr => hn r ⟨hs.1.trans hr.1, hr.2⟩))

theorem phase_cont (ht : 0 ≤ t) (h : IntervalIntegrable θ volume 0 t) :
    ContinuousOn (phase θ) (Icc 0 t) := by
  rw [← uIcc_of_le ht]
  exact intervalIntegral.continuousOn_primitive_interval' h left_mem_uIcc

theorem transport {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {f : ℝ → G} {g : ℝ → H} (B : G →L[ℝ] H) (ht : 0 ≤ t)
    (hi : IntervalIntegrable f volume 0 t) (he : ∀ s ∈ Icc 0 t, B (f s) = g s) :
    IntervalIntegrable g volume 0 t ∧
      B (∫ s in (0 : ℝ)..t, f s) = ∫ s in (0 : ℝ)..t, g s := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht] at hi ⊢
    exact (B.integrable_comp hi).congr (ae_restrict_of_forall_mem measurableSet_Icc he)
  · rw [← B.intervalIntegral_comp_comm hi]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact he

namespace Flow

def out (L : Flow E) (θ : ℝ → ℝ) (t : ℝ) := exp (-phase θ t) • L.R t
def back (L : Flow E) (θ : ℝ → ℝ) (s : ℝ) := exp (phase θ s) • L.R (-s)

theorem back_cont (ht : 0 ≤ t) (h : IntervalIntegrable θ volume 0 t) :
    ContinuousOn (L.back θ) (Icc 0 t) :=
  (Real.continuous_exp.comp_continuousOn (phase_cont ht h)).smul (L.continuous_R.comp continuous_neg).continuousOn

theorem clm_scale (c : ℝ) (B : E →L[ℝ] E) (x : E) : (c • B) x = c • B x := rfl

theorem clm_add (B D : E →L[ℝ] E) (x : E) : (B+D) x = B x + D x := rfl

variable (L)
theorem back_out (θ : ℝ → ℝ) (t : ℝ) (x : E) : L.back θ t (L.out θ t x) = x := by
  simp only [back, out, clm_scale, map_smul, L.inv, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem out_back (h : IntervalIntegrable θ volume 0 t) {s : ℝ} (hs : s ∈ Icc 0 t) (x : E) :
    L.out θ t (L.back θ s x) = damp θ t s • L.R (t-s) x := by
  rw [damp_eq h hs, sub_eq_neg_add, Real.exp_add, sub_eq_add_neg, L.group]
  simp only [out, back, clm_scale, ContinuousLinearMap.comp_apply,
    map_smul, smul_smul]
  rw [mul_comm]

/-- Ordinary Y variation of constants, used only for finite-energy data. -/
def MildY (θ : ℝ → ℝ) (T : ℝ) (x : Y) (N g : ℝ → Y) : Prop :=
  ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => damp θ t s • L.S (t-s) (N s)) volume 0 t ∧
    g t = damp θ t 0 • L.S t x + ∫ s in (0 : ℝ)..t, damp θ t s • L.S (t-s) (N s)

/-- Integrated finite-dimensional dynamics. -/
def Slow (θ : ℝ → ℝ) (T : ℝ) (x : E) (N g : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => L.back θ s (N s)) volume 0 t ∧
    g t = L.out θ t (x + ∫ s in (0 : ℝ)..t, L.back θ s (N s))

variable {L} [CompleteSpace E]

theorem MildY.project {x : Y} {N g : ℝ → Y} (hy : L.MildY θ T x N g)
    (h : IntervalIntegrable θ volume 0 T) :
    L.Slow θ T (L.P x) (fun t => L.P (N t)) (fun t => L.P (g t)) := by
  intro t ht
  obtain ⟨hi,he⟩ := hy t ht
  obtain ⟨hi',he'⟩ := transport ((L.back θ t).comp L.P) ht.1 hi
    (g := fun s => L.back θ s (L.P (N s))) (by
      intro s hs
      simp only [ContinuousLinearMap.comp_apply, map_smul, L.intertwine _ (sub_nonneg.mpr hs.2)]
      rw [← map_smul, ← L.out_back (subinterval h ht) hs, L.back_out])
  refine ⟨hi', ?_⟩
  have hb : L.back θ t (L.P (g t)) =
      L.P x + ∫ s in (0 : ℝ)..t, L.back θ s (L.P (N s)) := by
    rw [he, map_add, map_add, ← he', ContinuousLinearMap.comp_apply, map_smul, L.intertwine _ ht.1]
    exact congrArg (fun e => e + L.back θ t (L.P (∫ s in (0 : ℝ)..t,
      damp θ t s • L.S (t-s) (N s)))) (L.back_out θ t (L.P x))
  rw [← hb, L.out_back (subinterval h ht) ⟨ht.1,le_rfl⟩]
  simp [damp,L.zero]

theorem Slow.lift {x : E} {N g : ℝ → E} (hg : L.Slow θ T x N g)
    (h : IntervalIntegrable θ volume 0 T) (I : Lift q m L) :
    L.MildY θ T (I.j x) (fun t => I.j (N t)) (fun t => I.j (g t)) := by
  intro t ht
  obtain ⟨hi,he⟩ := hg t ht
  obtain ⟨hi',he'⟩ := transport (I.j.comp (L.out θ t)) ht.1 hi
    (g := fun s => damp θ t s • L.S (t-s) (I.j (N s))) (by
      intro s hs
      rw [ContinuousLinearMap.comp_apply, L.out_back (subinterval h ht) hs,
        map_smul, I.invariant _ (sub_nonneg.mpr hs.2)])
  refine ⟨hi', ?_⟩
  dsimp only
  rw [he, map_add, map_add, ← he', ContinuousLinearMap.comp_apply,
    I.invariant _ ht.1]
  change I.j (damp θ t 0 • L.R t x) + _ = _
  rw [map_smul]

theorem Slow.ode {x : E} {N g : ℝ → E} (hg : L.Slow θ T x N g)
    (hT : 0 ≤ T) (h : IntervalIntegrable θ volume 0 T) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T →
      HasDerivAt g (L.A (g t) - θ t • g t + N t) t := by
  have hi := (hg T ⟨hT,le_rfl⟩).1
  have hd := hi.ae_hasDerivAt_integral
  have hh := h.ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hd hh
  filter_upwards [hd,hh,show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton],
    show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t hN hθ h0 ht
  intro hmem
  have hp : HasDerivAt (phase θ) (θ t) t := hθ hmem 0 ⟨le_rfl,hT⟩
  have ho := hp.neg.exp.smul (L.deriv t)
  have hi' := (hasDerivAt_const t x).add (hN hmem 0 ⟨le_rfl,hT⟩)
  have hd' := ho.clm_apply hi'
  have hem : Icc (0 : ℝ) T ∈ 𝓝 t :=
    Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm h0)) (lt_of_le_of_ne hmem.2 ht)
  have he := hd'.congr_of_eventuallyEq
    (show g =ᶠ[𝓝 t] _ from (eventually_mem_set.mpr hem).mono fun s hs => (hg s hs).2)
  rw [zero_add] at he
  convert he using 1
  change _ = _ + L.out θ t (L.back θ t (N t))
  rw [L.out_back (subinterval h hmem) ⟨hmem.1,le_rfl⟩, (hg t hmem).2]
  simp only [out, damp, intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    one_smul, sub_self, L.zero, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.neg_apply,
    clm_add, clm_scale, ContinuousLinearMap.comp_apply,
    map_smul, smul_smul]
  module
end Flow


/-! ## Passage from cutoff data to arbitrary sources -/

variable {x : Gas} {N g : ℝ → Gas}

/-- The Y formula for velocity cutoffs and the subsequence conclusion of
Lemma 2.2(iii), applied to each subsequence at a fixed time. -/
structure Cutoffs (q : ℝ) (m : Maxwell) (L : Flow E) (θ : ℝ → ℝ)
    (T : ℝ) (x : Gas) (N g : ℝ → Gas) where
  approx : ℕ → ℝ → Gas
  onY : ∀ n, ∃ (a : Y) (F y : ℝ → Y),
    stateInY q m (cut x n) a ∧
    (∀ s ∈ Icc 0 T, sourceInY q m (cut (N s) n) (F s)) ∧
    (∀ t ∈ Icc 0 T, stateInY q m (approx n t) (y t)) ∧
    L.MildY θ T a F y
  subseq : ∀ t ∈ Icc 0 T, ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    ∃ r : ℕ → ℕ, BoundedLimit (fun n => approx (k (r n)) t) (g t)

namespace Split
variable (D : Split q m L)

theorem projected_limit (c : Cutoffs q m L θ T x N g) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => D.data (c.approx n t)) atTop (𝓝 (D.data (g t))) := by
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨r,hr⟩ := c.subseq t ht k hk
  exact ⟨r,D.data_limit hr⟩

theorem force_limit (ht : 0 ≤ t) (h : IntervalIntegrable θ volume 0 t)
    {B : ℝ} (hb : ∀ s ∈ Icc 0 t, ‖N s‖ ≤ B)
    (hi : ∀ n, IntervalIntegrable
      (fun s => L.back θ s (D.src (cut (N s) n))) volume 0 t) :
    IntervalIntegrable (fun s => L.back θ s (D.src (N s))) volume 0 t ∧
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, L.back θ s (D.src (cut (N s) n))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, L.back θ s (D.src (N s)))) := by
  let f := fun (n : ℕ) s => L.back θ s (D.src (cut (N s) n))
  let F := fun s => L.back θ s (D.src (N s))
  let d := fun s => ‖L.back θ s‖ * (‖D.src‖ * B)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hm (n : ℕ) : AEStronglyMeasurable (f n) μ := (hi n).1.1
  have hd : Integrable d μ :=
    (ContinuousOn.intervalIntegrable_of_Icc ht
      ((Flow.back_cont (L := L) ht h).norm.mul continuousOn_const)).1
  have hdom (n : ℕ) : ∀ᵐ s ∂μ, ‖f n s‖ ≤ d s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((L.back θ s).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((D.src.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((cut_le _ _).trans (hb s ⟨hs.1.le,hs.2⟩)) (norm_nonneg _))) (norm_nonneg _))
  have hl : ∀ᵐ s ∂μ, Tendsto (fun n => f n s) atTop (𝓝 (F s)) :=
    Eventually.of_forall fun s =>
      ((L.back θ s).continuous.tendsto _).comp (D.limit (cut_limit (N s)))
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hd.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_
    filter_upwards [ae_all_iff.mpr hdom,hl] with s hs hs'
    exact le_of_tendsto hs'.norm (Eventually.of_forall hs)
  · simp only [intervalIntegral.integral_of_le ht]
    exact tendsto_integral_of_dominated_convergence d hm hd hdom hl

variable [CompleteSpace E]

theorem cutoff_slow (c : Cutoffs q m L θ T x N g) (h : IntervalIntegrable θ volume 0 T)
    (n : ℕ) :
    L.Slow θ T (D.data (cut x n)) (fun s => D.src (cut (N s) n))
      (fun t => D.data (c.approx n t)) := by
  obtain ⟨a,F,y,ha,hF,hy,hs⟩ := c.onY n
  intro t ht
  have hp := hs.project h t ht
  obtain ⟨hi,he⟩ := transport (ContinuousLinearMap.id ℝ E) ht.1 hp.1
    (g := fun s => L.back θ s (D.src (cut (N s) n))) (by
      intro s hst
      rw [D.agree (hF s ⟨hst.1,hst.2.trans ht.2⟩)]
      rfl)
  refine ⟨hi,?_⟩
  dsimp only
  rw [D.data_agree ha, D.data_agree (hy t ht), ← he]
  exact hp.2

/-- Integrated slow equation without a support assumption. -/
theorem propagate (c : Cutoffs q m L θ T x N g) (h : IntervalIntegrable θ volume 0 T)
    {B : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖N s‖ ≤ B) :
    L.Slow θ T (D.data x) (fun s => D.src (N s)) (fun t => D.data (g t)) := by
  intro t ht
  have hn (n : ℕ) := D.cutoff_slow c h n t ht
  obtain ⟨hi,hl⟩ := D.force_limit ht.1 (subinterval h ht)
    (N := N) (fun s hs => hb s ⟨hs.1,hs.2.trans ht.2⟩) (fun n => (hn n).1)
  refine ⟨hi,tendsto_nhds_unique (D.projected_limit c ht) ?_⟩
  have he := ((L.out θ t).continuous.tendsto _).comp ((D.data_limit (cut_limit x)).add hl)
  exact he.congr' (Eventually.of_forall fun n => (hn n).2.symm)
end Split


/-! ## Subtracting the lifted slow solution -/

namespace Flow
theorem out_cont (ht : 0 ≤ t) (h : IntervalIntegrable θ volume 0 t) :
    ContinuousOn (L.out θ) (Icc 0 t) :=
  (Real.continuous_exp.comp_continuousOn (phase_cont ht h).neg).smul L.continuous_R.continuousOn

variable {a : E} {F y : ℝ → E}

theorem Slow.continuous (hy : L.Slow θ T a F y) (hT : 0 ≤ T)
    (h : IntervalIntegrable θ volume 0 T) : ContinuousOn y (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hy T ⟨hT,le_rfl⟩).1 left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  exact ((out_cont (L := L) hT h).clm_apply
    (continuousOn_const (c := a) |>.add hc)).congr (fun t ht => (hy t ht).2)

theorem Slow.source_integrable (hy : L.Slow θ T a F y) (hT : 0 ≤ T)
    (h : IntervalIntegrable θ volume 0 T) {B : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖F s‖ ≤ B) :
    IntervalIntegrable F volume 0 T := by
  have hi := (hy T ⟨hT,le_rfl⟩).1
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hi ⊢
  have hm := (out_cont (L := L) hT h).aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have ha := hc.comp_aestronglyMeasurable (hm.prodMk hi.1)
  have he : AEStronglyMeasurable F (volume.restrict (Icc 0 T)) := by
    apply ha.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [L.out_back (subinterval h hs) ⟨hs.1,le_rfl⟩]
    simp [damp,L.zero]
  exact (integrableOn_const (C := B) (s := Icc 0 T) (by finiteness)).mono' he
    (ae_restrict_of_forall_mem measurableSet_Icc hb)
end Flow

/-- Two elementary interfaces to the linear PDE theory on the given window.
A finite-energy mild solution which represents bounded data and source solves
the same equation in physical coordinates. Solutions can be subtracted. -/
structure LinearLaws (q : ℝ) (m : Maxwell) (L : Flow E) (θ : ℝ → ℝ) (T : ℝ)
    (Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop) : Prop where
  ofY : ∀ {x N g a F y}, stateInY q m x a →
    (∀ s ∈ Icc 0 T, sourceInY q m (N s) (F s)) →
    (∀ t ∈ Icc 0 T, stateInY q m (g t) (y t)) →
    (∃ B : ℝ, ∀ s ∈ Icc 0 T, ‖N s‖ ≤ B) →
    IntervalIntegrable F volume 0 T → ContinuousOn y (Icc 0 T) → ContinuousOn g (Icc 0 T) →
    L.MildY θ T a F y → Sol x N g
  sub : ∀ {x N g x' N' g'}, Sol x N g → Sol x' N' g' →
    Sol (x-x') (fun t => N t - N' t) (fun t => g t - g' t)

namespace Split
variable {Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop} (D : Split q m L) [CompleteSpace E]

theorem slow_solution (hl : LinearLaws q m L θ T Sol) (hT : 0 ≤ T)
    (h : IntervalIntegrable θ volume 0 T) {B : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖N s‖ ≤ B)
    (hs : L.Slow θ T (D.data x) (fun s => D.src (N s)) (fun t => D.data (g t))) :
    Sol (D.i (D.data x)) (fun s => J m (D.i (D.src (N s)))) (fun t => D.i (D.data (g t))) := by
  have hc := hs.continuous hT h
  have hu (s : ℝ) (hst : s ∈ Icc 0 T) : ‖D.src (N s)‖ ≤ ‖D.src‖ * B :=
    (D.src.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb s hst) (norm_nonneg _))
  have hi := hs.source_integrable hT h hu
  refine hl.ofY (D.same _) (fun s _ => (state_iff _ _ _ _).mp (D.same _))
    (fun t _ => D.same _) ?_ ?_ (D.j.continuous.comp_continuousOn hc)
    (D.i.continuous.comp_continuousOn hc) (hs.lift h D.toLift)
  · refine ⟨‖(J m).comp D.i‖ * (‖D.src‖ * B), fun s hst => ?_⟩
    exact (((J m).comp D.i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu s hst) (norm_nonneg _))
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at hi ⊢
    exact D.j.integrable_comp hi

theorem fast_solution (hl : LinearLaws q m L θ T Sol) (hT : 0 ≤ T)
    (h : IntervalIntegrable θ volume 0 T) {B : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖N s‖ ≤ B)
    (c : Cutoffs q m L θ T x N g) (hg : Sol x N g) :
    Sol (D.fast x) (fun s => D.fastSrc (N s)) (fun t => D.fast (g t)) :=
  hl.sub hg (D.slow_solution hl hT h hb (D.propagate c h hb))

theorem vanishes (h : IntervalIntegrable θ volume 0 T)
    {B : ℝ} (hb : ∀ s ∈ Icc 0 T, ‖N s‖ ≤ B) (c : Cutoffs q m L θ T x N g)
    (hx : D.data x = 0) (hn : ∀ s ∈ Icc 0 T, D.src (N s) = 0) (ht : t ∈ Icc 0 T) :
    D.data (g t) = 0 := by
  have he := (D.propagate c h hb t ht).2
  have hz : (∫ s in (0 : ℝ)..t, L.back θ s (D.src (N s))) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : E)) ?_).trans (by simp)
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [hn s ⟨hs.1, hs.2.trans ht.2⟩, map_zero]
  simpa only [hx,hz,add_zero,map_zero] using he
end Split

end ExactFluid.SplitProjection
end
