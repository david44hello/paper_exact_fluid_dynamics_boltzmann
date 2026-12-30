-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitTail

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


/-! # Lemma 2.3, spectral projection and propagation on polynomial sources

Import this module for kinetic_split and kinetic_split_strong. The latter
keeps the common Hilbert projection Q, its estimates, the real coordinates
and both identifications of slow vectors. The slow density equality holds
for each vector, almost everywhere on phase space.

* SplitKinetic restricts the kinetic flow to the real Hilbert space, links
  the two conjugations and proves the integral formula for kernels with
  jointly measurable representatives.
* SplitConvolution and SplitCutoffs turn the linear characteristic formula
  into Bochner integrals and prove convergence of the velocity truncations.
* SplitVolterra and SplitEstimates identify the small evolution from the
  W,Z construction and obtain all the estimates required by SplitDual.
* SplitLaws transfers the mild equation back to characteristics, including
  the distinction between a.e. time classes and pointwise-in-time sources.
* SplitAssembly constructs the real finite-dimensional group and generator
  and proves the combined result given a small Hilbert evolution.
* SplitTail constructs that evolution by inversion on the bounded path
  space. Here we change the reference semigroup in Duhamel's formula and
  choose the common velocity cutoff by Schur estimates.

The velocity identity Kinetic.CollisionAction, the hypotheses of the
earlier spectral theory, and the polynomial collision estimates are inputs.
-/

section Coordinates
variable {F : Flow (realSlow P.S γ)} (D : Split q m F)

theorem slow_actual (hj : ∀ e, up (D.j e) = e) (e : realSlow P.S γ) :
    Spectrum.actual m e =ᵐ[volume] fun z => (density q (D.i e) z : ℂ) := by
  filter_upwards [up_ae (D.j e),state_density (D.same e)] with z hz he
  rw [hj] at hz
  simp only [Spectrum.actual,hz,he,rootM,Complex.ofReal_mul]

theorem Matches.data_proj (h : Matches Q F) {x : Gas} {u : Y} (hx : stateInY q m x u) :
    (D.data x : Space) = Q.proj (up u) := by rw [D.data_agree hx,h.proj]

theorem Matches.source_proj (h : Matches Q F) {x : Gas} {u : Y} (hx : sourceInY q m x u) :
    (D.src x : Space) = Q.proj (up u) := by rw [D.agree hx,h.proj]

end Coordinates

/-! ## Change of the reference semigroup

All integrals in this section are in the real Hilbert space. Associativity
is proved on the finite time triangle, using strong continuity only. -/

def Variation (R S : Family) (K : Y →L[ℝ] Y) : Prop :=
  ∀ t ≥ (0:ℝ), ∀ x, S t x = R t x + conv R (fun s => K (S s x)) t

def LocalBound (S : Family) : Prop :=
  ∀ T ≥ (0:ℝ), ∃ M ≥ (0:ℝ), ∀ t ∈ Icc 0 T, ∀ x, ‖S t x‖ ≤ M * ‖x‖

variable {R S U : Family} {K B : Y →L[ℝ] Y}

theorem conv_sub (h : Strong R) {f g : ℝ → Y} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    conv R (fun s => f s - g s) t = conv R f t - conv R g t := by
  unfold conv
  simp only [map_sub]
  exact intervalIntegral.integral_sub (h.interval hf _ _ _) (h.interval hg _ _ _)

theorem conv_neg (R : Family) (f : ℝ → Y) (t : ℝ) :
    conv R (fun s => -f s) t = -conv R f t := by simp only [conv,map_neg,intervalIntegral.integral_neg]

theorem conv_zero (h : Strong R) (hb : LocalBound R) (K : Y →L[ℝ] Y)
    {d : ℝ → Y} (hd : Continuous d) (he : ∀ t ≥ 0, d t = conv R (fun s => K (d s)) t)
    (ht : 0 ≤ t) : d t = 0 := by
  let f := fun s => K (d s)
  have hc : Continuous f := K.continuous.comp hd
  obtain ⟨M,hM,hb⟩ := hb _ ht
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image (hc.norm.continuousOn (s := Icc 0 t))
  have hz : ∀ s ∈ Icc 0 t, f s = 0 := by
    refine volterra_zero (K := K) ht ⟨D,fun s hs => hD (mem_image_of_mem _ hs)⟩ hM hb ?_
    intro s hs
    refine ⟨h.interval hc _ _ _,?_⟩
    change ‖K (d s)‖ ≤ _
    rw [he s hs.1]
    exact K.le_opNorm _
  rw [he t ht]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : Y)) ?_).trans (by simp)
  rw [uIcc_of_le ht]
  intro s hs
  change R (t-s) (f s) = 0
  rw [hz s hs,map_zero]

theorem conv_variation (h : Strong R) (hs : Strong S) (hS : Variation R S K)
    {f : ℝ → Y} (hf : Continuous f) (ht : 0 ≤ t) :
    conv S f t - conv R f t = conv R (fun r => K (conv S f r)) t := by
  let G := fun (r s : ℝ) => R (t-r) (K (S (r-s) (f s)))
  have hc : Continuous (Function.uncurry G) :=
    h.apply (continuous_const.sub continuous_fst)
      (K.continuous.comp (hs.apply (continuous_fst.sub continuous_snd) (hf.comp continuous_snd)))
  have h₁ (s : ℝ) (hs' : s ∈ Icc 0 t) :
      S (t-s) (f s) - R (t-s) (f s) = ∫ r in s..t, G r s := by
    rw [hS _ (sub_nonneg.mpr hs'.2),add_sub_cancel_left]
    let H := fun r => R (t-s-r) (K (S r (f s)))
    have hm (r : ℝ) : G r s = H (r-s) := by
      unfold G H
      rw [show t-s-(r-s) = t-r by ring]
    simp_rw [hm]
    rw [intervalIntegral.integral_comp_sub_right,sub_self]
    rfl
  have h₂ (r : ℝ) : (∫ s in (0:ℝ)..r, G r s) = R (t-r) (K (conv S f r)) :=
    ((R (t-r)).comp K).intervalIntegral_comp_comm (hs.interval hf r 0 r)
  unfold conv at *
  rw [← intervalIntegral.integral_sub (hs.interval hf t 0 t) (h.interval hf t 0 t)]
  refine (intervalIntegral.integral_congr (g := fun s => ∫ r in s..t, G r s)
    (by rw [uIcc_of_le ht]; exact h₁)).trans ?_
  rw [← triangle (G := G) ht hc.continuousOn]
  exact intervalIntegral.integral_congr fun r _ => h₂ r

theorem change_reference (h : Strong R) (hb : LocalBound R) (hs : Strong S)
    (hu : ∀ x, Continuous (fun t => U t x)) (hS : Variation R S K)
    (hU : Variation R U B) : Variation S U (B-K) := by
  intro t ht x
  let u := fun s => U s x
  let v := fun s => S s x
  let f := fun s => (B-K) (u s)
  let d := fun s => u s - v s - conv S f s
  have hc : Continuous u := hu x
  have hv : Continuous v := hs.apply continuous_id' continuous_const
  have hf : Continuous f := (B-K).continuous.comp hc
  have hd : Continuous d := (hc.sub hv).sub (hs.conv_cont hf)
  suffices d t = 0 by
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp this)
  apply conv_zero h hb K hd _ ht
  intro r hr
  have he : (fun s => K (d s)) =
      fun s => (B (u s) - K (v s) - f s) - K (conv S f s) := by
    funext s
    change K (u s - v s - conv S f s) = B (u s) - K (v s) -
        (B (u s) - K (u s)) - K (conv S f s)
    rw [map_sub,map_sub]
    abel
  have hB := B.continuous.comp hc
  have hK := K.continuous.comp hv
  erw [he,conv_sub h ((hB.sub hK).sub hf) (K.continuous.comp (hs.conv_cont hf)),
    conv_sub h (hB.sub hK) hf,conv_sub h hB hK,← conv_variation h hs hS hf hr]
  change U r x - S r x - conv S f r = _
  rw [hU r hr,hS r hr]
  dsimp only [Function.comp_def,Pi.sub_apply,u,v]
  abel

theorem add_of_variation (hs : Strong S) (hb : LocalBound S)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, S (s+t) x = S s (S t x))
    (hu : ∀ x, Continuous (fun t => U t x)) (hU : Variation S U K)
    {r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : Y) :
    U (t+r) x = U t (U r x) := by
  let f := fun s => K (U s x)
  let d := fun t => U (t+r) x - U t (U r x)
  have hc : Continuous f := K.continuous.comp (hu x)
  have hd : Continuous d := ((hu x).comp (continuous_id'.add continuous_const)).sub (hu _)
  apply sub_eq_zero.mp
  refine conv_zero hs hb K hd ?_ ht
  intro s h
  have he : conv S f (s+r) =
      S s (conv S f r) + conv S (fun w => f (w+r)) s := by
    let g := fun w => S (s+r-w) (f w)
    have hi (a b : ℝ) : IntervalIntegrable g volume a b := hs.interval hc _ _ _
    unfold conv
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r (s+r))]
    congr 1
    · rw [← (S s).intervalIntegral_comp_comm (hs.interval hc _ _ _)]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr]
      intro w hw
      change S (s+r-w) (f w) = _
      rw [add_sub_assoc,hadd s _ h (sub_nonneg.mpr hw.2)]
    · have h' := intervalIntegral.integral_comp_add_right (a := 0) (b := s) g r
      rw [zero_add] at h'
      rw [← h']
      apply intervalIntegral.integral_congr
      intro w _
      change S (s+r-(w+r)) (f (w+r)) = _
      rw [add_sub_add_right_eq_sub]
  have hg : U (s+r) x = S s (U r x) + conv S (fun w => f (w+r)) s := by
    rw [hU _ (add_nonneg h hr),hadd _ _ h hr]
    change S s (S r x) + conv S f (s+r) = _
    rw [he,← add_assoc,← map_add]
    exact congrArg (fun y => S s y + conv S (fun w => f (w+r)) s) (hU r hr x).symm
  have hf : Continuous (fun w => f (w+r)) := hc.comp (continuous_id'.add continuous_const)
  have hz : Continuous (fun s => K (U s (U r x))) := K.continuous.comp (hu (U r x))
  change U (s+r) x - U s (U r x) = _
  rw [hg,hU s h,add_sub_add_left_eq_sub,← conv_sub hs hf hz]
  simp only [d,map_sub,f]


namespace Kinetic
variable (P : LinearData m)

def free (t : ℝ) : Y →L[ℝ] Y := down.comp (((P.U t).restrictScalars ℝ).comp up)
def kernel : Y →L[ℝ] Y := down.comp ((P.K.restrictScalars ℝ).comp up)

theorem strong_free : Strong (free P) :=
  down.continuous.comp (P.freeCont.comp (continuous_fst.prodMk
    (up.continuous.comp continuous_snd)))

theorem up_free (ht : 0 ≤ t) (x : Y) : up (free P t x) = P.U t (up x) := by
  change up (down (P.U t (up x))) = _
  rw [up_down,P.free_real ht,show realPart (up x) = up x from up_real _]

theorem up_kernel (x : Y) : up (kernel P x) = P.K (up x) := by
  change up (down (P.K (up x))) = _
  rw [up_down,P.realK,show realPart (up x) = up x from up_real _]

theorem free_bound (ht : 0 ≤ t) (x : Y) : ‖free P t x‖ ≤ exp (-P.ν*t)*‖x‖ := by
  rw [← up_norm,up_free P ht]
  simpa using P.freeY ht (up x)

theorem local_free : LocalBound (free P) := by
  intro T _
  exact ⟨1,zero_le_one,fun s hs x =>
    (free_bound P hs.1 x).trans (mul_le_mul_of_nonneg_right (P.small_free hs.1) (norm_nonneg _))⟩

theorem local_full : LocalBound (full P.evolution) := by
  intro T hT
  obtain ⟨M,hM,h⟩ := P.evolution.bounded T hT
  refine ⟨M,hM,fun s hs x => ?_⟩
  have he : RealFlow P.evolution := P.commutes
  rw [← up_norm,up_full he hs.1]
  exact h _ (Or.inr rfl) s hs _ (norm_nonneg x) _ (show ‖up x‖ ≤ ‖x‖ from (up_norm x).le)

theorem strong_full : Strong (full P.evolution) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let S := full P.evolution
  let T := max u.1 0 + 1
  have ht : u.1 < T := (le_max_left u.1 0).trans_lt (lt_add_one _)
  have hT : 0 ≤ T := le_trans (le_max_right _ _) (lt_add_one _).le
  obtain ⟨M,hM,hb⟩ := local_full P T hT
  have he (s : ℝ) (hs : s < T) (x : Y) : ‖S s x‖ ≤ (M+1)*‖x‖ := by
    rcases le_or_gt 0 s with h|h
    · exact (hb _ ⟨h,hs.le⟩ x).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    change ‖down (P.T s (up x))‖ ≤ _
    rw [P.negative s h,down_up]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_left hM)
  have hz : Tendsto (fun v : ℝ × Y => S v.1 (v.2-u.2)) (𝓝 u) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun v => (M+1) * ‖v.2-u.2‖)
    · filter_upwards [(continuous_fst.tendsto u).eventually (gt_mem_nhds ht)] with v hv
      exact he _ hv _
    · simpa using (show Continuous (fun v : ℝ × Y => (M+1)*‖v.2-u.2‖) by fun_prop).tendsto u
  have hc : Continuous (fun v : ℝ × Y => S v.1 u.2) :=
    down.continuous.comp ((P.strong _).comp continuous_fst)
  unfold ContinuousAt
  simpa only [map_sub,sub_add_cancel,zero_add] using hz.add (hc.tendsto u)

theorem full_law (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Y) :
    full P.evolution (s+t) x = full P.evolution s (full P.evolution t x) := by
  have he : RealFlow P.evolution := P.commutes
  change down (P.evolution.S (s+t) (up x)) =
    down (P.evolution.S s (up (full P.evolution t x)))
  rw [up_full he ht]
  exact congrArg down (P.linear.1.add s t hs ht (up x))

theorem full_variation : Variation (free P) (full P.evolution) (kernel P) := by
  intro t ht x
  have hc : Continuous (fun s => P.U (t-s) (P.K (P.T s (up x)))) :=
    P.freeCont.comp ((continuous_const.sub continuous_id').prodMk
      (P.K.continuous.comp (P.strong _)))
  change down (P.T t (up x)) = down (P.U t (up x)) + _
  rw [P.duhamel t ht,map_add,← down.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  have he : RealFlow P.evolution := P.commutes
  change down (P.U (t-s) (P.K (P.evolution.S s (up x)))) =
    down (P.U (t-s) (up (kernel P (full P.evolution s x))))
  rw [up_kernel,up_full he hs.1]

/-- The full-semigroup formula and semigroup law follow from the two
free-transport perturbation formulas. -/
theorem small_exists {C : Y →L[ℝ] Y} {β : ℝ} (hβ : β < P.ν)
    (hsmall : ‖kernel P - C‖ ≤ (P.ν - β)/2) :
    ∃ A : Small P.evolution, A.K = C ∧ A.Decays β := by
  let D : TailProblem :=
    ⟨free P,kernel P - C,β,P.ν,hβ,strong_free P,fun _ ht => free_bound P ht,hsmall⟩
  have hU : Variation (free P) D.U (kernel P - C) := fun _ ht => D.variation ht
  have hv := change_reference (strong_free P) (local_free P) (strong_full P)
    D.cont_U (full_variation P) hU
  rw [sub_right_comm,sub_self,zero_sub] at hv
  have he (t : ℝ) (ht : 0 ≤ t) (x : Y) : full P.evolution t x =
      D.U t x + conv (full P.evolution) (fun s => C (D.U s x)) t := by
    have h := hv _ ht x
    change D.U t x = _ + conv _ (fun s => -C (D.U s x)) _ at h
    rw [conv_neg,← sub_eq_add_neg] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  have hadd : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, D.U (t+s) x = D.U t (D.U s x) :=
    fun _ _ ht hs => add_of_variation (strong_full P) (local_full P) (full_law P) D.cont_U hv ht hs
  have hz (x : Y) : D.U 0 x = x := by
    have h : full P.evolution 0 x = x := by
      change down (P.T 0 (up x)) = _
      rw [P.linear.1.zero,down_up]
    simpa [h,conv,eq_comm] using he 0 le_rfl x
  exact ⟨⟨D.U,C,hz,hadd,D.cont_U,fun t _ x =>
    (strong_full P).interval (C.continuous.comp (D.cont_U x)) _ _ _,he⟩,
    rfl,2,by norm_num,fun t _ => D.decay t⟩
end Kinetic


/-! ## Selection of the kinetic cutoff from the two Schur estimates -/

def region (V : ℝ) := {z : Phase | ‖z.2‖ < V}

theorem region_meas (V : ℝ) : MeasurableSet (region V) :=
  measurableSet_lt measurable_snd.norm measurable_const

def clip (V : ℝ) (x : Y) : Y :=
  ((Lp.memLp x).indicator (region_meas V).nullMeasurableSet).toLp _

theorem clip_eq (V : ℝ) (x : Y) :
    ⇑(clip V x) =ᵐ[volume] (region V).indicator (⇑x) := MemLp.coeFn_toLp _

def clipL (V : ℝ) : Y →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := clip V
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [clip_eq V (x+y),Lp.coeFn_add x y,clip_eq V x,clip_eq V y,
          Lp.coeFn_add (clip V x) (clip V y)] with z h₁ h₂ h₃ h₄ h₅
        by_cases h : z ∈ region V
        · rw [h₁,h₅,Pi.add_apply,h₃,h₄,indicator_of_mem h,indicator_of_mem h,
            indicator_of_mem h,h₂,Pi.add_apply]
        · simp only [h₁,h₃,h₄,h₅,Pi.add_apply,indicator_of_notMem h,zero_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [clip_eq V (c • x),Lp.coeFn_smul c x,clip_eq V x,
          Lp.coeFn_smul c (clip V x)] with z h₁ h₂ h₃ h₄
        by_cases h : z ∈ region V
        · rw [RingHom.id_apply,h₁,h₄,Pi.smul_apply,h₃,indicator_of_mem h,indicator_of_mem h,
            h₂,Pi.smul_apply]
        · simp only [RingHom.id_apply,h₁,h₃,h₄,Pi.smul_apply,indicator_of_notMem h,smul_zero] }
    1 fun x => by
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [clip_eq V x] with z he
      change ‖clip V x z‖ ≤ _
      by_cases h : z ∈ region V <;> simp [he,h]

namespace Kinetic
variable (P : LinearData m)

def core (V : ℝ) : Y →L[ℝ] Y := (clipL V).comp (kernel P)

theorem tail_bound (hk : Flights.GradCutoffs P.K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V₀, ∀ V > V₀, ‖kernel P - core P V‖ ≤ δ := by
  obtain ⟨b,hb,h⟩ := hk
  let ε := δ^2/(b+1)
  have he : 0 < ε := by unfold ε; positivity
  have hed : ε*b ≤ δ^2 := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨L,⟨R,_,D,_,k,_,hs,hL⟩,k',ha,hsch,_⟩ := h ε he
  refine ⟨R,fun V hV => ContinuousLinearMap.opNorm_le_bound _ hδ.le fun x => ?_⟩
  have hl : ‖(kernel P - core P V) x‖ ≤ ‖(P.K - L) (up x)‖ := by
    change ‖kernel P x - clip V (kernel P x)‖ ≤ _
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (kernel P x) (clip V (kernel P x)),clip_eq V (kernel P x),
      Lp.coeFn_sub (P.K (up x)) (L (up x)),hL (up x),up_ae (kernel P x)] with z hx hc hd hl hu
    rw [hx,Pi.sub_apply,hc]
    by_cases h : ‖z.2‖ < V
    · rw [indicator_of_mem (show z ∈ region V from h),sub_self,norm_zero]
      exact norm_nonneg _
    have hlz : L (up x) z = 0 := by
      rw [hl]
      simp [hs _ (hV.trans_le (not_lt.mp h))]
    change ‖kernel P x z - _‖ ≤ ‖(P.K (up x) - L (up x)) z‖
    rw [indicator_of_notMem (show z ∉ region V from h),hd,Pi.sub_apply,hlz,
      sub_zero,sub_zero,← up_kernel P x,hu,Complex.norm_real]
  apply hl.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have hsq := Flights.schur_Y hsch he hb ha (up x)
  rw [up_norm] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right hed (sq_nonneg _))

/-- Physical identification of the collision part of LinearData. -/
def CollisionAction : Prop :=
  ∀ x, ∀ᵐ z : Phase, realDensity m (kernel P x) z =
    LinearSource.K m (fun w => realDensity m x (z.1,w)) z.2

theorem core_action (h : CollisionAction P) (V : ℝ) (x : Y) :
    ∀ᵐ z : Phase, realDensity m (core P V x) z =
      LinearSource.core m V (fun p => realDensity m x p.2) (0,z) := by
  filter_upwards [h x,clip_eq V (kernel P x)] with z hz he
  rw [LinearSource.core_eq]
  change rootM m z * clip V (kernel P x) z = _
  by_cases hv : ‖z.2‖ < V
  · rw [he,indicator_of_mem (show z ∈ region V from hv),ite_eq_left hv]
    exact hz
  · rw [he,indicator_of_notMem (show z ∉ region V from hv),mul_zero,ite_eq_right hv]

theorem small_kinetic (hk : Flights.GradCutoffs P.K) (hK : CollisionAction P)
    {β : ℝ} (hβ : β < P.ν) :
    ∃ V₀, ∀ V > V₀, ∃ A : Small P.evolution, A.Core m V ∧ A.Decays β := by
  obtain ⟨V₀,h⟩ := tail_bound P hk (half_pos (sub_pos.mpr hβ))
  refine ⟨V₀,fun V hV => ?_⟩
  obtain ⟨A,hA,hd⟩ := small_exists P hβ (h V hV)
  refine ⟨A,?_,hd⟩
  unfold Small.Core
  rw [hA]
  exact core_action P hK V
end Kinetic

/-- Lemma 2.3 on the actual hard-sphere equation. Both the Hilbert tail
and the polynomial tail use the same sufficiently large cutoff. -/
theorem kinetic_split_strong (P : LinearData m) (hcut : Flights.GradCutoffs P.K)
    (hK : Kinetic.CollisionAction P) (riesz : RieszTheorem) (R : R1 q) (G : GainLarge q m)
    {β : ℝ} (hβ : β < P.ν) (hc : Spectrum.cut P.T β γ)
    (hη : 0 < η) (hs : η < 1/4) (hle : η ≤ G.η) (hrate : ∀ z, β ≤ η * nu m z) :
    ∃ a b, 0 < a ∧ a < γ ∧ γ < b ∧ b < β ∧ StrongResult q m P.evolution γ a b := by
  obtain ⟨V₀,h⟩ := Kinetic.small_kinetic P hcut hK hβ
  let V := max V₀ G.V + 1
  obtain ⟨A,hA,hd⟩ := h V ((le_max_left _ _).trans_lt (lt_add_one _))
  let data : LinearSource.Setup q m V η :=
    ⟨R,G,(le_max_right _ _).trans_lt (lt_add_one _),hη,hs,hle⟩
  exact linear_result_of_small_strong data P hcut riesz hβ hc hrate A hA hd

/-- Projection and propagation without exposing the auxiliary splitting witnesses. -/
theorem kinetic_split (P : LinearData m) (hcut : Flights.GradCutoffs P.K)
    (hK : Kinetic.CollisionAction P) (riesz : RieszTheorem) (R : R1 q) (G : GainLarge q m)
    {β : ℝ} (hβ : β < P.ν) (hc : Spectrum.cut P.T β γ)
    (hη : 0 < η) (hs : η < 1/4) (hle : η ≤ G.η) (hrate : ∀ z, β ≤ η * nu m z) :
    ∃ a b, 0 < a ∧ a < γ ∧ γ < b ∧ b < β ∧ Result q m P.evolution γ a b := by
  obtain ⟨a,b,ha,h₁,h₂,hb,h⟩ := kinetic_split_strong P hcut hK riesz R G hβ hc hη hs hle hrate
  exact ⟨a,b,ha,h₁,h₂,hb,h.result⟩

end ExactFluid.SplitBridge
end
