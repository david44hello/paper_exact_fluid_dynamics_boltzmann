-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitCutoffs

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


/-! ## Uniqueness for the bounded perturbation formula

The kernel is only strongly continuous on Y. A scalar integrating factor
makes the Volterra map contractive in a weighted supremum on every compact
time window. The unknowns do not need to be continuous. -/

theorem Restriction.bound (hr : Restriction L P) (ht : 0 ≤ T) :
    ∃ M ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, ‖L.S t x‖ ≤ M * ‖x‖ := by
  obtain ⟨M,hM,h⟩ := P.bounded T ht
  refine ⟨M,hM,fun t h' x => ?_⟩
  rw [← up_norm,hr t h'.1]
  have hu : ‖up x‖ ≤ ‖x‖ := (up_norm x).le
  exact h (ambient Space) (Or.inr rfl) t h' ‖x‖ (norm_nonneg x) _ hu

theorem volterra_zero {R : ℝ → Y →L[ℝ] Y} {K : Y →L[ℝ] Y}
    {f : ℝ → Y} (hT : 0 ≤ T) (hB : ∃ B, ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖R t x‖ ≤ M * ‖x‖)
    (hf : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => R (t-s) (f s)) volume 0 t ∧
      ‖f t‖ ≤ ‖K‖ * ‖∫ s in (0:ℝ)..t, R (t-s) (f s)‖) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  obtain ⟨B,h⟩ := hB
  let k := ‖K‖ * M + 1
  have hk : 0 < k := by unfold k; positivity
  let u := fun t => ‖f t‖ / exp (k*t)
  let A := sSup (u '' Icc 0 T)
  have bd : BddAbove (u '' Icc 0 T) := by
    refine ⟨B,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact (div_le_self (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hk.le hs.1))).trans (h s hs)
  have ha (s) (hs : s ∈ Icc 0 T) : u s ≤ A := le_csSup bd (mem_image_of_mem u hs)
  have hA : 0 ≤ A := (div_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans
    (ha 0 ⟨le_rfl,hT⟩)
  have hbound : A ≤ ‖K‖ * M * A / k := by
    refine csSup_le ((nonempty_Icc.mpr hT).image u) ?_
    rintro _ ⟨t,ht,rfl⟩
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    refine (hf t ht).2.trans ?_
    have hc : Continuous (fun s => M * A * exp (k*s)) := by fun_prop
    have hi : ‖∫ s in (0 : ℝ)..t, R (t-s) (f s)‖ ≤
        ∫ s in (0:ℝ)..t, M*A*exp (k*s) := by
      rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
      apply norm_integral_le_of_norm_le (hc.intervalIntegrable 0 t).1
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hv := (div_le_iff₀ (Real.exp_pos _)).mp (ha s ⟨hs.1.le,hs.2.trans ht.2⟩)
      rw [mul_assoc]
      exact (hb (t-s) ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1.le).trans ht.2⟩ _).trans
        (mul_le_mul_of_nonneg_left hv hM)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp hk.ne',
      smul_eq_mul, integral_exp, mul_zero, Real.exp_zero] at hi
    refine (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans ?_
    calc
      _ ≤ ‖K‖ * (M*A * (k⁻¹ * exp (k*t))) := by
        gcongr
        exact sub_le_self _ zero_le_one
      _ = _ := by ring
  have hz : A ≤ 0 := by
    have h' := (le_div_iff₀ hk).mp hbound
    unfold k at h'
    nlinarith
  intro s hs
  apply norm_le_zero_iff.mp
  simpa using (div_le_iff₀ (Real.exp_pos _)).mp ((ha s hs).trans hz)

theorem perturbation_unique (hr : Restriction L P) (hT : 0 ≤ T)
    {v w F : ℝ → Y} (hv : Continuous v)
    (hB : ∃ B, ∀ s ∈ Icc 0 T, ‖F s‖ ≤ B)
    (hF : ∀ s ∈ Icc 0 T, F s = L.K (w s))
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => L.S (t-s) (F s)) volume 0 t)
    (hj : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => L.S (t-s) (L.K (v s))) volume 0 t)
    (he : ∀ t ∈ Icc 0 T, w t + (∫ s in (0:ℝ)..t, L.S (t-s) (F s)) =
      v t + (∫ s in (0:ℝ)..t, L.S (t-s) (L.K (v s)))) :
    EqOn w v (Icc 0 T) := by
  obtain ⟨M,hM,h⟩ := hr.bound hT
  let f := fun s => L.K (v s) - F s
  have hb : ∃ B, ∀ t ∈ Icc 0 T, ‖f t‖ ≤ B := by
    obtain ⟨D,hd⟩ := hB
    obtain ⟨B,hb⟩ := isCompact_Icc.bddAbove_image
      ((L.K.continuous.comp hv).norm.continuousOn (s := Icc 0 T))
    exact ⟨B+D,fun t ht => (norm_sub_le _ _).trans
      (add_le_add (hb (mem_image_of_mem _ ht)) (hd t ht))⟩
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) :
      w t - v t = ∫ s in (0:ℝ)..t, L.S (t-s) (f s) := by
    simp only [f,map_sub,intervalIntegral.integral_sub (hj t ht) (hi t ht)]
    have hx := he t ht
    rw [show w t = _ from eq_sub_of_add_eq hx]
    abel
  have hz : ∀ s ∈ Icc 0 T, f s = 0 := by
    apply volterra_zero (R := L.S) (K := L.K) hT hb hM h
    intro t ht
    refine ⟨by simp only [f,map_sub]; exact (hj t ht).sub (hi t ht), ?_⟩
    rw [← hu t ht]
    unfold f
    rw [hF t ht,← map_sub,norm_sub_rev (w t)]
    exact L.K.le_opNorm _
  intro t ht
  apply sub_eq_zero.mp
  rw [hu t ht]
  refine (intervalIntegral.integral_congr (g := fun _ => (0 : Y)) ?_).trans (by simp)
  rw [uIcc_of_le ht.1]
  intro s hs
  simp only [hz s ⟨hs.1,hs.2.trans ht.2⟩,map_zero]


theorem Restriction.continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → ℝ} {v : X → Y} (hr : Restriction L P)
    (hT : 0 ≤ T) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ x ∈ s, u x ∈ Icc 0 T) :
    ContinuousOn (fun x => L.S (u x) (v x)) s := by
  obtain ⟨M,_,hb⟩ := hr.bound hT
  intro x hx
  have hw : Continuous (fun y => down (P.S (u y) (up (v x)))) :=
    down.continuous.comp ((P.strong _).comp hu)
  have hd : Tendsto (fun y => L.S (u y) (v y - v x)) (𝓝[s] x) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun y => M * ‖v y - v x‖)
    · filter_upwards [self_mem_nhdsWithin] with y hy using hb _ (h y hy) _
    · simpa using (((hv.sub (continuous_const (y := v x))).norm.const_mul M).continuousWithinAt
        (x := x) (s := s)).tendsto
  have hg : Tendsto (fun y => L.S (u y) (v x)) (𝓝[s] x) (𝓝 (L.S (u x) (v x))) := by
    rw [hr.apply (h x hx).1]
    refine (hw.continuousWithinAt (s := s) (x := x)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (hr.apply (h y hy).1 _).symm
  unfold ContinuousWithinAt
  simpa only [map_sub,sub_add_cancel,zero_add] using hd.add hg

theorem triangle {G : ℝ → ℝ → Y} (ht : 0 ≤ t)
    (hc : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ Icc 0 t)) :
    (∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, G s r) =
      ∫ r in (0:ℝ)..t, ∫ s in r..t, G s r := by
  let g := fun s r => (Iic s).indicator (G s) r
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 t))) := by
    rw [Measure.prod_restrict]
    have he : Function.uncurry g =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry G) := by
      ext p
      rfl
    rw [he]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (μ := (volume : Measure ℝ).prod volume)).indicator
        (measurableSet_le measurable_snd measurable_fst)
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only
    rw [intervalIntegral.integral_of_le hs.1,← integral_Icc_eq_integral_Ioc]
    unfold g
    rw [setIntegral_indicator measurableSet_Iic,
      show Icc 0 t ∩ Iic s = Icc 0 s by ext; simp; grind]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    have he : (fun s => g s r) = (Ici r).indicator (fun s => G s r) := by
      funext s
      rfl
    dsimp only
    rw [he, intervalIntegral.integral_of_le hr.2,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Ici,
      show Icc 0 t ∩ Ici r = Icc r t by ext; simp; grind]

theorem primitive_cont (L : Flow E) (x : Y) : Continuous (L.primitive x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd : HasDerivAt (L.primitive x) (L.U t x) t :=
    intervalIntegral.integral_hasDerivAt_right ((L.cont x).intervalIntegrable _ _)
      (L.cont x).aestronglyMeasurable.stronglyMeasurableAtFilter (L.cont x).continuousAt
  exact hd.continuousAt

theorem primitive_duhamel (hr : Restriction L P) (x : Y) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => L.S (t-r) (L.K (L.primitive x r))) volume 0 t ∧
    (∫ r in (0:ℝ)..t, L.S (t-r) x) =
      L.primitive x t + ∫ r in (0:ℝ)..t, L.S (t-r) (L.K (L.primitive x r)) := by
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc ht
    (hr.continuousOn ht (continuous_const.sub continuous_id')
      (L.K.continuous.comp (primitive_cont L x))
      (fun r hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)),?_⟩
  let G := fun (s r : ℝ) => L.S r (L.K (L.U (s-r) x))
  have hc : ContinuousOn (Function.uncurry G) (Icc 0 t ×ˢ Icc 0 t) :=
    hr.continuousOn ht continuous_snd
      (L.K.continuous.comp ((L.cont x).comp (continuous_fst.sub continuous_snd))) (fun _ h => h.2)
  have he (s : ℝ) (hs : 0 ≤ s) :
      (∫ r in (0:ℝ)..s, G s r) = L.S s x - L.U s x := by
    conv_rhs => rw [L.duhamel s hs,add_sub_cancel_left]
    simpa only [G,sub_sub_cancel,sub_self,sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
        (fun r => L.S (s-r) (L.K (L.U r x))) s
  have hf (r : ℝ) : (∫ s in r..t, G s r) = L.S r (L.K (L.primitive x (t-r))) := by
    unfold G
    rw [intervalIntegral.integral_comp_sub_right
      (f := fun s => L.S r (L.K (L.U s x))) r,sub_self]
    exact ((L.S r).comp L.K).intervalIntegral_comp_comm ((L.cont x).intervalIntegrable _ _)
  have hs : IntervalIntegrable (fun s => L.S s x) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      (hr.continuousOn ht continuous_id' continuous_const (fun _ h => h))
  have hh := triangle ht hc
  rw [intervalIntegral.integral_congr (g := fun s => L.S s x - L.U s x)
    (by rw [uIcc_of_le ht]; exact fun s hs => he s hs.1),
    intervalIntegral.integral_sub hs ((L.cont x).intervalIntegrable _ _)] at hh
  simp_rw [hf] at hh
  have hx := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun r => L.S (t-r) (L.K (L.primitive x r))) t
  simp only [sub_sub_cancel,sub_self,sub_zero] at hx
  rw [hx] at hh
  rw [intervalIntegral.integral_comp_sub_left (f := fun r => L.S r x) t,sub_self,sub_zero]
  exact (sub_eq_iff_eq_add'.mp hh)

end ExactFluid.SplitBridge
end
