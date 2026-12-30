-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingLinear

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. The closed space of paths continuous along almost every characteristic. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


variable {m : Maxwell} {γ q : ℝ} {x y : Path} {f g : Representative}

def AlongContinuous (f : Representative) : Prop :=
  ∀ᵐ z : Phase, Continuous (fun t : ℝ≥0 => trace f z t)

/-- A representative of the stored, time-weighted state, with one
exceptional set for continuity along the whole positive characteristic. -/
structure RegularRep (x : Path) (f : Representative) : Prop where
  measurable : Measurable (Function.uncurry f)
  slice : ∀ t : ℝ≥0, ∀ᵐ z : Phase, f t z = x.val t z
  lines : AlongContinuous f

theorem RegularRep.add (hf : RegularRep x f) (hg : RegularRep y g) :
    RegularRep (x+y) (f+g) := by
  refine ⟨hf.measurable.add hg.measurable,fun t => ?_,?_⟩
  · filter_upwards [hf.slice t,hg.slice t,Lp.coeFn_add (x.val t) (y.val t)] with z h₁ h₂ he
    exact (congrArg₂ (· + ·) h₁ h₂).trans he.symm
  · filter_upwards [hf.lines,hg.lines] with z h₁ h₂
    exact h₁.add h₂

theorem RegularRep.smul (hf : RegularRep x f) (c : ℝ) :
    RegularRep (c • x) (c • f) := by
  refine ⟨measurable_const.mul hf.measurable,fun t => ?_,?_⟩
  · filter_upwards [hf.slice t,Lp.coeFn_smul c (x.val t)] with z hz he
    exact (congrArg (c * ·) hz).trans he.symm
  · filter_upwards [hf.lines] with z hz
    exact continuous_const.mul hz

def regular : Submodule ℝ Path where
  carrier := {x | ∃ f, RegularRep x f}
  zero_mem' := ⟨0,measurable_const,fun _ =>
    (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Phase))).symm,
    ae_of_all _ fun _ => continuous_const⟩
  add_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,hf.add hg⟩
  smul_mem' := by
    rintro c x ⟨f,hf⟩
    exact ⟨c • f,hf.smul c⟩

abbrev State := ↥regular

theorem RegularRep.line_dist (hf : RegularRep x f) (hg : RegularRep y g) :
    ∀ᵐ z : Phase, ∀ t : ℝ≥0, dist (trace f z t) (trace g z t) ≤ dist x y := by
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have he (n : ℕ) : ∀ᵐ z : Phase, dist (trace f z (r n)) (trace g z (r n)) ≤
      dist x y := by
    apply (flow_preserves (r n)).quasiMeasurePreserving.ae
      (p := fun z => dist (f (r n) z) (g (r n) z) ≤ dist x y)
    filter_upwards [hf.slice (r n),hg.slice (r n),Lp.coeFn_sub (x.val (r n)) (y.val (r n)),
      field_ae_le (x.val (r n) - y.val (r n))] with z hx hy hu hb
    rw [hx,hy,dist_eq_norm,dist_eq_norm]
    rw [hu] at hb
    exact hb.trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (x-y).val (r n))
  filter_upwards [hf.lines,hg.lines,ae_all_iff.mpr he] with z hx hy h
  exact fun t => hr.induction_on t (isClosed_le (hx.dist hy) continuous_const) h

/-- Uniform on each good characteristic, simultaneously in all times. -/
theorem line_limit {u : ℕ → Path} {x : Path} (hu : Tendsto u atTop (𝓝 x))
    {a : ℕ → ℝ≥0 → ℝ} (ha : ∀ n, Continuous (a n))
    (hd : ∀ n k t, dist (a n t) (a k t) ≤ dist (u n) (u k)) :
    Continuous (fun t => limsup (fun n => a n t) atTop) := by
  have hc := Metric.cauchySeq_iff.mp hu.cauchySeq
  have ht (t : ℝ≥0) : CauchySeq (fun n => a n t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun n hn k hk => (hd _ _ t).trans_lt (hN n hn k hk)⟩
  choose b hb using fun t => cauchySeq_tendsto_of_complete (ht t)
  have hm : TendstoUniformly a b atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
    intro t
    have h : dist (b t) (a n t) ≤ dist x (u n) :=
      le_of_tendsto_of_tendsto ((hb t).dist tendsto_const_nhds)
        (hu.dist tendsto_const_nhds) (Eventually.of_forall fun k => hd k n t)
    exact h.trans_lt (by rwa [dist_comm])
  have he : (fun t => limsup (fun n => a n t) atTop) = b := funext fun t => (hb t).limsup_eq
  rw [he]
  exact hm.continuous (Eventually.of_forall ha).frequently

theorem regular_closed : IsClosed (regular : Set Path) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  choose f hf using (show ∀ n : ℕ, ∃ f, RegularRep (u n) f from hu)
  refine ⟨fun r z => limsup (fun n => f n r z) atTop,
    Measurable.limsup (fun n => (hf n).measurable),fun t => ?_,?_⟩
  · have ht : Tendsto (fun n => (u n).val t) atTop (𝓝 (x.val t)) :=
      (((lp.evalCLM ℝ (fun _ : ℝ≥0 => Gas) ∞ t).comp paths.subtypeL).continuous.tendsto x).comp hx
    filter_upwards [ae_all_iff.mpr (fun n => (hf n).slice t),ae_tendsto_field ht] with z hz he
    simpa only [hz] using he.limsup_eq
  · filter_upwards [ae_all_iff.mpr (fun n => (hf n).lines),
      ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun k => (hf n).line_dist (hf k)))] with z hz hd
    exact line_limit hx (a := fun n t => trace (f n) z t) hz hd

instance complete_state : CompleteSpace State := regular_closed.isComplete.completeSpace_coe

theorem continuous_lines {d : Representative} {h : Phase → ℝ → ℝ}
    (hd : integrates d h) : AlongContinuous d := by
  filter_upwards [hd] with z hz
  apply continuous_iff_continuousAt.mpr
  intro t
  let T : ℝ≥0 := t + 1
  have hc := intervalIntegral.continuousOn_primitive_interval' (hz T).1 left_mem_uIcc
  rw [uIcc_of_le T.coe_nonneg] at hc
  have he : ContinuousOn (fun r : ℝ≥0 => trace d z r) (Iic T) := by
    have h₁ : ContinuousOn (fun r : ℝ≥0 => ∫ s in (0:ℝ)..(r:ℝ), h z s) (Iic T) :=
      hc.comp (by fun_prop) (fun r hr => ⟨r.coe_nonneg,hr⟩)
    exact (continuousOn_const (c := d 0 z) |>.add h₁).congr fun r _ => (hz r).2
  exact he.continuousAt (Iic_mem_nhds (by unfold T; exact lt_add_one _))

theorem Mild.regular {N : Orbit} (h : Mild m q N (orbit γ x)) : x ∈ regular := by
  obtain ⟨d,n,hd,_,hi⟩ := h
  let f : Representative := fun s p => Real.exp (γ*s) * (d s p * poly q p.2)
  refine ⟨f,Measurable.mul (by fun_prop)
    (hd.1.mul ((measurable_poly q).comp measurable_snd.snd)),fun t => ?_,?_⟩
  · filter_upwards [hd.2 t,Lp.coeFn_smul ((Real.exp (γ*(t:ℝ)))⁻¹) (x.val t)]
      with p hp he
    change Real.exp (γ*t) * (d t p * poly q p.2) = _
    rw [hp]
    change Real.exp (γ*t) * (eval γ t x p / poly q p.2 * poly q p.2) = _
    rw [div_mul_cancel₀ _ (poly_pos _ _).ne',eval_eq,he,Pi.smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ (Real.exp_pos _).ne']
  · filter_upwards [continuous_lines hi] with z hz
    exact (show Continuous (fun r : ℝ≥0 => Real.exp (γ*r)) by fun_prop).mul
      (hz.mul_const (poly q z.2))

theorem state_rep (x : State) (q γ : ℝ) :
    ∃ f, represents q (orbit γ x.val) f ∧ AlongContinuous f := by
  obtain ⟨d,hd⟩ := x.property
  let f : Representative := fun s p => (Real.exp (γ*s))⁻¹ * d s p / poly q p.2
  refine ⟨f,⟨Measurable.div (Measurable.mul (by fun_prop) hd.measurable)
    ((measurable_poly q).comp measurable_snd.snd),fun t => ?_⟩,?_⟩
  · filter_upwards [hd.slice t,Lp.coeFn_smul ((Real.exp (γ*(t:ℝ)))⁻¹) (x.val.val t)]
      with p hp he
    change (Real.exp (γ*t))⁻¹ * d t p / poly q p.2 = eval γ t x.val p / poly q p.2
    rw [hp,eval_eq,he,Pi.smul_apply,smul_eq_mul]
  · filter_upwards [hd.lines] with z hz
    exact ((show Continuous (fun r : ℝ≥0 => (Real.exp (γ*r))⁻¹) by simp_rw [← Real.exp_neg]; fun_prop).mul hz).div_const (poly q z.2)

theorem offset_continuous (s : ℝ≥0) (a : Box) (hf : AlongContinuous f) :
    AlongContinuous (offset s a f) := by
  filter_upwards [((flow_preserves (-(s:ℝ))).comp (origin_preserves a)).quasiMeasurePreserving.ae hf]
    with z hz
  let p := flow (-(s:ℝ)) (origin a z)
  have he (r : ℝ≥0) : trace (offset s a f) z r = trace f p (s+r) := by
    change f ((s:ℝ)+r) (origin a (flow r z)) = f (((s+r:ℝ≥0):ℝ)) (flow (s+r:ℝ≥0) p)
    unfold p
    rw [NNReal.coe_add,← flow_add,neg_add_cancel_left,origin_flow]
  simp_rw [he]
  exact hz.comp (continuous_const.add continuous_id)

section Restrict

variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {F : Orbit}
  (L : Tracking.Response m q γ i P F H Y) (U : Submodule ℝ H)
  (hS : ∀ y, L.S y ∈ U) (hT : ∀ b, L.T b ∈ U)

/-- Restrict the state space to a submodule containing the ranges of both
linear solution maps. The starred source space Y is unchanged. -/
def restrict : Tracking.Response m q γ i P F U Y where
  eval t := (L.eval t).comp U.subtypeL
  weighted x := L.weighted x.val
  S := L.S.codRestrict U hS
  T := L.T.codRestrict U hT
  init := L.init
  sourceRep := L.sourceRep
  linear := L.linear
  A := L.A.comp U.subtypeL
  B := ((L.B.comp U.subtypeL).flip.comp U.subtypeL).flip
  densityRep x := L.densityRep x.val
  remainder x := L.remainder x.val
  congr := L.congr

include hS hT in
theorem restrict_bounds {C A : ℝ} (hs : ‖L.S‖ ≤ C) (ht : ‖L.T‖ ≤ C)
    (ho : ‖L.originMap‖ ≤ C) (ha : ‖L.A‖ ≤ A) (hb : ‖L.B‖ ≤ C) :
    let R := restrict L U hS hT
    ‖R.S‖ ≤ C ∧ ‖R.T‖ ≤ C ∧ ‖R.originMap‖ ≤ C ∧ ‖R.A‖ ≤ A ∧ ‖R.B‖ ≤ C := by
  have hC := (norm_nonneg _).trans hs
  have hA := (norm_nonneg _).trans ha
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hC (fun y => L.S.le_of_opNorm_le hs y),
    ContinuousLinearMap.opNorm_le_bound _ hC (fun b => L.T.le_of_opNorm_le ht b),
    ContinuousLinearMap.opNorm_le_bound _ hC (fun x => L.originMap.le_of_opNorm_le ho x.val),
    ContinuousLinearMap.opNorm_le_bound _ hA (fun x => L.A.le_of_opNorm_le ha x.val),
    ContinuousLinearMap.opNorm_le_bound₂ _ hC (fun x y => (L.B x.val).le_of_opNorm_le
      (L.B.le_of_opNorm_le hb x.val) y.val)⟩

end Restrict

end
end ExactFluid.TrackingSpace
