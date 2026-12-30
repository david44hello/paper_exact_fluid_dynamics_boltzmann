-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.SplitProjection
public import ExactFluid.LinearSource
public import ExactFluid.SpectralSplit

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

def down : Space →L[ℝ] Y := Complex.reCLM.compLpL 2 volume

theorem up_ae (x : Y) : ∀ᵐ z, up x z = (x z : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL x

theorem down_ae (x : Space) : ∀ᵐ z, down x z = (x z).re :=
  Complex.reCLM.coeFn_compLpL x

@[simp] theorem down_up (x : Y) : down (up x) = x := by
  apply Lp.ext
  filter_upwards [down_ae (up x),up_ae x] with z h h'
  rw [h,h',Complex.ofReal_re]

@[simp] theorem up_down (x : Space) : up (down x) = realPart x := by
  apply Lp.ext
  filter_upwards [up_ae (down x),down_ae x,realPart_ae x] with z h h' h''
  rw [h,h',h'']

theorem up_real (x : Y) : IsReal (up x) := by
  unfold IsReal
  rw [← up_down,down_up]

@[simp] theorem up_norm (x : Y) : ‖up x‖ = ‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [up_ae x] with z hz
  rw [hz,Complex.norm_real]

theorem up_X (x : Y) (a : ℝ) : up x ∈ Xball a ↔ XBound x a := by
  unfold Xball XBound
  simp only [mem_ofPred_eq]
  apply eventually_congr
  filter_upwards [up_ae x] with z hz
  rw [hz,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem actual_down (m : Maxwell) (x : Space) :
    ∀ᵐ z, rootM m z * down x z = (Spectrum.actual m x z).re := by
  filter_upwards [down_ae x] with z hz
  simp [Spectrum.actual,rootM,hz]

theorem x_iff (m : Maxwell) (x : Space) (r : ℝ) :
    LinearSource.XBound m x r ↔ x ∈ Xball r := by
  unfold LinearSource.XBound Xball
  simp only [mem_ofPred_eq]
  apply eventually_congr
  filter_upwards with z
  have hm := Real.sqrt_pos.mpr (m.value_pos z.2)
  have hv : 0 < 1 + ‖z.2‖^2 := by positivity
  rw [Spectrum.actual,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,
    Xweight,weight,← mul_div_assoc r, mul_one,le_div_iff₀ hv]
  field_simp

theorem localX (P : Evolution Space) (hx : P.X = kineticX) (m : Maxwell) (hT : 0 ≤ T) :
    ∃ C, LinearSource.LocalX m (flow P.S) T C := by
  obtain ⟨C,hC,h⟩ := P.bounded T hT
  refine ⟨C,hC,fun x r hr hxr t ht => (x_iff _ _ _).mpr ?_⟩
  exact h kineticX (Or.inl hx.symm) t ht r hr x ((x_iff _ _ _).mp hxr)

/-- The real restriction of the full semigroup. -/
def Restriction (L : Flow E) (P : Evolution Space) : Prop :=
  ∀ t ≥ 0, ∀ x, up (L.S t x) = P.S t (up x)

theorem Restriction.apply (h : Restriction L P) (ht : 0 ≤ t) (x : Y) :
    L.S t x = down (P.S t (up x)) := by rw [← h t ht,down_up]

/-- The spectral coordinates are exactly the range of the real projection. -/
structure Matches (Q : Splitting P.S γ) (L : Flow (realSlow P.S γ)) : Prop where
  restrict : Restriction L P
  proj : ∀ x, (L.P x : Space) = Q.proj (up x)

namespace Matches
variable {F : Flow (realSlow P.S γ)} (h : Matches Q F)
include h

theorem intertwine (ht : 0 ≤ t) (e : realSlow P.S γ) :
    (F.R t e : Space) = P.S t e := by
  have he : up (down e) = e := (up_down _).trans (mem_realSlow.mp e.property).2
  have hf : F.P (down e) = e :=
    Subtype.ext ((h.proj _).trans (by rw [he,Q.fix _ (mem_realSlow.mp e.property).1]))
  have hs := h.proj (F.S t (down e))
  rw [F.intertwine t ht,hf,h.restrict _ ht,he,Q.comm _ ht,
    Q.fix _ (mem_realSlow.mp e.property).1] at hs
  exact hs

theorem backward (ht : 0 ≤ t) (e : realSlow P.S γ) :
    (F.R (-t) e : Space) = Q.backward t e := by
  have he := (Q.backward_spec P.law ht
    (mem_realSlow.mp (F.R (-t) e).property).1).2.2
  rw [← h.intertwine ht, show F.R t (F.R (-t) e) = e by simpa using F.inv (-t) e] at he
  exact he.symm

theorem slow (hr : RealEstimates P Q m q a b) :
    ∃ D > (0 : ℝ), ∀ t ≥ 0, ∀ e, ‖F.R (-t) e‖ ≤ D * exp (a*t) * ‖e‖ := by
  obtain ⟨D,hD,hd⟩ := hr.backward
  refine ⟨D,hD,fun t ht e => ?_⟩
  change ‖(F.R (-t) e : Space)‖ ≤ _
  rw [h.backward ht e]
  exact hd t ht e

theorem lift_strong (hr : RealEstimates P Q m q a b) (hx : P.X = kineticX) :
    ∃ I : Lift q m F, (∀ e, density q (I.i e) =ᵐ[volume] SpectralSplit.physical m e) ∧
      (∀ e, up (I.j e) = e) ∧ Spectrum.representsSpace m (flow P.S) q γ I.i ∧
      ∃ K ≥ (0 : ℝ), I.Decay b K := by
  obtain ⟨i,_,hi,hrep⟩ := hr.identification
  let j : realSlow P.S γ →L[ℝ] Y := down.comp (realSlow P.S γ).subtypeL
  have hj (e : realSlow P.S γ) : up (j e) = e :=
    (up_down _).trans (mem_realSlow.mp e.property).2
  have hs (e : realSlow P.S γ) : stateInY q m (i e) (j e) := by
    filter_upwards [hi e,actual_down m e] with z hz hw
    change i e z / poly q z.2 = (Spectrum.actual m e z).re at hz
    rw [← hw, mul_comm] at hz
    exact (div_eq_iff (poly_pos _ _).ne').mp hz
  have hp (e : realSlow P.S γ) : F.P (j e) = e :=
    Subtype.ext ((h.proj _).trans (by rw [hj,Q.fix _ (mem_realSlow.mp e.property).1]))
  have hg (s : ℝ) (hs : 0 ≤ s) (e : realSlow P.S γ) : F.S s (j e) = j (F.R s e) := by
    rw [h.restrict.apply hs,hj,← h.intertwine hs]; rfl
  obtain ⟨K,hK,hk⟩ := hr.decay
  rw [hx] at hk
  refine ⟨⟨i,j,hs,hp,hg⟩,hi,hj,hrep,K,hK,?_⟩
  intro s ht x B hb hu
  apply (up_X _ _).mp
  change up (F.S s (x - j (F.P x))) ∈ Xball _
  rw [h.restrict s ht,map_sub,hj,h.proj]
  exact hk s ht B hb _ ((up_X x B).mpr hu)

theorem lift (hr : RealEstimates P Q m q a b) (hx : P.X = kineticX) :
    ∃ I : Lift q m F, Spectrum.representsSpace m (flow P.S) q γ I.i ∧
      ∃ K ≥ (0 : ℝ), I.Decay b K := by
  obtain ⟨I,_,_,hi,hdec⟩ := h.lift_strong hr hx
  exact ⟨I,hi,hdec⟩
end Matches

/-- The phase space is standard Borel, hence its real L² is separable. -/
theorem countableY : SecondCountableTopology Y := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (volume : Measure Phase) :=
    isSeparable_of_sigmaFinite (volume : Measure Phase)
  exact MeasureTheory.Lp.SecondCountableTopology (X := Phase) (E := ℝ)
    (p := 2) (μ := volume)

theorem measurable_Y {f : ℝ → Y} {p : ℝ × Phase → ℝ} (hm : Measurable p)
    (hp : ∀ s, ∀ᵐ z, f s z = p (s,z)) : StronglyMeasurable f := by
  let : SecondCountableTopology Y := countableY
  borelize ↥Y
  suffices Measurable f from this.stronglyMeasurable
  have hd (x : Y) : Measurable (fun s => dist (f s) x) := by
    have h : Measurable (fun s => Real.sqrt (∫ z, (p (s,z) - x z)^2)) :=
      (integral_meas (f := fun s z => (p (s,z) - x z)^2)
        ((hm.sub ((Lp.stronglyMeasurable x).measurable.comp measurable_snd)).pow_const 2)).sqrt
    convert h using 1
    funext s
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (f s - x)),← real_inner_self_eq_norm_sq,
      L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hp s,Lp.coeFn_sub (f s) x] with z hz he
    simp only [he,Pi.sub_apply,hz,Real.inner_apply,sq]
  apply measurable_of_isOpen
  intro U hU
  choose r hr hs using fun x : U => Metric.isOpen_iff.mp hU x.val x.property
  obtain ⟨A,hA,he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Metric.ball x.val (r x)) (fun _ => Metric.isOpen_ball)
  have hu : (⋃ x : U, Metric.ball x.val (r x)) = U := by
    refine subset_antisymm (iUnion_subset hs) (fun y hy => ?_)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_ball_self (hr _)⟩
  rw [← he.trans hu,preimage_iUnion₂]
  exact MeasurableSet.biUnion hA fun x _ => measurableSet_lt (hd x.val) measurable_const

theorem ae_measurable_Y {f : ℝ → Y} {p : ℝ × Phase → ℝ} (hm : Measurable p)
    (hp : ∀ s ∈ Ioo 0 t, ∀ᵐ z, f s z = p (s,z)) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 t)) := by
  have he := measurable_Y (f := (Ioo 0 t).indicator f)
    (p := (Prod.fst ⁻¹' Ioo 0 t).indicator p)
    (hm.indicator (measurableSet_Ioo.preimage measurable_fst)) (by
      intro s
      by_cases hs : s ∈ Ioo 0 t
      · simpa [hs] using hp s hs
      · simp [hs])
  exact he.aestronglyMeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => indicator_of_mem hs _)

theorem test_majorant (x : Y) (a : ℝ) (ha : 0 ≤ a) :
    Integrable (fun z : Phase => |x z| * (a * weight z)) := by
  let w := fun z : Phase => a * weight z
  have hm : Measurable w := by unfold w weight; fun_prop
  have hw : MemLp w 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
    simpa only [w,Real.norm_eq_abs,sq_abs,mul_pow] using weight_sq.const_mul (a^2)
  have hi := (L2.integrable_inner (𝕜 := ℝ) x (hw.toLp _)).norm
  · apply hi.congr
    filter_upwards [hw.coeFn_toLp] with z hz
    simp only [Real.inner_apply,hz,w,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (mul_nonneg ha (weight_pos z).le)]
/-- Identify the Y integral from its jointly measurable pointwise kernel.
Fubini is used only after pairing with an arbitrary L² test function. -/
theorem kernel_integral {f : ℝ → Y} {p : ℝ × Phase → ℝ} {y : Y}
    (ht : 0 ≤ t) (hm : Measurable p)
    (hp : ∀ s ∈ Ioo 0 t, ∀ᵐ z, f s z = p (s,z))
    (ha : 0 ≤ a) (hx : ∀ s ∈ Ioo 0 t, XBound (f s) a)
    (hy : ∀ᵐ z, y z = ∫ s in (0 : ℝ)..t, p (s,z)) :
    IntervalIntegrable f volume 0 t ∧ y = ∫ s in (0 : ℝ)..t, f s := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 t)
  obtain ⟨J,hJ,h⟩ := SpectralSplit.embedding
  have hi : Integrable f μ := by
    refine (integrableOn_const (C := J*a) (s := Ioo 0 t)
      (μ := volume) (by finiteness)).mono' (ae_measurable_Y hm hp) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa using h _ ha _ ((up_X _ _).mpr (hx s hs))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht,intervalIntegral.integral_of_le ht]
  unfold IntegrableOn
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine ⟨hi,ext_inner_left ℝ fun x => ?_⟩
  have hbound : ∀ᵐ u : ℝ × Phase ∂μ.prod volume, |p u| ≤ a * weight u.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.abs
      (show Measurable (fun u : ℝ × Phase => a * weight u.2) by unfold weight; fun_prop))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    filter_upwards [hp s hs,hx s hs] with z hz hb
    rw [← hz]
    exact hb
  have hf : Integrable (Function.uncurry (fun s z => x z * p (s,z))) (μ.prod volume) := by
    refine ((integrableOn_const (C := (1:ℝ)) (s := Ioo 0 t) (μ := volume)
      (by finiteness)).mul_prod (test_majorant x a ha)).mono'
        (((Lp.stronglyMeasurable x).measurable.comp measurable_snd).mul hm).aestronglyMeasurable ?_
    filter_upwards [hbound] with u hu
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,one_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [← integral_inner hi,L2.inner_def]
  calc
    _ = ∫ z, ∫ s, x z * p (s,z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hy] with z hz
      rw [Real.inner_apply,hz,intervalIntegral.integral_of_le ht,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,integral_const_mul]
    _ = ∫ s, ∫ z, x z * p (s,z) ∂volume ∂μ := (integral_integral_swap hf).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hp s hs] with z hz
      rw [Real.inner_apply,hz]

end ExactFluid.SplitBridge
end
