-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.SliceMap
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev X := Fin 3 → AddCircle (1:ℝ)
abbrev Y := Lp ℂ 2 (volume : Measure (X × V))
abbrev H := Lp ℂ 2 (volume : Measure V)

private def sliceFactor : ℝ :=
  (volume : Measure X).real univ + 1

private lemma sliceFactor_pos : 0 < sliceFactor := by
  unfold sliceFactor
  exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one

private lemma integral_sq_bound (g : X → ℂ) (hg : Integrable g)
    (hg2 : Integrable (fun x => ‖g x‖ ^ 2)) :
    ‖∫ x, g x‖ ^ 2 ≤ sliceFactor * ∫ x, ‖g x‖ ^ 2 := by
  let a : ℝ := ∫ x, ‖g x‖
  have h :
      (∫ x : X, (2 * sliceFactor * a) * ‖g x‖) ≤
        ∫ x : X, sliceFactor ^ 2 * ‖g x‖ ^ 2 + a ^ 2 := by
    refine integral_mono (hg.norm.const_mul (2 * sliceFactor * a))
      ((hg2.const_mul (sliceFactor ^ 2)).add (integrable_const (a ^ 2))) ?_
    intro x
    change (2 * sliceFactor * a) * ‖g x‖ ≤
      sliceFactor ^ 2 * ‖g x‖ ^ 2 + a ^ 2
    nlinarith only [sq_nonneg (sliceFactor * ‖g x‖ - a)]
  rw [integral_add (hg2.const_mul (sliceFactor ^ 2)) (integrable_const (a ^ 2)),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at h
  change (2 * sliceFactor * a) * a ≤
    sliceFactor ^ 2 * (∫ x, ‖g x‖ ^ 2) +
      (volume : Measure X).real univ * a ^ 2 at h
  have he : (volume : Measure X).real univ = sliceFactor - 1 := by
    unfold sliceFactor
    ring
  rw [he] at h
  have ha : a ^ 2 ≤ sliceFactor * ∫ x, ‖g x‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ sliceFactor_pos
    nlinarith only [h, sq_nonneg a]
  exact le_trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2) ha

private lemma lp_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  calc
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫ x, inner ℝ (f x) (f x) ∂μ := by
      simp only [real_inner_self_eq_norm_sq]
    _ = inner ℝ f f := by rw [L2.inner_def]
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

private lemma ae_slices {p : X × V → Prop} (hp : ∀ᵐ z, p z) :
    ∀ᵐ v : V, ∀ᵐ x : X, p (x, v) := by
  have hs : MeasurePreserving (Prod.swap : V × X → X × V)
      ((volume : Measure V).prod (volume : Measure X))
      ((volume : Measure X).prod (volume : Measure V)) := by
    exact ⟨measurable_swap, by rw [Measure.prod_swap]⟩
  have ht : ∀ᵐ z ∂(volume : Measure V).prod (volume : Measure X),
      p z.swap :=
    hs.quasiMeasurePreserving.ae hp
  have h := Measure.ae_ae_of_ae_prod ht
  exact h

private def sliceIntegral (χ : X → ℂ) (f : Y) (v : V) : ℂ :=
  ∫ x, χ x * f (x, v)

private lemma slice_data (χ : X → ℂ) (hc : Continuous χ)
    (hu : ∀ x, ‖χ x‖ = 1) (f : Y) :
    (∀ᵐ v : V, Integrable (fun x : X => χ x * f (x, v))) ∧
    MemLp (sliceIntegral χ f) 2 (volume : Measure V) ∧
    (∫ v : V, ‖sliceIntegral χ f v‖ ^ 2) ≤ sliceFactor * ‖f‖ ^ 2 := by
  have hfm : AEStronglyMeasurable (fun z : X × V => f z)
      ((volume : Measure X).prod (volume : Measure V)) :=
    (Lp.stronglyMeasurable f).aestronglyMeasurable
  have h2 : Integrable (fun z : X × V => ‖f z‖ ^ 2)
      ((volume : Measure X).prod (volume : Measure V)) :=
    (memLp_two_iff_integrable_sq_norm hfm).mp (Lp.memLp f)
  obtain ⟨hsec, hint⟩ :=
    (integrable_prod_iff' h2.aestronglyMeasurable).mp h2
  have hnorm (t : ℝ) : ‖t ^ 2‖ = t ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  have hi : Integrable (fun v : V => ∫ x : X, ‖f (x, v)‖ ^ 2) := by
    simpa only [hnorm] using hint
  have hF : StronglyMeasurable (fun z : X × V => χ z.1 * f z) := by
    have hχ : StronglyMeasurable (fun z : X × V => χ z.1) :=
      (hc.measurable.comp measurable_fst).stronglyMeasurable
    exact hχ.mul (Lp.stronglyMeasurable f)
  have hsm : StronglyMeasurable (sliceIntegral χ f) := by
    exact hF.integral_prod_left'
  have hboth : ∀ᵐ v : V,
      Integrable (fun x : X => χ x * f (x, v)) ∧
      ‖sliceIntegral χ f v‖ ^ 2 ≤
        sliceFactor * ∫ x : X, ‖f (x, v)‖ ^ 2 := by
    filter_upwards [hsec] with v hv
    have hp : Measurable (fun x : X => (x, v)) :=
      measurable_id.prodMk measurable_const
    have hm : StronglyMeasurable (fun x : X => χ x * f (x, v)) :=
      hF.comp_measurable hp
    have hs : Integrable (fun x : X => ‖χ x * f (x, v)‖ ^ 2) := by
      simp only [norm_mul, hu, one_mul]
      exact hv
    have hg : Integrable (fun x : X => χ x * f (x, v)) :=
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hs).integrable
        (by norm_num)
    refine ⟨hg, ?_⟩
    simpa only [sliceIntegral, norm_mul, hu, one_mul] using
      integral_sq_bound (fun x : X => χ x * f (x, v)) hg hs
  have hle : (fun v : V => ‖sliceIntegral χ f v‖ ^ 2) ≤ᵐ[volume]
      (fun v => sliceFactor * ∫ x : X, ‖f (x, v)‖ ^ 2) :=
    hboth.mono fun _ hv => hv.2
  have hmeas : AEStronglyMeasurable
      (fun v : V => ‖sliceIntegral χ f v‖ ^ 2) volume := by
    simp only [pow_two]
    exact (hsm.norm.mul hsm.norm).aestronglyMeasurable
  have hj : Integrable (fun v : V => ‖sliceIntegral χ f v‖ ^ 2) := by
    refine (hi.const_mul sliceFactor).mono' hmeas ?_
    filter_upwards [hle] with v hv
    change ‖‖sliceIntegral χ f v‖ ^ 2‖ ≤
      sliceFactor * ∫ x : X, ‖f (x, v)‖ ^ 2
    rw [hnorm]
    exact hv
  refine ⟨hboth.mono (fun _ hv => hv.1),
    (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr hj, ?_⟩
  calc
    (∫ v : V, ‖sliceIntegral χ f v‖ ^ 2) ≤
        ∫ v : V, sliceFactor * ∫ x : X, ‖f (x, v)‖ ^ 2 :=
      integral_mono_ae hj (hi.const_mul sliceFactor) hle
    _ = sliceFactor * (∫ z : X × V, ‖f z‖ ^ 2) := by
      rw [integral_const_mul]
      exact congrArg (fun t : ℝ => sliceFactor * t) (integral_prod_symm _ h2).symm
    _ = sliceFactor * ‖f‖ ^ 2 := by rw [lp_integral_sq]

theorem exists_map (χ : X → ℂ) (hc : Continuous χ) (hu : ∀ x, ‖χ x‖ = 1) :
    ∃ J : Y →L[ℂ] H, ∀ f : Y, ∀ᵐ v : V, J f v = ∫ x, χ x * f (x,v) := by
  have hd := slice_data χ hc hu
  let j : Y → H := fun f => (hd f).2.1.toLp (sliceIntegral χ f)
  have hj (f : Y) : ∀ᵐ v : V, j f v = sliceIntegral χ f v :=
    (hd f).2.1.coeFn_toLp
  have hadd : ∀ f g : Y, j (f + g) = j f + j g := by
    intro f g
    apply Lp.ext
    have ha : ∀ᵐ z : X × V, (f + g) z = f z + g z :=
      Lp.coeFn_add f g
    filter_upwards [hj (f + g), hj f, hj g, Lp.coeFn_add (j f) (j g),
      ae_slices ha, (hd f).1, (hd g).1] with v hv hf hg hsum hfg hfi hgi
    change (j f + j g) v = j f v + j g v at hsum
    rw [hv, hsum, hf, hg]
    unfold sliceIntegral
    rw [← integral_add hfi hgi]
    apply integral_congr_ae
    filter_upwards [hfg] with x hx
    simp only [hx, mul_add]
  have hsmul : ∀ (c : ℂ) (f : Y), j (c • f) = c • j f := by
    intro c f
    apply Lp.ext
    have ha : ∀ᵐ z : X × V, (c • f) z = c * f z :=
      Lp.coeFn_smul c f
    filter_upwards [hj (c • f), hj f, Lp.coeFn_smul c (j f),
      ae_slices ha] with v hv hf hsm hcf
    change (c • j f) v = c * j f v at hsm
    rw [hv, hsm, hf]
    unfold sliceIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hcf] with x hx
    change χ x * (c • f) (x, v) = c * (χ x * f (x, v))
    rw [hx, mul_left_comm]
  let L : Y →ₗ[ℂ] H :=
    { toFun := j
      map_add' := hadd
      map_smul' := hsmul }
  have hbound (f : Y) : ‖j f‖ ≤ Real.sqrt sliceFactor * ‖f‖ := by
    have hsq : ‖j f‖ ^ 2 ≤ sliceFactor * ‖f‖ ^ 2 := by
      calc
        ‖j f‖ ^ 2 = ∫ v : V, ‖j f v‖ ^ 2 :=
          (lp_integral_sq (j f)).symm
        _ = ∫ v : V, ‖sliceIntegral χ f v‖ ^ 2 := by
          apply integral_congr_ae
          filter_upwards [hj f] with v hv
          simp only [hv]
        _ ≤ sliceFactor * ‖f‖ ^ 2 := (hd f).2.2
    calc
      ‖j f‖ = Real.sqrt (‖j f‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (sliceFactor * ‖f‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt sliceFactor * ‖f‖ := by
        rw [Real.sqrt_mul sliceFactor_pos.le, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨L.mkContinuous (Real.sqrt sliceFactor) hbound, fun f => hj f⟩

end ExactFluid.SliceMap
end
