-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.SliceKernel
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev X := Fin 3 → AddCircle (1:ℝ)
abbrev Y := Lp ℂ 2 (volume : Measure (X × V))
abbrev H := Lp ℂ 2 (volume : Measure V)

open MeasureTheory.Measure in
private lemma memLp_two_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SigmaFinite ν]
    {a : β → ℂ} (ha : MemLp a 2 ν) :
    MemLp (fun z : α × β => a z.2) 2 (μ.prod ν) := by
  have hπ : QuasiMeasurePreserving (Prod.snd : α × β → β) (μ.prod ν) ν := by
    apply quasiMeasurePreserving_snd
  have hm : AEStronglyMeasurable (fun z : α × β => a z.2) (μ.prod ν) :=
    ha.aestronglyMeasurable.comp_quasiMeasurePreserving hπ
  have hi : Integrable (fun b => ‖a b‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hm' : AEStronglyMeasurable (fun z : α × β => ‖a z.2‖ ^ 2) (μ.prod ν) :=
    hi.aestronglyMeasurable.comp_quasiMeasurePreserving hπ
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine (integrable_prod_iff hm').mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun _ => hi
  · exact integrable_const (∫ b, ‖‖a b‖ ^ 2‖ ∂ν)

open MeasureTheory.Measure in
private lemma ae_swap_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, p (a, b) := by
  have hs : MeasurePreserving (Prod.swap : β × α → α × β)
      (ν.prod μ) (μ.prod ν) := by
    apply measurePreserving_swap
  have hr : ∀ᵐ z ∂ν.prod μ, p z.swap :=
    hs.quasiMeasurePreserving.ae h
  exact ae_ae_of_ae_prod hr

theorem commute (χ : X → ℂ) (hc : Continuous χ) (hu : ∀ x, ‖χ x‖ = 1)
    (J : Y →L[ℂ] H) (hJ : ∀ f : Y, ∀ᵐ v : V, J f v = ∫ x, χ x * f (x,v))
    (k : V → V → ℂ) (hk : ∀ v, MemLp (k v) 2 volume) (f g : Y)
    (hg : ∀ᵐ z : X × V, g z = ∫ w, k z.2 w * f (z.1,w)) :
    ∀ᵐ v : V, J g v = ∫ w, k v w * J f w := by
  have hg' : ∀ᵐ v : V, ∀ᵐ x : X, g (x, v) = ∫ w, k v w * f (x, w) := by
    exact ae_swap_sections (volume : Measure X) (volume : Measure V)
      (p := fun z => g z = ∫ w, k z.2 w * f (z.1, w)) hg
  have hf : MemLp (fun z : X × V => f z) 2
      ((volume : Measure X).prod (volume : Measure V)) :=
    Lp.memLp f
  have hχ : Continuous (fun z : X × V => χ z.1) :=
    hc.comp continuous_fst
  have hfχ : MemLp (fun z : X × V => χ z.1 * f z) 2
      ((volume : Measure X).prod (volume : Measure V)) := by
    refine hf.mono (hχ.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by simp [hu]
  filter_upwards [hJ g, hg'] with v hjv hgv
  have hkv := memLp_two_snd (volume : Measure X) (volume : Measure V) (hk v)
  have hi : Integrable
      (Function.uncurry (fun (x : X) (w : V) => k v w * (χ x * f (x, w))))
      ((volume : Measure X).prod (volume : Measure V)) := by
    exact hkv.integrable_mul hfχ
  calc
    J g v = ∫ x, χ x * g (x, v) := hjv
    _ = ∫ x, ∫ w, k v w * (χ x * f (x, w)) := by
      apply integral_congr_ae
      filter_upwards [hgv] with x hx
      rw [hx, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => mul_left_comm _ _ _
    _ = ∫ w, ∫ x, k v w * (χ x * f (x, w)) :=
      integral_integral_swap hi
    _ = ∫ w, k v w * J f w := by
      apply integral_congr_ae
      filter_upwards [hJ f] with w hw
      rw [hw, integral_const_mul]

end ExactFluid.SliceKernel
end
