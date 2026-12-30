-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PerturbDense
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure V)

private lemma real_mul_inner (r : V → ℝ) (x z a b : H)
    (hx : ∀ᵐ v : V, z v = (r v : ℂ) * x v)
    (ha : ∀ᵐ v : V, b v = (r v : ℂ) * a v) :
    inner ℂ z a = inner ℂ x b := by
  change (∫ v : V, inner ℂ (z v) (a v)) =
    ∫ v : V, inner ℂ (x v) (b v)
  apply integral_congr_ae
  filter_upwards [hx, ha] with v hv hw
  rw [hv, hw]
  change inner ℂ ((r v : ℂ) • x v) (a v) =
    inner ℂ (x v) ((r v : ℂ) • a v)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private lemma exists_div_one_add (ν : V → ℝ) (hν : Measurable ν)
    (hpos : ∀ v, 0 < ν v) (z : H) :
    ∃ x : H, ∀ᵐ v : V, z v = ((1 + ν v : ℝ) : ℂ) * x v := by
  let r : V → ℝ := fun v => 1 + ν v
  have hr : Measurable r := measurable_const.add hν
  have hr1 : ∀ v, 1 ≤ r v :=
    fun v => le_add_of_nonneg_right (hpos v).le
  have hrpos : ∀ v, 0 < r v :=
    fun v => lt_of_lt_of_le zero_lt_one (hr1 v)
  let f : V → ℂ := fun v => z v / (r v : ℂ)
  have hz : MemLp (fun v : V => z v) 2 (volume : Measure V) :=
    Lp.memLp z
  have hd : Measurable (fun v : V => (r v : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hr
  have hm : AEStronglyMeasurable f (volume : Measure V) := by
    exact (hz.aestronglyMeasurable.aemeasurable.div
      hd.aemeasurable).aestronglyMeasurable
  have hb : ∀ᵐ v : V, ‖f v‖ ≤ ‖z v‖ := by
    filter_upwards with v
    change ‖z v / (r v : ℂ)‖ ≤ ‖z v‖
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos v)]
    apply (div_le_iff₀ (hrpos v)).mpr
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hr1 v) (norm_nonneg (z v))
  have hf : MemLp f 2 (volume : Measure V) := by
    exact hz.mono hm hb
  refine ⟨hf.toLp f, ?_⟩
  filter_upwards [hf.coeFn_toLp] with v hv
  change z v = (r v : ℂ) * (hf.toLp f) v
  rw [hv]
  change z v = (r v : ℂ) * (z v / (r v : ℂ))
  have hne : (r v : ℂ) ≠ 0 := by
    exact_mod_cast (hrpos v).ne'
  rw [mul_comm, div_mul_cancel₀ _ hne]

theorem selfadjoint (ν : V → ℝ) (hν : Measurable ν) (hpos : ∀ v, 0 < ν v)
    (K : H →L[ℂ] H) (hK : ∀ f g : H, inner ℂ (K f) g = inner ℂ f (K g))
    (u w : H) :
    (∀ x y : H, (∀ᵐ v : V, y v = K x v - (ν v : ℂ) * x v) →
      inner ℂ y u = inner ℂ x w) ↔
    (∀ᵐ v : V, w v = K u v - (ν v : ℂ) * u v) := by
  constructor
  · intro h
    have hmain : ∀ x z : H,
        (∀ᵐ v : V, z v = ((1 + ν v : ℝ) : ℂ) * x v) →
        inner ℂ z u = inner ℂ x (u + K u - w) := by
      intro x z hz
      have ht := h x (x + K x - z) (by
        filter_upwards [Lp.coeFn_sub (x + K x) z, Lp.coeFn_add x (K x), hz]
          with v hsub hadd hv
        change (x + K x - z) v = (x + K x) v - z v at hsub
        change (x + K x) v = x v + K x v at hadd
        rw [hsub, hadd, hv, Complex.ofReal_add, Complex.ofReal_one]
        ring)
      rw [inner_sub_left, inner_add_left, hK] at ht
      rw [inner_sub_right, inner_add_right, ← ht, sub_sub_cancel]
    obtain ⟨a, ha⟩ := exists_div_one_add ν hν hpos (u + K u - w)
    have hsep : ∀ z : H, inner ℂ z u = inner ℂ z a := by
      intro z
      obtain ⟨x, hx⟩ := exists_div_one_add ν hν hpos z
      rw [hmain x z hx]
      exact (real_mul_inner (fun v => 1 + ν v) x z a (u + K u - w) hx ha).symm
    have hzero : inner ℂ (u - a) (u - a) = 0 := by
      rw [inner_sub_right, hsep (u - a), sub_self]
    rw [inner_self_eq_zero, sub_eq_zero] at hzero
    subst a
    filter_upwards [ha, Lp.coeFn_sub (u + K u) w, Lp.coeFn_add u (K u)]
      with v hv hsub hadd
    change (u + K u - w) v = (u + K u) v - w v at hsub
    change (u + K u) v = u v + K u v at hadd
    rw [hsub, hadd, Complex.ofReal_add, Complex.ofReal_one] at hv
    linear_combination -hv
  · intro hw x y hy
    have hrel : inner ℂ (K x - y) u = inner ℂ x (K u - w) := by
      apply real_mul_inner ν x (K x - y) u (K u - w)
      · filter_upwards [Lp.coeFn_sub (K x) y, hy] with v hsub hv
        change (K x - y) v = K x v - y v at hsub
        rw [hsub, hv, sub_sub_cancel]
      · filter_upwards [Lp.coeFn_sub (K u) w, hw] with v hsub hv
        change (K u - w) v = K u v - w v at hsub
        rw [hsub, hv, sub_sub_cancel]
    rw [inner_sub_left, inner_sub_right, hK] at hrel
    linear_combination -hrel

end ExactFluid.PerturbDense
end
