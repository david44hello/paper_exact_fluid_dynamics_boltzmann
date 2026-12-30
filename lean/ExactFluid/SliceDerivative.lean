-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.SliceDerivative
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev X := Fin 3 → AddCircle (1:ℝ)
abbrev Y := Lp ℂ 2 (volume : Measure (X × V))
abbrev H := Lp ℂ 2 (volume : Measure V)

private lemma exp_difference_quotient (a b : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • (Complex.exp ((t : ℂ) * a) * b - b))
      (𝓝[≠] 0) (𝓝 (a * b)) := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [zero_add, Complex.ofReal_zero, sub_zero,
      Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht0,
      Complex.ofReal_one]
  have he : HasDerivAt
      (fun t : ℝ => Complex.exp ((t : ℂ) * a) * b) (a * b) 0 := by
    simpa using ((hc.mul_const a).cexp.mul_const b)
  simpa only [zero_add, add_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp he)

private lemma lp_subsequence (f : ℕ → H) (g : H)
    (hf : Tendsto f atTop (𝓝 g)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ v : V, Tendsto (fun n => f (φ n) v) atTop (𝓝 (g v)) := by
  have hm : TendstoInMeasure (volume : Measure V)
      (fun n => ⇑(f n)) atTop (⇑g) :=
    tendstoInMeasure_of_tendsto_Lp hf
  obtain ⟨φ, hφ, hlim⟩ := hm.exists_seq_tendsto_ae
  refine ⟨φ, ?_, hlim⟩
  exact hφ.tendsto_atTop

theorem multiplier (r : V → ℂ) (x y : H) (u : ℝ → H)
    (h : ∀ t > (0:ℝ), ∀ᵐ v : V, u t v = Complex.exp ((t:ℂ) * r v) * x v)
    (hd : Tendsto (fun t : ℝ => t⁻¹ • (u t - x)) (𝓝[>] 0) (𝓝 y)) :
    ∀ᵐ v : V, y v = r v * x v := by
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hspos (n : ℕ) : 0 < s n := by
    unfold s
    positivity
  have hs : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n => hspos n
  let q : ℕ → H := fun n => (s n)⁻¹ • (u (s n) - x)
  have hq : Tendsto q atTop (𝓝 y) := hd.comp hs
  obtain ⟨φ, hφ, hlim⟩ := lp_subsequence q y hq
  have hs' : Tendsto (fun n => s (φ n)) atTop (𝓝[≠] (0 : ℝ)) := by
    exact (hs.comp hφ).mono_right
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
        fun _ hz => ne_of_gt hz))
  have hgood : ∀ᵐ v : V, ∀ n : ℕ,
      q n v = (s n)⁻¹ •
        (Complex.exp ((s n : ℂ) * r v) * x v - x v) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [Lp.coeFn_smul (s n)⁻¹ (u (s n) - x),
      Lp.coeFn_sub (u (s n)) x, h (s n) (hspos n)] with v hsm hsub hu
    change ((s n)⁻¹ • (u (s n) - x) : H) v = _
    rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hu]
  filter_upwards [hlim, hgood] with v hv hveq
  refine tendsto_nhds_unique hv ?_
  refine ((exp_difference_quotient (r v) (x v)).comp hs').congr' ?_
  exact Eventually.of_forall fun n => (hveq (φ n)).symm

end ExactFluid.SliceDerivative
end
