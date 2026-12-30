-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.MacroRank
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev H := Lp ℂ 2 (volume : Measure V)

def test (v : V) : Fin 5 → ℝ := ![1, v 0, v 1, v 2, ‖v‖^2]

private lemma zero_ae : ∀ᵐ v : V, (0 : H) v = 0 := by
  exact Lp.coeFn_zero ℂ 2 (volume : Measure V)

private lemma sum_ae (s : V → ℝ) (f : Fin 5 → H)
    (hf : ∀ j, ∀ᵐ v : V, f j v = (↑(s v * test v j) : ℂ))
    (c : Fin 5 → ℂ) (t : Finset (Fin 5)) :
    ∀ᵐ v : V, (∑ j ∈ t, c j • f j) v =
      (s v : ℂ) * ∑ j ∈ t, c j * (test v j : ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero]
    exact zero_ae
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • f i) (∑ j ∈ t, c j • f j),
      Lp.coeFn_smul (c i) (f i), hf i, ih] with v hadd hsmul hfi ht
    change (c i • f i + ∑ j ∈ t, c j • f j) v =
      (c i • f i) v + (∑ j ∈ t, c j • f j) v at hadd
    change (c i • f i) v = c i * f i v at hsmul
    rw [hadd, hsmul, hfi, ht, Complex.ofReal_mul]
    ring

private def poly (c : Fin 5 → ℂ) (v : V) : ℂ :=
  c 0 + (c 1 * (v 0 : ℂ) + (c 2 * (v 1 : ℂ) +
    (c 3 * (v 2 : ℂ) + c 4 * (↑(‖v‖ ^ 2) : ℂ))))

private lemma sum_test (c : Fin 5 → ℂ) (v : V) :
    (∑ j, c j * (test v j : ℂ)) = poly c v := by
  have hnil (g : Fin 0 → ℂ) : (∑ i, g i) = 0 := by simp
  simp only [Fin.sum_univ_succ, hnil, add_zero]
  change c 0 * ((1 : ℝ) : ℂ) + (c 1 * (v 0 : ℂ) +
    (c 2 * (v 1 : ℂ) + (c 3 * (v 2 : ℂ) +
      c 4 * (↑(‖v‖ ^ 2) : ℂ)))) = poly c v
  simp only [poly, Complex.ofReal_one, mul_one]

private lemma continuous_poly (c : Fin 5 → ℂ) : Continuous (poly c) := by
  have hcoord (i : Fin 3) : Continuous (fun v : V => v i) :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous
  unfold poly
  fun_prop

private lemma poly_zero (c : Fin 5 → ℂ)
    (hae : ∀ᵐ v : V, poly c v = 0) :
    ∀ v : V, poly c v = 0 := by
  have hclosed : IsClosed {v : V | poly c v = 0} :=
    isClosed_eq (continuous_poly c) continuous_const
  intro v
  by_contra hv
  exact (hclosed.isOpen_compl.measure_pos volume ⟨v, hv⟩).ne' (ae_iff.mp hae)

private lemma coeff_zero (c : Fin 5 → ℂ) (h : ∀ v : V, poly c v = 0) :
    ∀ i, c i = 0 := by
  have h0 : c 0 = 0 := by
    simpa [poly] using h 0
  have h4 : c 4 = 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hn : (↑(‖v‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    have hp := h v
    have hm := h (-v)
    have hneg (i : Fin 3) : (-v) i = -(v i) := rfl
    simp only [poly, h0, hneg, norm_neg, Complex.ofReal_neg] at hp hm
    have hsum : (2 : ℂ) * (c 4 * (↑(‖v‖ ^ 2) : ℂ)) = 0 := by
      linear_combination hp + hm
    have hmul : c 4 * (↑(‖v‖ ^ 2) : ℂ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (by norm_num)
    exact (mul_eq_zero.mp hmul).resolve_right hn
  have hlin (x y z : ℝ) :
      c 1 * (x : ℂ) + (c 2 * (y : ℂ) + c 3 * (z : ℂ)) = 0 := by
    have ht := h (WithLp.toLp 2 ![x, y, z])
    simp only [poly, h0, h4, zero_mul, zero_add, add_zero] at ht
    exact ht
  have h1 : c 1 = 0 := by simpa using hlin 1 0 0
  have h2 : c 2 = 0 := by simpa using hlin 0 1 0
  have h3 : c 3 = 0 := by simpa using hlin 0 0 1
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem independent (s : V → ℝ) (hs : ∀ v, 0 < s v)
    (f : Fin 5 → H) (hf : ∀ j, ∀ᵐ v : V, f j v = (↑(s v * test v j) : ℂ)) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply coeff_zero c
  apply poly_zero c
  have hsum := sum_ae s f hf c Finset.univ
  rw [hc] at hsum
  filter_upwards [hsum, zero_ae] with v hv hz
  have hsn : (s v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs v).ne'
  rw [← sum_test]
  exact (mul_eq_zero.mp (hv.symm.trans hz)).resolve_left hsn

end ExactFluid.MacroRank
end
