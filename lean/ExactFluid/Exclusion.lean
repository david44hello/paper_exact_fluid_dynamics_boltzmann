-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Basic
public import ExactFluid.Denominator
public import ExactFluid.HolderScale
public import ExactFluid.Resolvent
public import ExactFluid.L2Rows

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency

def divisor (ν : Velocity → ℝ) (a b k : ℝ) (w : Velocity) : ℂ :=
  ↑(ν w - a) + ↑(k * (w 0 - b)) * Complex.I

def modeEquation (K : Velocity → Velocity → ℂ) (ν : Velocity → ℝ)
    (k : ℝ) (z : ℂ) (u : Velocity → ℂ) : Prop :=
  ∀ᵐ v : Velocity,
    (z + ↑(ν v) + ↑(k * v 0) * Complex.I) * u v = ∫ w, K v w * u w

theorem divisor_form {k : ℝ} (hk : 0 < k) (ν : Velocity → ℝ) (z : ℂ) (v : Velocity) :
    divisor ν (-z.re) (-z.im / k) k v =
      z + ↑(ν v) + ↑(k * v 0) * Complex.I := by
  unfold divisor
  apply Complex.ext <;> simp <;> (try field_simp) <;> ring

/-- Integrability must be checked before using the ordinary integral as a bound. -/
def momentBound (p : ℝ) (f : Velocity → ℝ) (A : ℝ) : Prop :=
  Measurable f ∧ Integrable (fun w => ‖f w‖ ^ p) ∧ (∫ w, ‖f w‖ ^ p) ≤ A

theorem momentBound.mem {p A : ℝ} {f : Velocity → ℝ} (h : momentBound p f A)
    (hp : 0 < p) : MemLp f (ENNReal.ofReal p) := by
  apply (integrable_norm_rpow_iff h.1.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  exact h.2.1

theorem row_test (f g h : Velocity → ℝ) (A B C R k : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 < R) (hk : 0 < k)
    (hf : momentBound (5/2) f (A / R)) (hg : momentBound (5/3) g (B / k * R ^ (2/3 : ℝ)))
    (hh : Measurable h) (hdom : ∀ᵐ w, ‖h w‖ ≤ C * (‖f w‖ * ‖g w‖)) :
    Integrable h ∧ (∫ w, h w) ≤
      C * (A ^ (2/5 : ℝ) * B ^ (3/5 : ℝ)) / k ^ (3/5 : ℝ) := by
  have hpq : Real.HolderConjugate (5 / 2) (5 / 3) := by constructor <;> norm_num
  have hfg : Integrable (fun w => ‖f w‖ * ‖g w‖) := by
    apply ((hf.2.1.div_const (5/2 : ℝ)).add
      (hg.2.1.div_const (5/3 : ℝ))).mono' (hf.1.norm.mul hg.1.norm).aestronglyMeasurable
    filter_upwards with w
    simp only [Pi.mul_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖f w‖ * ‖g w‖)]
    exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hpq
  have hi := (hfg.const_mul C).mono' hh.aestronglyMeasurable hdom
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ w, C * (‖f w‖ * ‖g w‖) := integral_mono_ae hi (hfg.const_mul C)
      (hdom.mono fun w hw => (le_abs_self _).trans hw)
    _ ≤ _ := by
      rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (HolderScale.holder volume f g (hf.mem (by norm_num)) (hg.mem (by norm_num))
          A B R k hA hB hR hk hf.2.2 hg.2.2) hC

/-- Uniform exclusion for a normalized mode. The two moments may use different
factors for each row, spectral parameter and wave number, with common constants. -/
theorem exclude (K : Velocity → Velocity → ℂ) (ν : Velocity → ℝ)
    (A B C L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : ∀ v, Measurable (K v)) (hν : Measurable ν)
    (hk2 : ∀ v, MemLp (K v) 2)
    (hL : ∀ v, (∫ w, ‖K v w‖ ^ 2) ≤ L)
    (est : ∀ k : ℝ, 0 < k → ∀ a b : ℝ, ∀ v : Velocity,
      ∃ f g : Velocity → ℝ,
        momentBound (5/2) f (A / bracket v) ∧
        momentBound (5/3) g (B / k * bracket v ^ (2/3 : ℝ)) ∧
        ∀ᵐ w, ‖K v w‖ / ‖divisor ν a b k w‖ ≤ C * (‖f w‖ * ‖g w‖)) :
    ∃ k₀ > (0 : ℝ), ∀ k ≥ k₀, ∀ z : ℂ, ∀ u : Velocity → ℂ,
      MemLp u 2 → modeEquation K ν k z u → ∀ᵐ v, u v = 0 := by
  let P := C * (A ^ (2/5 : ℝ) * B ^ (3/5 : ℝ))
  have hP : 0 ≤ P := by unfold P; positivity
  let k₀ := (P+1) ^ (5/3 : ℝ)
  have h0 : 0 < k₀ := by unfold k₀; positivity
  refine ⟨k₀, h0, ?_⟩
  intro k hk z u hu he
  have hk' := h0.trans_le hk
  have ht : P / k ^ (3/5 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow h0.le hk (by norm_num : (0:ℝ) ≤ 3/5))
    unfold k₀
    rw [← Real.rpow_mul (by positivity), show (5/3 : ℝ)*(3/5) = 1 by norm_num, Real.rpow_one]
    exact lt_add_one _
  let a := -z.re
  let b := -z.im / k
  let D := divisor ν a b k
  have hrow (v : Velocity) : Integrable (fun w => ‖K v w‖ / ‖D w‖) ∧
      (∫ w, ‖K v w‖ / ‖D w‖) ≤ P / k ^ (3/5 : ℝ) := by
    obtain ⟨f,g,hf,hg,hdom⟩ := est k hk' a b v
    have hm : Measurable D := by unfold D divisor; fun_prop
    refine row_test f g _ A B C _ k hA hB hC (bracket_pos v) hk' hf hg
      ((hK v).norm.div hm.norm) ?_
    filter_upwards [hdom] with w hw
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖K v w‖ / ‖D w‖)]
    exact hw
  obtain ⟨U, hU⟩ := L2Rows.row_bound volume K u L hk2 hL hu
  apply Resolvent.vanishing volume K D u U _ (Denominator.ae_ne_zero ν a b k hk')
    ht (fun v => (hrow v).1) (fun v => (hrow v).2) hU
  filter_upwards [he] with v hv
  rw [show D v = _ from divisor_form hk' ν z v]
  exact hv

end HighFrequency

end ExactFluid
end
