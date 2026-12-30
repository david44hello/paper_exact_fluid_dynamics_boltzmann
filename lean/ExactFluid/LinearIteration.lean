-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearCutoff

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Picard series and bounded convergence -/

variable {θ : ℝ → ℝ} {f g n : Rep} {S : Set Velocity} {B : ℝ}

def term (m : Maxwell) (θ : ℝ → ℝ) (S : Set Velocity) (f : Rep) : ℕ → Rep
  | 0 => f
  | j+1 => step m θ S (term m θ S f j)

def series (m : Maxwell) (θ : ℝ → ℝ) (S : Set Velocity) (f : Rep) : Rep :=
  fun u => ∑' j, term m θ S f j u

def prefixSum (W : ℕ → Rep) (k : ℕ) : Rep := ∑ j ∈ Finset.range k, W j

theorem prefix_succ (W : ℕ → Rep) (k : ℕ) :
    prefixSum W (k+1) = prefixSum W k + W k := Finset.sum_range_succ W k

def envelope (η B : ℝ) (j : ℕ) := ratio η ^ j * (B / (1-η))

namespace Control
variable (H : Control q m S β η) (h : Damping T θ)
include H

theorem envelope_nn (hB : 0 ≤ B) (j : ℕ) : 0 ≤ envelope η B j :=
  mul_nonneg (pow_nonneg H.nonneg j) (div_nonneg hB (by linarith [H.small]))

/-- Apply the shared geometric estimate to the scalar majorant. Pointwise
values of successive terms need not contract at the same phase point. -/
theorem envelope_sum (hB : 0 ≤ B) :
    Summable (envelope η B) ∧ ∑' j, envelope η B j ≤ B / η := by
  have hh := FastSeries.sum_tail η B H.pos H.small hB (envelope η B)
    (by rw [Real.norm_of_nonneg (H.envelope_nn hB 0)]; simp [envelope])
    (by
      intro j
      rw [Real.norm_of_nonneg (H.envelope_nn hB (j+1)),
        Real.norm_of_nonneg (H.envelope_nn hB j)]
      simp only [envelope, pow_succ', mul_assoc, ratio, le_refl])
  exact ⟨hh.1, (le_abs_self _).trans hh.2⟩

include h

theorem term_bound (hf : Bound q β T f (B / (1-η))) (j : ℕ) :
    Bound q β T (term m θ S f j) (envelope η B j) := by
  induction j with
  | zero => simpa [term, envelope] using hf
  | succ j ih =>
    rw [term, envelope, pow_succ', mul_assoc]
    exact H.step_bound h ih

theorem prefix_bound (hB : 0 ≤ B) (hf : Bound q β T f (B / (1-η))) (k : ℕ) :
    Bound q β T (prefixSum (term m θ S f) k) (B / η) := by
  have hb (i : ℕ) : Bound q β T (prefixSum (term m θ S f) i)
      (∑ j ∈ Finset.range i, envelope η B j) := by
    induction i with
    | zero => simpa [prefixSum] using Bound.zero q β T
    | succ i ih =>
      rw [prefix_succ, Finset.sum_range_succ]
      exact ih.add (H.term_bound h hf i)
  have hs := H.envelope_sum hB
  exact (hb k).mono ((hs.1.sum_le_tsum _ (fun j _ => H.envelope_nn hB j)).trans hs.2)

theorem summable (hB : 0 ≤ B) (hf : Bound q β T f (B / (1-η))) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, Summable (fun j => |term m θ S f j (t,z)|) := by
  filter_upwards [ae_all_iff.mpr fun j => (H.term_bound h hf j).le t ht] with z hz
  apply Summable.of_nonneg_of_le (fun j => abs_nonneg _) _
    ((H.envelope_sum hB).1.div_const (weight β T t * poly q z.2))
  intro j
  rw [le_div_iff₀' (mul_pos (weight_pos _ _ _) (poly_pos _ _)), mul_assoc, mul_comm (poly _ _)]
  exact hz j

theorem prefix_lim (hB : 0 ≤ B) (hf : Bound q β T f (B / (1-η))) :
    Lim T (prefixSum (term m θ S f)) (series m θ S f) := by
  intro t ht
  filter_upwards [H.summable h hB hf ht] with z hz
  simp only [prefixSum, Finset.sum_apply, series]
  exact hz.of_norm.hasSum.tendsto_sum_nat

theorem series_bound (hB : 0 ≤ B) (hf : Bound q β T f (B / (1-η))) :
    Bound q β T (series m θ S f) (B / η) := by
  refine ⟨Measurable.tsum (fun j => (H.term_bound h hf j).meas),
    div_nonneg hB H.pos.le, fun t ht => ?_⟩
  filter_upwards [H.prefix_lim h hB hf t ht,
    ae_all_iff.mpr fun j => (H.prefix_bound h hB hf j).le t ht] with z hz hb
  exact le_of_tendsto' ((hz.abs.mul_const _).const_mul _) hb

theorem prefix_equation (hB : 0 ≤ B) (hf : Bound q β T f (B / (1-η))) (j : ℕ) :
    EqAt T (prefixSum (term m θ S f) (j+1)) (f + step m θ S (prefixSum (term m θ S f) j)) := by
  induction j with
  | zero =>
    have hb := H.step_bound h (Bound.zero q β T)
    intro t ht
    filter_upwards [hb.le t ht] with z hz
    rw [mul_zero] at hz
    have he := abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left
      (nonpos_of_mul_nonpos_right hz (weight_pos _ _ _)) (poly_pos _ _))
    simp [prefixSum, term, he]
  | succ j ih =>
    intro t ht
    filter_upwards [ih t ht, H.step_add h (H.prefix_bound h hB hf j) (H.term_bound h hf j) t ht]
      with z hz hw
    rw [prefix_succ _ (j+1), Pi.add_apply, hz, Pi.add_apply, Pi.add_apply, add_assoc,
      prefix_succ _ j, hw, Pi.add_apply, term]

theorem fixed (hB : 0 ≤ B) (hf : Bound q β T f (B / (1-η))) :
    EqAt T (series m θ S f) (f + step m θ S (series m θ S f)) := by
  have he := H.prefix_lim h hB hf
  have hl := H.step_lim h (H.prefix_bound h hB hf) (H.series_bound h hB hf) he
  intro t ht
  filter_upwards [he t ht, hl t ht, ae_all_iff.mpr fun j => H.prefix_equation h hB hf j t ht]
    with z hz hw hp
  apply tendsto_nhds_unique (hz.comp (tendsto_add_atTop_nat 1))
  exact (hw.const_add (f (t,z))).congr (fun j => (hp j).symm)

end Control


/-- Bounded a.e. convergence propagates through every finite iterate and then
through the infinite series. No convergence in the polynomial sup norm is needed. -/
theorem Control.series_limit (H : Control q m S β η) (h : Damping T θ)
    {F : ℕ → Rep} (hB : 0 ≤ B)
    (hf : ∀ i, Bound q β T (F i) (B / (1-η))) (hg : Bound q β T g (B / (1-η)))
    (he : Lim T F g) :
    Lim T (fun i => series m θ S (F i)) (series m θ S g) := by
  have hl (j : ℕ) : Lim T (fun i => term m θ S (F i) j) (term m θ S g j) := by
    induction j with
    | zero => exact he
    | succ j ih =>
      exact H.step_lim h (fun i => H.term_bound h (hf i) j) (H.term_bound h hg j) ih
  intro t ht
  filter_upwards [ae_all_iff.mpr fun j => hl j t ht, ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun j => (H.term_bound h (hf i) j).le t ht] with z hz hw
  refine tendsto_tsum_of_dominated_convergence (f := fun i j => term m θ S (F i) j (t,z))
    (g := fun j => term m θ S g j (t,z))
    ((H.envelope_sum hB).1.div_const (weight β T t * poly q z.2)) hz ?_
  filter_upwards with i j
  rw [Real.norm_eq_abs, le_div_iff₀' (mul_pos (weight_pos _ _ _) (poly_pos _ _)),
    mul_assoc, mul_comm (poly _ _)]
  exact hw i j

end ExactFluid.LinearSource
end
