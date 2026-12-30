-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.NoClosure

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency
open ExactFluid.Frequency

/-- Two envelopes for the conjugated unknown u = M⁻¹ᐟ² φ. -/
def gaussianWeight (v : Velocity) : ℝ := 1 / (1 + ‖v‖ ^ 2)
def polynomialWeight (q : ℝ) (v : Velocity) : ℝ :=
  1 / (bracket v ^ q * Real.sqrt (M v))

theorem gaussianWeight_pos (v : Velocity) : 0 < gaussianWeight v := by
  unfold gaussianWeight; positivity

theorem polynomialWeight_pos (q : ℝ) (v : Velocity) : 0 < polynomialWeight q v := by
  have hm : 0 < M v := gaussian_pos _
  have hb := bracket_pos v
  unfold polynomialWeight
  positivity

theorem polynomial_on_ball (q R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Velocity, ‖v‖ ≤ R → polynomialWeight q v ≤ C * gaussianWeight v := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hm : Continuous M := by unfold M gaussian; fun_prop
  have hp : Continuous (polynomialWeight q) := by
    unfold polynomialWeight
    refine continuous_const.div ((hb.rpow_const (fun v => Or.inl (bracket_pos v).ne')).mul
      hm.sqrt) (fun v => ?_)
    exact (mul_pos (Real.rpow_pos_of_pos (bracket_pos v) _)
      (Real.sqrt_pos.mpr (gaussian_pos _))).ne'
  have hg : Continuous gaussianWeight := by
    unfold gaussianWeight
    exact continuous_const.div (by fun_prop) (by intro; positivity)
  have h := (isCompact_closedBall (0:Velocity) R).image
    (hp.div hg (fun v => (gaussianWeight_pos v).ne'))
  obtain ⟨C,hC⟩ := h.bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun v hv => ?_⟩
  exact (div_le_iff₀ (gaussianWeight_pos v)).mp
    ((hC (mem_image_of_mem _ (show v ∈ Metric.closedBall (0:Velocity) R by
      simpa [Metric.mem_closedBall] using hv))).trans (le_max_right _ _))

/-- Only the growth at infinity is needed in the tail argument. -/
theorem frequency_grows (L : ℝ) :
    ∃ R : ℝ, ∀ v : Velocity, R ≤ ‖v‖ → L ≤ UnitGas.ν ‖v‖ := by
  refine ⟨1 + (L - ν 0) / lo, ?_⟩
  intro v hv
  have hB : ‖v‖ ≤ Real.sqrt (1 + ‖v‖ ^ 2) :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  have hν := (ordered_bounds (r := 0) (s := ‖v‖) le_rfl (norm_nonneg _)).1
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_one] at hν
  have hu : (L - ν 0) / lo ≤ Real.sqrt (1 + ‖v‖^2) - 1 := by linarith
  have hv' := (div_le_iff₀ lo_pos).mp hu
  unfold UnitGas.ν
  linarith

/-- Lemmas 1.1 and 1.2(i), in the conjugated coordinates. A row acts on
the two positive envelopes obtained from the polynomial and Gaussian weights. -/
structure TailRows (K : Velocity → Velocity → ℂ) (q : ℝ) where
  η : ℝ
  pos : 0 < η
  small : η < 1/4
  R : ℝ
  C : ℝ
  polynomial : ∀ᵐ v : Velocity, R ≤ ‖v‖ →
    Integrable (fun w => ‖K v w‖ * polynomialWeight q w) ∧
    (∫ w, ‖K v w‖ * polynomialWeight q w) ≤
      (1-2*η) * UnitGas.ν ‖v‖ * polynomialWeight q v
  gaussian : ∀ᵐ v : Velocity,
    Integrable (fun w => ‖K v w‖ * gaussianWeight w) ∧
    (∫ w, ‖K v w‖ * gaussianWeight w) ≤ C * gaussianWeight v

end HighFrequency

end ExactFluid
end
