-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.HighModes
public import ExactFluid.BranchBound

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Fluid
open HighFrequency

abbrev Parameter := ℂ × Velocity

def multiplier (u : Parameter) (v : Velocity) : ℂ :=
  u.1 + ↑(inner ℝ u.2 v) * Complex.I

theorem multiplier_ne {u : Parameter} (hu : u ≠ 0) :
    ∀ᵐ v, multiplier u v ≠ 0 := by
  by_cases hz : u.2 = 0
  · have h : u.1 ≠ 0 := fun h => hu (Prod.ext h hz)
    exact ae_of_all _ (fun v => by simp [multiplier,hz,h])
  let s : AffineSubspace ℝ Velocity :=
    ⟨{v | inner ℝ u.2 v = -u.1.im}, by
      intro c x y z hx hy hz'
      change inner ℝ u.2 x = -u.1.im at hx
      change inner ℝ u.2 y = -u.1.im at hy
      change inner ℝ u.2 z = -u.1.im at hz'
      change inner ℝ u.2 (c • (x - y) + z) = -u.1.im
      rw [inner_add_right,real_inner_smul_right,inner_sub_right,hx,hy,hz',sub_self,mul_zero,zero_add]⟩
  have hproper : s ≠ ⊤ := by
    intro hs
    have ht (v : Velocity) : inner ℝ u.2 v = -u.1.im := by
      change v ∈ s
      rw [hs]
      simp
    have h := (ht u.2).trans (ht 0).symm
    rw [inner_zero_right] at h
    exact hz (inner_self_eq_zero.mp h)
  have hnull : volume (s : Set Velocity) = 0 := by
    apply Measure.addHaar_affineSubspace
    exact hproper
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro v hv
  simp only [Set.mem_ofPred_eq, not_not] at hv
  have h := congrArg Complex.im hv
  simp [multiplier] at h
  change inner ℝ u.2 v = -u.1.im
  linarith

/-- The Gaussian macroscopic space may be any finite-dimensional subspace
on which the indicated weighted multiplication is defined. -/
def multiplierAction (P : Submodule ℝ Y₀) (ν : Velocity → ℝ)
    (A : Parameter →L[ℝ] P →L[ℝ] Y₀) : Prop :=
  ∀ u ψ, ∀ᵐ v, A u ψ v = multiplier u v * (ψ : Y₀) v / ↑(Real.sqrt (ν v))

theorem multiplier_lower (P : Submodule ℝ Y₀) [FiniteDimensional ℝ P]
    (ν : Velocity → ℝ) (hν : ∀ v, 0 < ν v)
    (A : Parameter →L[ℝ] P →L[ℝ] Y₀) (hA : multiplierAction P ν A) :
    ∃ c > (0:ℝ), ∀ u : Parameter, ∀ ψ : P, c * (‖u.1‖ + ‖u.2‖) * ‖ψ‖ ≤ ‖A u ψ‖ := by
  have hin (u : Parameter) (hu : u ≠ 0) : Function.Injective (A u) := by
    intro ψ φ he
    apply Subtype.ext
    apply Lp.ext
    have ht := hA u ψ
    rw [he] at ht
    filter_upwards [ht,hA u φ,multiplier_ne hu] with v h₁ h₂ h₃
    have hv : (↑(Real.sqrt (ν v)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hν v)).ne'
    exact mul_left_cancel₀ h₃ ((div_left_inj₀ hv).mp (h₁.symm.trans h₂))
  obtain ⟨c,hc,h⟩ := BranchBound.lowerBound A hin
  refine ⟨c/2,by positivity,fun u ψ => ?_⟩
  apply le_trans _ (h u ψ)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h₁ : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := le_max_right _ _
  nlinarith

/-- The lower estimate in Proposition 2.7, from the identity obtained by
moving the microscopic part of the transport multiplier to the right. -/
theorem macro_estimate (P : Submodule ℝ Y₀) [FiniteDimensional ℝ P]
    (ν : Velocity → ℝ) (hν : ∀ v, 0 < ν v) (A : Parameter →L[ℝ] P →L[ℝ] Y₀)
    (hA : multiplierAction P ν A) (D : ℝ) (hD : 0 < D) :
    ∃ C > (0:ℝ), ∀ u : Parameter, ∀ ψ : P, ∀ x y : Y₀, ∀ e : ℝ,
      A u ψ = x - y → ‖x‖ ≤ D*e → ‖y‖ ≤ D*(‖u.1‖+‖u.2‖)*e →
      (‖u.1‖+‖u.2‖)*‖ψ‖ ≤ C * (1+‖u.1‖+‖u.2‖) * e := by
  obtain ⟨c,hc,h⟩ := multiplier_lower P ν hν A hA
  refine ⟨D/c,by positivity,?_⟩
  intro u ψ x y e he hx hy
  have h₀ := h u ψ
  rw [he, mul_assoc] at h₀
  apply le_of_mul_le_mul_left _ hc
  exact (h₀.trans ((norm_sub_le x y).trans (add_le_add hx hy))).trans_eq (by field_simp; ring)

end Fluid

end ExactFluid
end
