-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FourierDescent

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Fluid

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup X] [Module ℂ X]

/-- Fourier representation of the restriction to the global slow space.
All modes use one finite-dimensional generator, including when a wave
contributes only a proper subset of the hydrodynamic branches. The base
Maxwellian m has unit mass and zero mean. -/
structure FourierModel (m : Maxwell) (q ρ γ : ℝ) (i : E →L[ℝ] Gas) (X : Type)
    [AddCommGroup X] [Module ℂ X] where
  generator : Module.End ℂ X
  slow : ∀ z, generator.HasEigenvalue z → -z.re < γ
  coef : Wave → X →ₗ[ℂ] H
  real_part : E → X
  representation : ∀ x k, Represents m q (i x) k (coef k (real_part x))
  equation : ∀ k x, ∃ L T, LinearCollision m (coef k x) L ∧ Transport (wave k ρ) (coef k x) T ∧
    coef k (generator x) = (ρ:ℂ) • (L-T)

variable {m : Maxwell} {q ρ γ : ℝ} {i : E →L[ℝ] Gas}

theorem FourierModel.rescale (U : FourierModel m q ρ γ i X) (hρ : 0 < ρ)
    (z : ℂ) (hz : ((ρ:ℂ)⁻¹ • U.generator).HasEigenvalue z) :
    -z.re < γ/ρ := by
  obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
  have he := hx.apply_eq_smul
  change (ρ:ℂ)⁻¹ • U.generator x = z • x at he
  have hv : U.generator.HasEigenvalue ((ρ:ℂ)*z) := by
    have hp : U.generator.HasEigenvector ((ρ:ℂ)*z) x := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx.2⟩
      rw [mul_smul,← he,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hρ.ne')]
    exact Module.End.hasEigenvalue_of_hasEigenvector hp
  have h := U.slow _ hv
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  rw [lt_div_iff₀ hρ]
  linarith

theorem FourierModel.modes [FiniteDimensional ℂ X]
    (U : FourierModel m q ρ γ i X) (hρ : 0 < ρ) {K : H →L[ℂ] H}
    (hK : decomposes m K) (x : E) (k : Wave) :
    Nonempty (Mode m q ρ γ (i x) k) := by
  refine descend hK _ (U.coef k) (U.rescale hρ) ?_ (U.real_part x) (U.representation x k)
  intro u
  obtain ⟨L,T,hL,hT,he⟩ := U.equation k u
  refine ⟨L,T,hL,hT,?_⟩
  change U.coef k ((ρ:ℂ)⁻¹ • U.generator u) = L - T
  rw [map_smul,he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hρ.ne')]

/-- Finite-mode recovery and the exact ODE for a global slow spectral model.
The wave set works for all exponents, dimensions and splittings at this mass. -/
theorem determination_from_model {A B c : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (hc : 0 < c) (hd : Grad m c) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
        (q γ : ℝ) (i : E →L[ℝ] Gas),
      6 < q → γ ≤ cStar * ρ → Function.Injective i →
      FourierModel m q ρ γ i X → Conservation.CollisionInvariants q → Conservation.CompanionBound q →
      (∀ x k, active q (i x) k → k ∈ K) ∧
      Function.Injective (fun x => moments q K (i x)) ∧
      ∃ (D : Fields K →L[ℝ] E) (η : ℝ), 0 < η ∧
        (∀ x, D (moments q K (i x)) = x) ∧
        ∀ (M : Gas) (h : E → Gas) (δ : ℝ),
          (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
            ‖h x - h y‖ ≤ η * ‖x - y‖) → closedLaw q (graphSet M i h δ) K D := by
  obtain ⟨K,hK⟩ := decomposes_of_grad hA hB hg
  obtain ⟨cStar,hcStar,h⟩ := recover_modes hA hB hg hc hd
  refine ⟨cStar,hcStar,fun ρ hρ => ?_⟩
  obtain ⟨J,hJ⟩ := h ρ hρ
  refine ⟨J,?_⟩
  intro E X _ _ _ _ _ _ q γ i hq hγ hi U
  exact hJ q γ i hq hγ hi (fun x k _ => U.modes hρ hK x k)

end ModeEnergy

end ExactFluid
end
