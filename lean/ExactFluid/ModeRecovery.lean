-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Lower
public import ExactFluid.Physical

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Fluid Physical

variable {m : Maxwell} {A B : ℝ}

theorem decomposes_kernel (hA : 0 < A) (hB : 0 < B) (hg : GradFormula m A B)
    {K : H →L[ℂ] H}
    (hK : ∀ u : H, ∀ᵐ v, K u v = ∫ w, Physical.kernel m A B v w * u w) :
    decomposes m K := by
  intro u y hL
  obtain ⟨φ,hrel,hkin⟩ := hL.kinetic
  have component (R : ℂ →L[ℝ] ℝ) (hR : MemLp (fun v => R (u v)) 2) :
      ∀ᵐ v : Velocity, R (y v + (denom m v : ℂ) * u v) = R (K u v) := by
    let f := fun w => Real.sqrt (m.value w) * R (φ w)
    have he : (fun v => R (u v)) =ᵐ[volume] f := by
      filter_upwards [hrel.2] with w hw
      rw [hw,← Complex.real_smul,map_smul,smul_eq_mul]
    have hu : unweight m f = perturbation m φ R := by
      funext w
      unfold unweight f perturbation
      rw [← mul_assoc,Real.mul_self_sqrt (m.value_pos _).le]
    filter_upwards [hg f (hR.ae_eq he),he,hK u,hkin] with v hv hfv hk hl
    have hlin : linearized m f v = R (y v) := by
      unfold linearized
      rw [hu,← hl R,mul_comm,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (m.value_pos _)).ne']
    have hint := kernel_integrable m hA.le hB.le v u
    have hki : R (K u v) = ∫ w, (Physical.kernel m A B v w).re * f w := by
      rw [hk,← R.integral_comp_comm hint]
      apply integral_congr_ae
      filter_upwards [he] with w hw
      change R (Physical.kernel m A B v w * u w) = _
      rw [show Physical.kernel m A B v w * u w = (Physical.kernel m A B v w).re • u w by
        rw [Complex.real_smul]; rfl]
      rw [map_smul,smul_eq_mul,hw]
    rw [linearized_eq, hv] at hlin
    rw [map_add,← Complex.real_smul,map_smul,smul_eq_mul,hfv,hki]
    unfold denom MemoryPDE.nu
    linarith only [hlin]
  filter_upwards [component Complex.reCLM (Lp.memLp u).re,
    component Complex.imCLM (Lp.memLp u).im] with v hr hi
  exact Complex.ext hr hi

theorem decomposes_of_grad (hA : 0 < A) (hB : 0 < B) (hg : GradFormula m A B) :
    ∃ K : H →L[ℂ] H, decomposes m K := by
  obtain ⟨K,hK⟩ := kernel_operator m hA hB
  exact ⟨K,decomposes_kernel hA hB hg hK⟩

/-- Proposition 2.7 with a concrete Fourier decomposition into invariant
subspaces of the normalized generator. The velocity estimates are consequences
of the Grad formula and dissipation. The cutoff constant is chosen before
the mass, exponent, projection, graph and set of active wave numbers. -/
theorem recover_modes
    (hA : 0 < A) (hB : 0 < B) (hg : GradFormula m A B) {c : ℝ} (hc : 0 < c)
    (hd : Grad m c) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (q γ : ℝ) (i : E →L[ℝ] Gas),
      6 < q → γ ≤ cStar * ρ → Function.Injective i →
      (∀ x k, active q (i x) k → Nonempty (Mode m q ρ γ (i x) k)) →
      Conservation.CollisionInvariants q → Conservation.CompanionBound q →
      (∀ x k, active q (i x) k → k ∈ K) ∧
      Function.Injective (fun x => moments q K (i x)) ∧
      ∃ (D : Fields K →L[ℝ] E) (η : ℝ), 0 < η ∧
        (∀ x, D (moments q K (i x)) = x) ∧
        ∀ (M : Gas) (h : E → Gas) (δ : ℝ),
          (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
            ‖h x - h y‖ ≤ η * ‖x - y‖) → closedLaw q (graphSet M i h δ) K D := by
  obtain ⟨K,hK⟩ := decomposes_of_grad hA hB hg
  obtain ⟨p,hD,hr,hb⟩ := constants hK (mul_pos hc (minRate_pos m))
    (hd.dissipation hc.le le_rfl)
  obtain ⟨cStar,hcStar,h⟩ := Conservation.determination p
  refine ⟨cStar,hcStar,fun ρ hρ => ?_⟩
  obtain ⟨S,hS⟩ := h ρ hρ
  refine ⟨S,?_⟩
  intro E _ _ _ q γ i hq hγ hi hmode
  exact hS q γ i hq hγ (slowEstimates_of_modes hq hρ hi hD hr hmode hb)

end ModeEnergy

end ExactFluid
end
