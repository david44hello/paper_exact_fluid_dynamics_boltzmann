-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.CoefficientGenerator

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Spectrum SpectralSplit

variable {m : Maxwell} {T : Flow} {A B C : ℝ}

/-- The physical Grad identity applies to every a.e. version of the
perturbation. Form the quotient of that version first, so the argument of
the original collision integral never needs to be replaced. -/
theorem real_velocity (h : Physical.GradFormula m A B) :
    RealVelocityLaw m (rate m) (Physical.kernel m A B) := by
  intro u hu f _ he
  let g := fun v => f v / Real.sqrt (m.value v)
  have hp (v : Velocity) := (Real.sqrt_pos.mpr (m.value_pos v)).ne'
  have hg : g =ᵐ[volume] u := by
    filter_upwards [he] with v hv
    rw [show g v = f v / _ from rfl,hv,mul_div_cancel_left₀ _ (hp _)]
  have hu' : Physical.unweight m g = f := by
    funext v
    exact mul_div_cancel₀ _ (hp v)
  filter_upwards [h g (hu.ae_eq hg.symm)] with v hv
  have hk : (∫ w, (Physical.kernel m A B v w).re * u w) =
      ∫ w, (Physical.kernel m A B v w).re * g w :=
    integral_congr_ae (hg.symm.mono fun _ e => congrArg (_ * ·) e)
  rw [hk,← hv, show (rate m).freq v = collisionRate m.value v from rfl]
  have hv' := Physical.linearized_eq m g v
  unfold Physical.linearized at hv'
  rw [hu'] at hv'
  rw [sub_eq_iff_eq_add.mp hv'.symm]
  unfold g
  have := hp v
  field_simp

theorem characteristic_formula (hT : linearFlow m T)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C) :
    Duhamel m T (Raw.collisionMap G) :=
  SpectralSplit.Duhamel.identity
    (SpectralSplit.Duhamel.of_velocity (Raw.collisionMap_acts G)
      (velocity_of_real G (fun _ _ => rfl) (real_velocity hg))) hT

theorem homogeneous_split (hT : linearFlow m T)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < minRate m) (hc : cut T bar γ) :
    Raw.Conclusion m T q (minRate m) bar γ :=
  spectral_split hT (rate m) (minRate_pos m) (minRate_le m)
    G (fun _ _ => rfl) (characteristic_formula hT hg G) riesz hq hbar hc

end ModeEnergy

end ExactFluid
end
