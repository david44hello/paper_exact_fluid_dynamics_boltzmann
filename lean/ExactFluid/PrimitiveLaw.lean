-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PrimitiveChange
public import ExactFluid.PrimitiveRecovery

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Primitive
open PrimitiveChange

theorem measurable_prim : Measurable prim := by
  apply Measurable.of_eval
  intro j
  fin_cases j <;> simp [prim] <;> fun_prop

theorem continuous_prim {a : Vector} (ha : 0 < a 0) : ContinuousAt prim a := by
  exact (prim_contDiffAt a ha).continuousAt

/-- Density, mean velocity and temperature on the spatial torus. -/
def data (q : ℝ) (g : Gas) := prim ∘ localFields q g

/-- Same set of Fourier modes after the nonlinear change of variables
in the paragraph following Proposition 2.7. -/
theorem physical_fields {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} {m : Maxwell} {M : Gas} {S : Set Gas} {K : Finset Wave} {D : Fields K →L[ℝ] E}
    (hq : 6 < q) (hm : equilibrium q m M) (hlaw : closedLaw q S K D) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ g ∈ S, ∀ h ∈ S, ‖g-M‖ < r → ‖h-M‖ < r →
      ‖g-h‖ ≤ B * ‖observations K (data q g) - observations K (data q h)‖ := by
  obtain ⟨a,hpos,ha⟩ := fields_equilibrium hm
  obtain ⟨L,hL⟩ := inverse_derivative a hpos
  obtain ⟨R,V,C,hC,_,hr,_⟩ := hlaw
  apply change_fields hq ha K (show 0 < 1+C by positivity) _ prim measurable_prim (continuous_prim hpos) L hL
  intro g hg h hh
  exact (hr g hg h hh).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end Primitive

end ExactFluid
end
