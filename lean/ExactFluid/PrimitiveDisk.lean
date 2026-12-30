-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PrimitiveLaw
public import ExactFluid.Fields

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Primitive
open PrimitiveChange
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} {M : Gas} {m : Maxwell} {i : E →L[ℝ] Gas}

/-- Uniform choice of slope and radius for the primitive variables.
The same choice works on the entire disk for each section through zero
satisfying these bounds, independently of its construction. -/
theorem full_disk (hq : 6 < q) (hm : equilibrium q m M) (K : Finset Wave)
    (D : Fields K →L[ℝ] E) (hi : ∀ x, D (moments q K (i x)) = x) :
    ∃ η δ₀ B : ℝ, 0 < η ∧ 0 < δ₀ ∧ 0 < B ∧
    ∀ h : E → Gas, h 0 = 0 → ∀ δ > (0:ℝ), δ ≤ δ₀ →
      (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
        ‖h x - h y‖ ≤ η * ‖x-y‖) →
      ∀ g ∈ graphSet M i h δ, ∀ f ∈ graphSet M i h δ,
        ‖g-f‖ ≤ B * ‖observations K (data q g) - observations K (data q f)‖ := by
  obtain ⟨J,hJ⟩ := (Fluid.moment_maps q hq K).1
  let η := (1/2:ℝ) / (1 + ‖D‖ * ‖J‖)
  have hη : 0 < η := by unfold η; positivity
  have hs : ‖D‖ * ‖J‖ * η ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη.le).trans_eq
    exact mul_div_cancel₀ _ (by positivity)
  let C := 1 + 2 * (‖i‖+η) * ‖D‖
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨a,hpos,ha⟩ := fields_equilibrium hm
  obtain ⟨L,hL⟩ := inverse_derivative a hpos
  obtain ⟨r,hr,B,hB,h⟩ := uniform_change_fields hq ha K hC prim measurable_prim
    (continuous_prim hpos) L hL
  have hc : 0 < ‖i‖+η := by positivity
  refine ⟨η,r/(‖i‖+η),B,hη,by positivity,hB,?_⟩
  intro f h0 δ hδ hd hf
  have inv := inverse_graph M i f J D δ η (by intro x; rw [hJ]; exact hi x) hη.le hf hs
  have hrec (x) (hx : x ∈ graphSet M i f δ) (y) (hy : y ∈ graphSet M i f δ) :
      ‖x-y‖ ≤ C * ‖moments q K x - moments q K y‖ := by
    rw [← hJ,← hJ]
    exact (inv x hx y hy).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have close (x) (hx : x ∈ graphSet M i f δ) : ‖x-M‖ < r := by
    obtain ⟨v,hv,rfl⟩ := hx
    have hv' : ‖v‖ < δ := by simpa using hv
    have hfv := hf v hv 0 (Metric.mem_ball_self hδ)
    rw [h0,sub_zero,sub_zero] at hfv
    dsimp only
    rw [add_assoc,add_sub_cancel_left]
    apply (norm_add_le _ _).trans_lt
    apply (add_le_add (i.le_opNorm _) hfv).trans_lt
    rw [← add_mul,mul_comm]
    exact (lt_div_iff₀ hc).mp (hv'.trans_le hd)
  exact fun x hx y hy => h _ hrec x hx y hy (close x hx) (close y hy)

end Primitive

end ExactFluid
end
