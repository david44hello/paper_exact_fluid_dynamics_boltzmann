-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.BranchBound
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem unitLowerBound (A : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ u : E, u ≠ 0 → Function.Injective (A u)) :
    ∃ c > (0 : ℝ), ∀ u : E, ‖u‖ = 1 → ∀ v : F, ‖v‖ = 1 → c ≤ ‖A u v‖ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  let S : Set (E × F) :=
    Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : F) 1
  have hcompact : IsCompact S :=
    (isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : F) 1)
  have hmem (u : E) (v : F) :
      (u, v) ∈ S ↔ ‖u‖ = 1 ∧ ‖v‖ = 1 := by
    simp [S]
  let f : E × F → ℝ := fun p => ‖A p.1 p.2‖
  have hf : Continuous f := by
    have hA : Continuous (fun p : E × F => A p.1) :=
      A.continuous.comp continuous_fst
    exact (hA.clm_apply continuous_snd).norm
  by_cases hS : S.Nonempty
  · obtain ⟨⟨x, y⟩, hxy, hmin⟩ :=
      hcompact.exists_isMinOn hS hf.continuousOn
    obtain ⟨hx, hy⟩ := (hmem x y).mp hxy
    have hx0 : x ≠ 0 := by
      intro heq
      simp [heq] at hx
    have hy0 : y ≠ 0 := by
      intro heq
      simp [heq] at hy
    refine ⟨‖A x y‖, ?_, ?_⟩
    · apply norm_pos_iff.mpr
      intro heq
      exact hy0 (h x hx0 (heq.trans (map_zero (A x)).symm))
    · intro u hu v hv
      exact hmin ((hmem u v).mpr ⟨hu, hv⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro u hu v hv
    exact (hS ⟨(u, v), (hmem u v).mpr ⟨hu, hv⟩⟩).elim

theorem lowerBound (A : E →L[ℝ] F →L[ℝ] G)
    (h : ∀ u : E, u ≠ 0 → Function.Injective (A u)) :
    ∃ c > (0 : ℝ), ∀ u : E, ∀ v : F, c * ‖u‖ * ‖v‖ ≤ ‖A u v‖ := by
  obtain ⟨c, hc, hbound⟩ := unitLowerBound A h
  refine ⟨c, hc, ?_⟩
  intro u v
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu'),
      inv_mul_cancel₀ hu'.ne']
  have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv'),
      inv_mul_cancel₀ hv'.ne']
  have hcv := hbound (‖u‖⁻¹ • u) hu1 (‖v‖⁻¹ • v) hv1
  rw [map_smul A] at hcv
  change c ≤ ‖‖u‖⁻¹ • (A u (‖v‖⁻¹ • v))‖ at hcv
  rw [map_smul (A u), norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu'), abs_of_pos (inv_pos.mpr hv'),
    ← div_eq_inv_mul, ← div_eq_inv_mul] at hcv
  exact (le_div_iff₀ hv').mp ((le_div_iff₀ hu').mp hcv)

end ExactFluid.BranchBound
end
