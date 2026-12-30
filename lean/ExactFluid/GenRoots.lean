-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.GenRoots
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type} [AddCommGroup E] [Module ℂ E]

private theorem pow_apply_eigen (B : Module.End ℂ E) (v : E) (c : ℂ)
    (hv : B v = c • v) (n : ℕ) :
    (B ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ']

theorem slow (A : Module.End ℂ E) (γ : ℝ)
    (h : ∀ x, x ∈ Submodule.span ℂ {y : E | ∃ w : ℂ, -γ < w.re ∧
      ∃ n : ℕ, ((A - w • (1 : Module.End ℂ E))^n) y = 0}) :
    ∀ z, A.HasEigenvalue z → -z.re < γ := by
  intro z hz
  by_contra hnot
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hAv : A v = z • v := hv.apply_eq_smul
  let P : E → Prop := fun x =>
    ∃ B : Module.End ℂ E,
      (∀ T : Module.End ℂ E, Commute A T → Commute B T) ∧
      B x = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ B v = c • v
  have hp : P v := by
    refine Submodule.span_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ (h v)
    · rintro x ⟨w, hw, n, hn⟩
      have hzw : z ≠ w := by
        intro heq
        apply hnot
        rw [heq]
        linarith only [hw]
      refine ⟨(A - w • (1 : Module.End ℂ E)) ^ n, ?_, hn,
        (z - w) ^ n, pow_ne_zero _ (sub_ne_zero.mpr hzw), ?_⟩
      · intro T hT
        have hc : Commute (A - w • (1 : Module.End ℂ E)) T := by
          change (A - w • (1 : Module.End ℂ E)) * T =
            T * (A - w • (1 : Module.End ℂ E))
          rw [sub_mul, mul_sub, hT.eq, smul_mul_assoc, mul_smul_comm,
            one_mul, mul_one]
        exact hc.pow_left n
      · apply pow_apply_eigen
        change A v - w • v = (z - w) • v
        rw [hAv, sub_smul]
    · refine ⟨1, ?_, ?_, 1, one_ne_zero, ?_⟩
      · intro T _
        exact Commute.one_left T
      · simp
      · simp
    · intro x y _ _ hx hy
      obtain ⟨B, hB, hBx, b, hb, hBv⟩ := hx
      obtain ⟨C, hC, hCy, c, hc, hCv⟩ := hy
      refine ⟨B * C, ?_, ?_, c * b, mul_ne_zero hc hb, ?_⟩
      · intro T hT
        change B * C * T = T * (B * C)
        rw [mul_assoc, (hC T hT).eq, ← mul_assoc, (hB T hT).eq, mul_assoc]
      · have hBC : Commute B C := hB C (hC A (Commute.refl A)).symm
        have hx' : (B * C) x = 0 := by
          rw [hBC.eq, mul_apply_eq_comp, hBx, map_zero]
        rw [map_add, hx', zero_add, mul_apply_eq_comp, hCy, map_zero]
      · rw [mul_apply_eq_comp, hCv, map_smul, hBv, smul_smul]
    · intro a x _ hx
      obtain ⟨B, hB, hBx, c, hc, hBv⟩ := hx
      refine ⟨B, hB, ?_, c, hc, hBv⟩
      rw [map_smul, hBx, smul_zero]
  obtain ⟨B, _, hB, c, hc, he⟩ := hp
  exact (smul_ne_zero hc hv0) (he.symm.trans hB)

end ExactFluid.GenRoots
end
