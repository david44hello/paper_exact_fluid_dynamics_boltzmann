-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.ComplexGroup
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section

variable {n : ℕ} (e : E ≃ₗ[ℝ] (Fin n → ℝ))

private def realIn : E →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => Complex.ofRealCLM (e x i)
      map_add' := by
        intro x y
        funext i
        simp only [map_add, Pi.add_apply]
      map_smul' := by
        intro c x
        funext i
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }

private def coordPart (p : ℂ →L[ℝ] ℝ) : (Fin n → ℂ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => e.symm (fun i => p (z i))
      map_add' := by
        intro z w
        change e.symm (fun i => p ((z + w) i)) =
          e.symm (fun i => p (z i)) + e.symm (fun i => p (w i))
        rw [← map_add]
        apply congrArg e.symm
        funext i
        exact map_add p (z i) (w i)
      map_smul' := by
        intro c z
        change e.symm (fun i => p ((c • z) i)) =
          c • e.symm (fun i => p (z i))
        rw [← map_smul]
        apply congrArg e.symm
        funext i
        exact map_smul p c (z i) }

omit [FiniteDimensional ℝ E] in
private theorem coordPart_apply (p : ℂ →L[ℝ] ℝ) (z : Fin n → ℂ) :
    e (coordPart e p z) = fun i => p (z i) :=
  e.apply_symm_apply (fun i => p (z i))

private theorem realIn_left (x : E) :
    coordPart e Complex.reCLM (realIn e x) = x := by
  change e.symm (fun i => (↑(e x i) : ℂ).re) = x
  exact e.symm_apply_apply x

private def assemble (x y : E) : Fin n → ℂ :=
  realIn e x + Complex.I • realIn e y

private theorem assemble_apply (x y : E) (i : Fin n) :
    assemble e x y i = (↑(e x i) : ℂ) + Complex.I * ↑(e y i) :=
  rfl

private theorem re_assemble (x y : E) :
    coordPart e Complex.reCLM (assemble e x y) = x := by
  apply e.injective
  rw [coordPart_apply]
  funext i
  change (assemble e x y i).re = e x i
  simp [assemble_apply, Complex.mul_re]

private theorem im_assemble (x y : E) :
    coordPart e Complex.imCLM (assemble e x y) = y := by
  apply e.injective
  rw [coordPart_apply]
  funext i
  change (assemble e x y i).im = e y i
  simp [assemble_apply, Complex.mul_im]

private theorem assemble_parts (z : Fin n → ℂ) :
    assemble e (coordPart e Complex.reCLM z)
      (coordPart e Complex.imCLM z) = z := by
  funext i
  rw [assemble_apply, coordPart_apply, coordPart_apply]
  change (↑(z i).re : ℂ) + Complex.I * ↑(z i).im = z i
  rw [mul_comm Complex.I]
  exact Complex.re_add_im (z i)

private theorem assemble_smul (c : ℂ) (x y : E) :
    assemble e (c.re • x - c.im • y) (c.re • y + c.im • x) =
      c • assemble e x y := by
  funext i
  simp only [assemble_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private def complexOp (L : E →L[ℝ] E) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        assemble e (L (coordPart e Complex.reCLM z))
          (L (coordPart e Complex.imCLM z))
      map_add' := by
        intro z w
        simp only [assemble, map_add, smul_add]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro c z
        change assemble e (L (coordPart e Complex.reCLM (c • z)))
            (L (coordPart e Complex.imCLM (c • z))) =
          c • assemble e (L (coordPart e Complex.reCLM z))
            (L (coordPart e Complex.imCLM z))
        rw [← assemble_parts e z]
        simp only [← assemble_smul, re_assemble, im_assemble,
          map_sub, map_add, map_smul] }

private theorem complexOp_apply (L : E →L[ℝ] E) (z : Fin n → ℂ) :
    complexOp e L z =
      assemble e (L (coordPart e Complex.reCLM z))
        (L (coordPart e Complex.imCLM z)) :=
  rfl

end

theorem realize (S : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E)
    (h₀ : ∀ x, S 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s => S s x) (S t (B x)) t) :
    ∃ (n : ℕ) (A : Module.End ℂ (Fin n → ℂ))
      (T : ℝ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (J : E →L[ℝ] (Fin n → ℂ)) (P : (Fin n → ℂ) →L[ℝ] E),
      (∀ x, P (J x) = x) ∧ (∀ t x, P (T t x) = S t (P x)) ∧
      (∀ x, T 0 x = x) ∧
      (∀ x t, HasDerivAt (fun s => T s x) (T t (A x)) t) := by
  let e := (Module.finBasis ℝ E).equivFun
  refine ⟨Module.finrank ℝ E, (complexOp e B).toLinearMap,
    fun t => complexOp e (S t), realIn e, coordPart e Complex.reCLM,
    ?_, ?_, ?_, ?_⟩
  · exact realIn_left e
  · intro t x
    rw [complexOp_apply, re_assemble]
  · intro x
    simp only [complexOp_apply, h₀, assemble_parts]
  · intro x t
    have hJ (y : E) :
        HasDerivAt (fun s => realIn e (S s y))
          (realIn e (S t (B y))) t :=
      (realIn e).hasFDerivAt.comp_hasDerivAt t (hd y t)
    change HasDerivAt (fun s => complexOp e (S s) x)
      (complexOp e (S t) (complexOp e B x)) t
    simp only [complexOp_apply, re_assemble, im_assemble]
    exact (hJ (coordPart e Complex.reCLM x)).add
      ((hJ (coordPart e Complex.imCLM x)).const_smul Complex.I)

end ExactFluid.ComplexGroup
end
