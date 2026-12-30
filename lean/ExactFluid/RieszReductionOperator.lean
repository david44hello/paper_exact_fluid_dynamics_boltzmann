-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit.RieszReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {A : E →L[ℂ] E} {r : ℝ}

private theorem solve_finite (V : Submodule ℂ E) [FiniteDimensional ℂ V]
    (hV : ∀ x ∈ V, A x ∈ V) (z : ℂ)
    (hz : ∀ x ∈ V, A x = z • x → x = 0) :
    ∀ x ∈ V, ∃ y ∈ V, A y - z • y = x := by
  let L : Module.End ℂ V := A.toLinearMap.restrict hV - z • 1
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hz x x.property (sub_eq_zero.mp (congrArg Subtype.val hx)))
  intro x hx
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val hy⟩

/-- An intertwiner with finite-dimensional image vanishes if each eigenvalue
on that image makes the corresponding shift surjective on the source. -/
private theorem zero_image (W : Submodule ℂ E) (B : E →L[ℂ] E)
    (hW : ∀ x ∈ W, A x ∈ W) (hc : ∀ x, B (A x) = A (B x))
    (hf : FiniteDimensional ℂ (W.map B.toLinearMap))
    (hs : ∀ z : ℂ, ∀ x ∈ W.map B.toLinearMap, x ≠ 0 → A x = z • x →
      ∀ y ∈ W, ∃ u ∈ W, A u - z • u = y) :
    ∀ x ∈ W, B x = 0 := by
  let U := W.map B.toLinearMap
  have hU : ∀ x ∈ U, A x ∈ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨A x,hW x hx,hc x⟩
  intro x hx
  by_contra hn
  have : Nontrivial U := ⟨⟨⟨B x,⟨x,hx,rfl⟩⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  let T : Module.End ℂ U := A.toLinearMap.restrict hU
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have he : A v = z • (v : E) := congrArg Subtype.val hv.apply_eq_smul
  have hsur := hs z v v.property (fun h => hv.2 (Subtype.ext h)) he
  have hon : Function.Surjective (T - z • 1 : Module.End ℂ U) := by
    rintro ⟨_,y,hy,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hsur y hy
    refine ⟨⟨B u,⟨u,hu,rfl⟩⟩,Subtype.ext ?_⟩
    change A (B u) - z • B u = B (A u - z • u)
    rw [map_sub,map_smul,hc]
  apply hv.2
  apply LinearMap.injective_iff_surjective.mpr hon
  rw [map_zero]
  exact sub_eq_zero.mpr hv.apply_eq_smul

namespace Decomposition
variable (D : Decomposition A r)

theorem invariant (x : E) (hx : x ∈ D.V) : A x ∈ D.V := by
  simpa only [D.comm,D.fix x hx] using D.mem (A x)

theorem sub_mem (x : E) : D.P (x - D.P x) = 0 := by
  rw [map_sub,D.fix _ (D.mem x),sub_self]

/-- A Riesz projection commutes with every bounded operator commuting with A.
Both off-diagonal maps have finite rank. -/
theorem commute (B : E →L[ℂ] E) (h : ∀ x, B (A x) = A (B x)) (x : E) :
    D.P (B x) = B (D.P x) := by
  have := D.finite
  let L := (1 - D.P).comp B
  have hl (u : E) : L u = B u - D.P (B u) := rfl
  have h₁ : ∀ y ∈ D.V, L y = 0 := by
    apply zero_image D.V L D.invariant
    · intro y
      rw [hl,hl,h,D.comm,map_sub]
    · infer_instance
    · intro z v hv hn he
      have hp : D.P v = 0 := by
        obtain ⟨y,_,rfl⟩ := hv
        exact D.sub_mem (B y)
      have hr : ‖z‖ < r := lt_of_not_ge fun hr => hn (D.inner z hr v hp he)
      exact solve_finite D.V D.invariant z fun y hy he' =>
        by_contra fun hn' => hr.not_ge (D.outer z y hy hn' he')
  let W := LinearMap.ker D.P.toLinearMap
  let R := D.P.comp B
  have h₂ : ∀ y ∈ W, R y = 0 := by
    have hw (y : E) (hy : y ∈ W) : A y ∈ W := by
      change D.P y = 0 at hy
      change D.P (A y) = 0
      rw [D.comm,hy,map_zero]
    apply zero_image W R hw
    · intro y
      change D.P (B (A y)) = A (D.P (B y))
      rw [h,D.comm]
    · apply Submodule.finiteDimensional_of_le (S₂ := D.V)
      rintro _ ⟨y,_,rfl⟩
      exact D.mem (B y)
    · intro z v hv hn he
      have hv' : v ∈ D.V := by
        obtain ⟨y,_,rfl⟩ := hv
        exact D.mem (B y)
      exact D.solve z (D.outer z v hv' hn he)
  have hu : D.P (B (x - D.P x)) = 0 := h₂ _ (D.sub_mem x)
  rw [map_sub,map_sub,sub_eq_zero] at hu
  exact hu.trans (sub_eq_zero.mp (show B (D.P x) - D.P (B (D.P x)) = 0 from
    h₁ _ (D.mem x))).symm

theorem mem_of_eigen {z : ℂ} (hr : r ≤ ‖z‖) {x : E} (hx : A x = z • x) :
    x ∈ D.V := by
  have he : A (x - D.P x) = z • (x - D.P x) := by
    rw [map_sub,← D.comm,hx,map_smul,smul_sub]
  exact (sub_eq_zero.mp (D.inner z hr _ (D.sub_mem x) he)).symm ▸ D.mem x

include D in

/-- The exterior spectrum consists of eigenvalues. We use this also for a
finite rank perturbation of the time-one map. -/
theorem exists_eigen [CompleteSpace E] {z : ℂ} (hz : z ∈ spectrum ℂ A) (hr : r ≤ ‖z‖) :
    ∃ x : E, x ≠ 0 ∧ A x = z • x := by
  have := D.finite
  by_contra! h
  have hn (x : E) (he : A x = z • x) : x = 0 := by
    by_contra hx
    exact h x hx he
  rw [spectrum.mem_iff, IsUnit.sub_iff, ContinuousLinearMap.isUnit_iff_bijective] at hz
  apply hz
  constructor
  · intro x y hxy
    change A x - z • x = A y - z • y at hxy
    apply sub_eq_zero.mp
    apply hn
    rw [map_sub,smul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at hxy ⊢
    rwa [add_comm (z • x)]
  · intro x
    obtain ⟨u,_,hu⟩ := solve_finite D.V D.invariant z (fun y _ => hn y) _ (D.mem x)
    obtain ⟨v,_,hv⟩ := D.solve z hr _ (D.sub_mem x)
    refine ⟨u+v,?_⟩
    change A (u+v) - z • (u+v) = x
    rw [map_add,smul_add,add_sub_add_comm,hu,hv,add_sub_cancel]

/-- Invert the exterior restriction and extend it by zero on the kernel. -/
theorem inverse (hr : 0 < r) :
    ∃ J : E →L[ℂ] E, (∀ x, J x ∈ D.V) ∧ (∀ x, J (A x) = D.P x) ∧
      ∀ x, A (J x) = D.P x := by
  have := D.finite
  let T : Module.End ℂ D.V := A.toLinearMap.restrict D.invariant
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have he : A (x : E) = (0:ℂ) • (x : E) := by
      rw [zero_smul]
      exact congrArg Subtype.val hx
    exact hr.not_ge (by simpa using D.outer 0 x x.property (fun h => hn (Subtype.ext h)) he)
  let e := LinearEquiv.ofBijective T ⟨hi,LinearMap.surjective_of_injective hi⟩
  let F := D.P.codRestrict D.V D.mem
  let J := D.V.subtypeL.comp (e.symm.toLinearMap.toContinuousLinearMap.comp F)
  refine ⟨J,fun x => (e.symm (F x)).property,?_,fun x => congrArg Subtype.val
    (e.apply_symm_apply (F x))⟩
  intro x
  have h : F (A x) = e (F x) := Subtype.ext (D.comm x)
  change (e.symm (F (A x)) : E) = (F x : E)
  rw [h,e.symm_apply_apply]

end Decomposition

private theorem apply_mul_clm (B C : E →L[ℂ] E) (x : E) : (B * C) x = B (C x) := rfl

private theorem pow_eigen {z : ℂ} {x : E} (he : A x = z • x) (n : ℕ) :
    (A ^ n) x = z ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',apply_mul_clm,ih,map_smul,he,smul_smul,pow_succ]

/-- On an invariant kernel, the image of A^n - z^n lies in the image of A - z. -/
private theorem factor_shift {P : E →L[ℂ] E} (hc : ∀ x, P (A x) = A (P x))
    (z : ℂ) (n : ℕ) (x : E) (hx : P x = 0) :
    ∃ u, P u = 0 ∧ A u - z • u = (A ^ n) x - z ^ n • x := by
  induction n generalizing x with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih (A x) (by rw [hc,hx,map_zero])
    refine ⟨u + z^n • x,by rw [map_add,hu,map_smul,hx,smul_zero,add_zero],?_⟩
    rw [map_add,map_smul,smul_add,add_sub_add_comm,he,smul_smul,pow_succ A,
      apply_mul_clm, pow_succ' z]
    abel

/-- A split for one power supplies the split for the operator itself.
No choice of a complex n-th root is needed. -/
theorem decomposition_of_power {n : ℕ} (hn : 0 < n) (hr : 0 ≤ r)
    (D : Decomposition (A ^ n) (r ^ n)) : Nonempty (Decomposition A r) := by
  have hc : ∀ x, D.P (A x) = A (D.P x) := D.commute A (fun x => by
    change (A * A^n) x = (A^n * A) x
    rw [← pow_succ',← pow_succ])
  refine ⟨⟨D.V,D.finite,D.P,D.mem,D.fix,hc,?_,?_,?_⟩⟩
  · intro z x hx hn' he
    apply le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _)
    rw [← norm_pow]
    exact D.outer _ x hx hn' (pow_eigen he n)
  · intro z hz x hx he
    apply D.inner (z^n) _ x hx (pow_eigen he n)
    rw [norm_pow]
    exact pow_le_pow_left₀ hr hz n
  · intro z hz x hx
    have hr' : r ^ n ≤ ‖z ^ n‖ := by rw [norm_pow]; exact pow_le_pow_left₀ hr hz n
    obtain ⟨v,hv,he⟩ := D.solve _ hr' x hx
    rw [← he]
    exact factor_shift hc z n v hv

end ExactFluid.SpectralSplit.RieszReduction
end
