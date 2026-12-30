-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.JordanSplit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private def blockMaps (A : Module.End ℂ V) : Submodule ℂ (Module.End ℂ V) where
  carrier := {T | ∃ (n : ℕ) (z : Fin n → ℂ) (P : Fin n → Module.End ℂ V),
    (∑ i, P i) = T ∧ ∀ i v, P i v ∈ A.maxGenEigenspace (z i)}
  zero_mem' := by
    refine ⟨0, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp
    · intro i
      exact Fin.elim0 i
  add_mem' := by
    rintro T S ⟨n, z, P, hP, eP⟩ ⟨m, w, Q, hQ, eQ⟩
    refine ⟨n + m, Fin.append z w, Fin.append P Q, ?_, ?_⟩
    · rw [Fin.sum_univ_add]
      simp [hP, hQ]
    · intro i
      induction i using Fin.addCases
      · rename_i j
        simpa using eP j
      · rename_i j
        simpa using eQ j
  smul_mem' := by
    rintro c T ⟨n, z, P, hP, eP⟩
    refine ⟨n, z, fun i => c • P i, ?_, ?_⟩
    · rw [← Finset.smul_sum, hP]
    · intro i v
      exact (A.maxGenEigenspace (z i)).smul_mem c (eP i v)

private lemma rankOne_mem_blockMaps (A : Module.End ℂ V)
    (f : V →ₗ[ℂ] ℂ) (v : V) :
    f.smulRight v ∈ blockMaps A := by
  let L : V →ₗ[ℂ] Module.End ℂ V :=
    { toFun := fun x => f.smulRight x
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        exact smul_add (f u) x y
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        exact smul_comm (f u) c x }
  have hall : (⨆ μ : ℂ, A.maxGenEigenspace μ) ≤ (blockMaps A).comap L := by
    refine iSup_le fun μ => ?_
    intro x hx
    change f.smulRight x ∈ blockMaps A
    refine ⟨1, fun _ => μ, fun _ => f.smulRight x, ?_, ?_⟩
    · simp
    · intro i u
      exact (A.maxGenEigenspace μ).smul_mem (f u) hx
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hall
  exact hall (show v ∈ (⊤ : Submodule ℂ V) by simp)

private lemma one_mem_blockMaps (A : Module.End ℂ V) :
    (1 : Module.End ℂ V) ∈ blockMaps A := by
  let b := Module.finBasis ℂ V
  have hid : (∑ i, (b.coord i).smulRight (b i)) = (1 : Module.End ℂ V) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact b.sum_repr v
  rw [← hid]
  apply Submodule.sum_mem
  intro i _
  exact rankOne_mem_blockMaps A (b.coord i) (b i)

private lemma pow_eq_zero_of_mem_maxGenEigenspace (A : Module.End ℂ V)
    (μ : ℂ) (v : V) (hv : v ∈ A.maxGenEigenspace μ) :
    ((A - μ • (1 : Module.End ℂ V)) ^ Module.finrank ℂ V) v = 0 := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.genEigenspace_nat] at hv
  exact hv

theorem blocks (A : Module.End ℂ V) (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (J : U →L[ℝ] V) :
    ∃ (n m : ℕ) (z : Fin n → ℂ) (P : Fin n → U →L[ℝ] V),
      (∑ j, P j) = J ∧
      ∀ j u, ((A - z j • (1 : Module.End ℂ V))^m) (P j u) = 0 := by
  obtain ⟨n, z, P, hP, eP⟩ := one_mem_blockMaps A
  let L : Module.End ℂ V →+ (U →L[ℝ] V) :=
    { toFun := fun T =>
        { toLinearMap := (LinearMap.restrictScalars ℝ T).comp J.toLinearMap
          cont := (LinearMap.continuous_of_finiteDimensional T).comp J.continuous }
      map_zero' := by
        apply ContinuousLinearMap.ext
        intro u
        rfl
      map_add' := by
        intro T S
        apply ContinuousLinearMap.ext
        intro u
        rfl }
  refine ⟨n, Module.finrank ℂ V, z, fun i => L (P i), ?_, ?_⟩
  · calc
      (∑ i, L (P i)) = L (∑ i, P i) := (map_sum L P Finset.univ).symm
      _ = L 1 := congrArg L hP
      _ = J := by
        apply ContinuousLinearMap.ext
        intro u
        rfl
  · intro i u
    change ((A - z i • (1 : Module.End ℂ V)) ^ Module.finrank ℂ V)
      (P i (J u)) = 0
    exact pow_eq_zero_of_mem_maxGenEigenspace A (z i) (P i (J u)) (eP i (J u))

end ExactFluid.JordanSplit
end
