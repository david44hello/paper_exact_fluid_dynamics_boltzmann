-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralSplit
public import ExactFluid.GenRoots

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SpectralSplit
open Spectrum ExactFluid.Semigroup

variable {T : Flow} {γ : ℝ}

/-- The generator restricted to the root span. Neither diagonalizability
nor spectral mapping for infinite dimensional spaces is needed here. -/
theorem restrict_generator (T : Flow) (γ : ℝ) :
    ∃ A : Module.End ℂ (slowSpace T γ),
      (∀ x : slowSpace T γ, ∃ h : x.val ∈ (generator T).domain,
        generator T ⟨x.val,h⟩ = (A x).val) ∧
      ∀ z, A.HasEigenvalue z → -z.re < γ := by
  let V := slowSpace T γ
  let D := (generator T).domain
  let G : D →ₗ[ℂ] Space := (generator T).toFun
  have hv : V ≤ (V.comap G).map D.subtype := by
    apply Submodule.span_le.mpr
    rintro u ⟨z,hz,n,hn⟩
    have hu : u ∈ V := Submodule.subset_span ⟨z,hz,n,hn⟩
    cases n with
    | zero =>
      change u = 0 at hn
      exact hn.symm ▸ (Submodule.zero_mem _)
    | succ n =>
      obtain ⟨h,h'⟩ := hn
      have hr : G ⟨u,h⟩ - z • u ∈ V := Submodule.subset_span ⟨z,hz,n,h'⟩
      exact ⟨⟨u,h⟩,show G ⟨u,h⟩ ∈ V from sub_add_cancel (G ⟨u,h⟩) (z • u) ▸
        V.add_mem hr (V.smul_mem z hu),rfl⟩
  have hx (x : V) : ∃ h : x.val ∈ D, G ⟨x.val,h⟩ ∈ V := by
    obtain ⟨⟨u,hu⟩,hp,he⟩ := hv x.property
    have : u = x.val := he
    subst u
    exact ⟨hu,hp⟩
  choose d hd using hx
  let j := V.subtype.codRestrict D (fun x => d x)
  let A : Module.End ℂ V := (G.comp j).codRestrict V hd
  refine ⟨A,fun x => ⟨d x,rfl⟩,GenRoots.slow A γ ?_⟩
  let W := Submodule.span ℂ {y : V | ∃ w : ℂ, -γ < w.re ∧
    ∃ n : ℕ, ((A - w • (1 : Module.End ℂ V))^n) y = 0}
  have pow (z : ℂ) (n : ℕ) (u : V) (hr : root T z n u.val) :
      ((A - z • (1 : Module.End ℂ V))^n) u = 0 := by
    induction n generalizing u with
    | zero =>
      rw [pow_zero,one_apply_eq_self]
      exact Subtype.ext hr
    | succ n ih =>
      obtain ⟨h,h'⟩ := hr
      rw [pow_succ,mul_apply_eq_comp]
      exact ih _ h'
  have hspan : V ≤ W.map V.subtype := by
    apply Submodule.span_le.mpr
    rintro u ⟨z,hz,n,hr⟩
    let x : V := ⟨u,Submodule.subset_span ⟨z,hz,n,hr⟩⟩
    exact ⟨x,Submodule.subset_span ⟨z,hz,n,pow z n x hr⟩,rfl⟩
  intro x
  obtain ⟨y,hy,he⟩ := hspan x.property
  exact (show y = x from Subtype.ext he) ▸ hy

end SpectralSplit

end ExactFluid
end
