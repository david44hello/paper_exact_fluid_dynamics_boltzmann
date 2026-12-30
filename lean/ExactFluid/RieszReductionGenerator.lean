-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralCore
public import ExactFluid.EigenOrbit
public import ExactFluid.RieszReductionOperator

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit.RieszReduction
open ExactFluid.Semigroup ExactFluid.Spectrum Set

variable {S : CFlow} {a τ : ℝ}

private theorem commute_time (law : IsContinuousSemigroup (flow S)) (hτ : 0 < τ) {s : ℝ}
    (hs : 0 ≤ s) (x : Space) : S s (S τ x) = S τ (S s x) := by
  exact (law.add s τ hs hτ.le x).symm.trans
    (by rw [add_comm]; exact law.add _ _ hτ.le hs x)

private theorem at_time (law : IsContinuousSemigroup (flow S)) (hτ : 0 < τ)
    {x : Space} {z : ℂ}
    (hd : HasDerivWithinAt (fun t => S t x) (z • x) (Ici 0) 0) :
    S τ x = Complex.exp (z * τ) • x :=
  EigenOrbit.exponential S law.zero (fun s hs t ht => law.add s t hs ht)
    law.continuous x z hd τ hτ.le

private theorem exp_cutoff (hτ : 0 < τ) (z : ℂ) :
    Real.exp (-a*τ) ≤ ‖Complex.exp (z * τ)‖ ↔ -a ≤ z.re := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,Real.exp_le_exp,mul_le_mul_iff_left₀ hτ]

/-- An ambient generator matrix on a subspace, with the domain condition explicit. -/
def Represents (S : CFlow) {V : Submodule ℂ Space} (G : Module.End ℂ V) : Prop :=
  ∀ x : V, ∃ h : (x : Space) ∈ (generator (flow S)).domain,
    generator (flow S) ⟨x,h⟩ = (G x : Space)

/-- The recursive domain condition in Spectrum.root agrees, at every order,
with the ordinary matrix kernel on the invariant subspace. -/
theorem Represents.root_iff {V : Submodule ℂ Space} {G : Module.End ℂ V}
    (hG : Represents S G) (z : ℂ) (n : ℕ) (x : V) :
    root (flow S) z n x ↔ ((G - z • 1)^n) x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [root,pow_zero,one_apply_eq_self]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  | succ n ih =>
    obtain ⟨hx,he⟩ := hG x
    rw [root,pow_succ,mul_apply_eq_comp,← ih]
    constructor
    · rintro ⟨_,hr⟩
      rw [he] at hr
      exact hr
    · intro hr
      exact ⟨hx,by rw [he]; exact hr⟩

namespace Decomposition
variable (D : Decomposition (S τ) (Real.exp (-a*τ))) (hτ : 0 < τ)
include hτ

/-- The projection at any positive time respects the entire semigroup. -/
theorem commute_flow (law : IsContinuousSemigroup (flow S)) (t : ℝ) (ht : 0 ≤ t)
    (x : Space) : D.P (S t x) = S t (D.P x) :=
  D.commute (S t) (commute_time law hτ ht) x

theorem on_range (law : IsContinuousSemigroup (flow S)) :
    IsContinuousSemigroupOn (flow S) D.V := by
  apply law.on_invariant
  intro t ht x hx
  change S t x ∈ D.V
  simpa only [D.commute_flow hτ law t ht,D.fix x hx] using D.mem (S t x)

theorem matrix (law : IsContinuousSemigroup (flow S)) :
    ∃ G : Module.End ℂ D.V, Represents S G := by
  have := D.finite
  obtain ⟨G,hG⟩ := (D.on_range hτ law).exists_generator
  refine ⟨G,fun x => hasDerivWithinAt_iff_generator.mp ?_⟩
  simpa only [law.zero] using hG x 0 le_rfl

/-- Induct on a generator chain. After subtracting the projected chain the
last nonzero vector would be an exterior eigenvector in the complementary
space. This only differentiates orbits already known to have a derivative. -/
theorem root_mem (law : IsContinuousSemigroup (flow S)) {z : ℂ} (hz : -a ≤ z.re)
    {n : ℕ} {x : Space} (hx : root (flow S) z n x) : x ∈ D.V := by
  induction n generalizing x with
  | zero =>
    rw [root] at hx
    rw [hx]
    exact D.V.zero_mem
  | succ n ih =>
    obtain ⟨h,hr⟩ := hx
    let y := generator (flow S) ⟨x,h⟩
    have hy : D.P (y - z • x) = y - z • x := D.fix _ (ih hr)
    rw [map_sub,map_smul] at hy
    have hd : HasDerivWithinAt (fun t => S t x) y (Ici 0) 0 :=
      hasDerivWithinAt_iff_generator.mpr ⟨h,rfl⟩
    have hp : HasDerivWithinAt (fun t => S t (D.P x)) (D.P y) (Ici 0) 0 := by
      have hc := (D.P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd
      exact hc.congr_of_mem (fun t ht => (D.commute_flow hτ law t ht x).symm) le_rfl
    have hd' : HasDerivWithinAt (fun t => S t (x - D.P x)) (z • (x - D.P x)) (Ici 0) 0 := by
      have he : z • (x - D.P x) = y - D.P y := by
        rw [smul_sub,sub_eq_sub_iff_add_eq_add]
        rw [sub_eq_sub_iff_add_eq_add] at hy
        exact (add_comm _ _).trans hy
      simp only [map_sub,he]
      exact hd.sub hp
    have he : x - D.P x = 0 := D.inner (Complex.exp (z * τ))
      ((exp_cutoff hτ z).mpr hz) _ (D.sub_mem x) (at_time law hτ hd')
    exact (sub_eq_zero.mp he).symm ▸ D.mem x

/-- The matrix sees the entire closed upper half-plane, including its boundary. -/
theorem upper_eq (law : IsContinuousSemigroup (flow S)) {G : Module.End ℂ D.V}
    (hG : Represents S G) :
    upperSpectrum (flow S) a = {z | G.HasEigenvalue z} := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,he⟩,hz⟩
    have hv : (x : Space) ∈ D.V := D.root_mem hτ law hz (n:=1)
      ⟨x.property,sub_eq_zero.mpr he⟩
    let v : D.V := ⟨x,hv⟩
    obtain ⟨_,h⟩ := hG v
    have he' : G v = z • v := Subtype.ext (h.symm.trans he)
    exact Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
      ⟨Module.End.mem_eigenspace_iff.mpr he',fun h => hx (congrArg Subtype.val h)⟩
  · intro hz
    obtain ⟨v,hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hz
    obtain ⟨h,he⟩ := hG v
    have hn : (v : Space) ≠ 0 := fun h => hv.2 (Subtype.ext h)
    have he' : generator (flow S) ⟨v,h⟩ = z • (v : Space) :=
      he.trans (congrArg Subtype.val hv.apply_eq_smul)
    have ht := at_time law hτ (z:=z) (x:=v) (hasDerivWithinAt_iff_generator.mpr ⟨h,he'⟩)
    have hr := D.outer _ _ v.property hn ht
    rw [exp_cutoff hτ] at hr
    exact ⟨⟨⟨v,h⟩,hn,he'⟩,hr⟩

include D in
theorem upper_finite (law : IsContinuousSemigroup (flow S)) :
    (upperSpectrum (flow S) a).Finite := by
  have := D.finite
  obtain ⟨G,hG⟩ := D.matrix hτ law
  rw [D.upper_eq hτ law hG]
  exact G.finite_hasEigenvalue

/-- The finite-dimensional primary decomposition supplies the reverse
inclusion. No semisimplicity or injectivity of the exponential is required. -/
theorem le_of_roots (law : IsContinuousSemigroup (flow S)) {W : Submodule ℂ Space}
    (hw : ∀ z ∈ upperSpectrum (flow S) a, ∀ n x, root (flow S) z n x → x ∈ W) :
    D.V ≤ W := by
  have := D.finite
  obtain ⟨G,hG⟩ := D.matrix hτ law
  have hle : (⨆ z : ℂ, G.maxGenEigenspace z) ≤ W.comap D.V.subtype := by
    refine iSup_le fun z => ?_
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank]
    by_cases hz : G.HasGenEigenvalue z (Module.finrank ℂ D.V)
    · have hu : z ∈ upperSpectrum (flow S) a := by
        rw [D.upper_eq hτ law hG]
        exact Module.End.hasEigenvalue_of_hasGenEigenvalue hz
      intro x hx
      rw [Module.End.genEigenspace_nat] at hx
      exact hw z hu _ x ((hG.root_iff z (Module.finrank ℂ D.V) x).mpr hx)
    · rw [Module.End.hasGenEigenvalue_iff,not_ne_iff] at hz
      rw [hz]
      exact bot_le
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
  intro x hx
  exact hle (show (⟨x,hx⟩ : D.V) ∈ (⊤ : Submodule ℂ D.V) from Submodule.mem_top)

/-- The exact range at the closed cutoff, even in the presence of boundary modes. -/
theorem range_eq_closed (law : IsContinuousSemigroup (flow S)) :
    D.V = Submodule.span ℂ {x | ∃ z : ℂ, -a ≤ z.re ∧ ∃ n, root (flow S) z n x} := by
  apply le_antisymm
  · exact D.le_of_roots hτ law fun z hz n x hx => Submodule.subset_span ⟨z,hz.2,n,hx⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨z,hz,n,hx⟩
    exact D.root_mem hτ law hz hx

/-- At a cut avoiding generator eigenvalues the closed exterior equals the
paper's strict slow root span. -/
theorem range_eq_slowSpace (law : IsContinuousSemigroup (flow S)) {bar : ℝ}
    (hc : cut (flow S) bar a) : D.V = slowSpace (flow S) a := by
  apply le_antisymm
  · exact D.le_of_roots hτ law fun z hz n x hx =>
      Submodule.subset_span ⟨z,lt_of_le_of_ne hz.2 (hc.2.2 z hz.1).symm,n,hx⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨z,hz,n,hx⟩
    exact D.root_mem hτ law (le_of_lt hz) hx

include D in
/-- Lift an exterior time-map eigenvalue to the generator by restricting the
whole semigroup to that eigenspace. This works even when several exponents
give the same time-map eigenvalue. -/
theorem lift_eigen (law : IsContinuousSemigroup (flow S)) {z : ℂ}
    (hz : Real.exp (-a*τ) ≤ ‖z‖) {x : Space} (hn : x ≠ 0) (he : S τ x = z • x) :
    ∃ w : ℂ, eigen (flow S) w ∧ -a ≤ w.re ∧ z = Complex.exp (w * τ) := by
  let U := (flow S τ).eigenspace z
  have hu : U ≤ D.V := fun y hy => D.mem_of_eigen hz (Module.End.mem_eigenspace_iff.mp hy)
  have := D.finite
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hu
  have hi : IsContinuousSemigroupOn (flow S) U := by
    apply law.on_invariant
    intro t ht y hy
    have hy' : S τ y = z • y := Module.End.mem_eigenspace_iff.mp hy
    apply Module.End.mem_eigenspace_iff.mpr
    change S τ (S t y) = z • S t y
    rw [← commute_time law hτ ht,hy',map_smul]
  have hne : U ≠ ⊥ := by
    intro h
    have hx : x ∈ U := Module.End.mem_eigenspace_iff.mpr he
    rw [h] at hx
    exact hn hx
  obtain ⟨w,v,hv,hv₀,horbit⟩ := hi.exists_exp_eigenvector hne
  obtain ⟨hd,hg⟩ := generator_of_exp horbit
  have he' : z = Complex.exp (w * τ) := by
    apply smul_left_injective ℂ hv₀
    change z • v = Complex.exp (w * τ) • v
    rw [← Module.End.mem_eigenspace_iff.mp hv,horbit τ hτ.le]
  rw [he',exp_cutoff hτ] at hz
  exact ⟨w,⟨⟨v,hd⟩,hv₀,hg⟩,hz,he'⟩

include D in
/-- Full spectral mapping on the closed exterior of the disk. -/
theorem spectrum_iff (law : IsContinuousSemigroup (flow S)) {z : ℂ}
    (hz : Real.exp (-a*τ) ≤ ‖z‖) :
    z ∈ spectrum ℂ (S τ) ↔ ∃ w ∈ upperSpectrum (flow S) a, z = Complex.exp (w * τ) := by
  constructor
  · intro h
    obtain ⟨x,hn,he⟩ := D.exists_eigen h hz
    obtain ⟨w,hw,hr,hz'⟩ := D.lift_eigen hτ law hz hn he
    exact ⟨w,⟨hw,hr⟩,hz'⟩
  · rintro ⟨w,⟨⟨x,hx,he⟩,_⟩,rfl⟩
    have ht := at_time law hτ (z:=w) (x:=x) (hasDerivWithinAt_iff_generator.mpr ⟨x.property,he⟩)
    rw [ContinuousLinearMap.spectrum_eq]
    exact Module.End.HasEigenvalue.mem_spectrum
      (Module.End.hasEigenvalue_of_hasEigenvector (x:=(x : Space))
        ⟨Module.End.mem_eigenspace_iff.mpr ht,hx⟩)

end Decomposition
end ExactFluid.SpectralSplit.RieszReduction
end
