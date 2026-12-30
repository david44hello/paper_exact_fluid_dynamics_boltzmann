-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib

@[expose] public section

namespace ExactFluid.Semigroup

/-! # Finite-dimensional invariant subspaces in Theorem 4.1 and Remark 4.2

Time is real, with all hypotheses restricted to nonnegative times. We obtain the
generator by differentiating integrated orbits and using finite dimensionality.
-/

open Set Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {T : ℝ → Module.End ℂ E}

/-- The graph of the generator is exactly the right derivative relation. -/
theorem hasDerivWithinAt_iff_generator {x y : E} :
    HasDerivWithinAt (fun t => T t x) y (Ici 0) 0 ↔
      ∃ hx : x ∈ (generator T).domain, generator T ⟨x, hx⟩ = y := by
  constructor
  · intro hd
    exact ⟨hd.differentiableWithinAt, hd.derivWithin (uniqueDiffWithinAt_Ici 0)⟩
  · rintro ⟨hx, rfl⟩
    have hdiff : DifferentiableWithinAt ℝ (fun t => T t x) (Ici 0) 0 := hx
    exact hdiff.hasDerivWithinAt

/-- Difference quotient formulation of the generator at a vector fixed at time zero. -/
theorem tendsto_quotient_iff_generator {x y : E} (hzero : T 0 x = x) :
    Tendsto (fun t : ℝ => t⁻¹ • (T t x - x)) (𝓝[>] 0) (𝓝 y) ↔
      ∃ hx : x ∈ (generator T).domain, generator T ⟨x, hx⟩ = y := by
  rw [← hasDerivWithinAt_iff_generator, hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hs : slope (fun t => T t x) 0 = fun t : ℝ => t⁻¹ • (T t x - x) := by
    funext t
    simp only [slope_def_module, sub_zero, hzero]
  rw [hs]

/-- Vectors with a differentiable orbit whose derivative is itself an orbit. -/
private def regularVectors (T : ℝ → Module.End ℂ E) : Submodule ℂ E where
  carrier := {x | ∃ y, ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun s => T s x) (T t y) (Ici 0) t}
  zero_mem' := by
    refine ⟨0, fun t _ => ?_⟩
    simpa only [map_zero] using hasDerivWithinAt_const t (Ici 0) (0 : E)
  add_mem' := by
    rintro x z ⟨y, hy⟩ ⟨w, hw⟩
    refine ⟨y + w, fun t ht => ?_⟩
    simpa only [map_add, Pi.add_def] using (hy t ht).add (hw t ht)
  smul_mem' := by
    rintro c x ⟨y, hy⟩
    refine ⟨c • y, fun t ht => ?_⟩
    simpa only [map_smul, Pi.smul_def] using (hy t ht).const_smul c

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- Remark 4.2. On a finite-dimensional space continuity can be checked with
any separating family of linear measurements, including finitely many test integrals. -/
theorem continuousOn_of_separating {ι X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → E} (φ : ι → E →ₗ[ℂ] ℂ)
    (hsep : ∀ x, (∀ i, φ i x = 0) → x = 0)
    (hc : ∀ i, ContinuousOn (fun t => φ i (f t)) s) : ContinuousOn f s := by
  have hker : LinearMap.ker (LinearMap.pi φ) = ⊥ := by
    exact LinearMap.ker_eq_bot'.mpr fun x hx => hsep x (fun i => congrFun hx i)
  apply (LinearMap.isClosedEmbedding_of_injective hker).isEmbedding.continuousOn_iff.mpr
  exact continuousOn_pi.mpr hc

/-- For the primitive F of the orbit of x, T(t) F(u) = F(t+u) - F(t).
The auxiliary continuous extension to negative times is only used for the FTC. -/
private theorem translate_integral (hT : IsContinuousSemigroup T) (x : E)
    {f : ℝ → E} (hf : Continuous f) (hfx : ∀ t : ℝ, 0 ≤ t → f t = T t x)
    {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    T t (∫ s in (0 : ℝ)..u, f s) = (∫ s in (0 : ℝ)..t + u, f s) - ∫ s in (0 : ℝ)..t, f s := by
  let := FiniteDimensional.completeSpace ℂ E
  let L : E →L[ℂ] E := LinearMap.toContinuousLinearMap (T t)
  calc
    _ = ∫ s in (0 : ℝ)..u, L (f s) :=
      (L.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm
    _ = ∫ s in (0 : ℝ)..u, f (t + s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu] at hs
      change T t (f s) = f (t + s)
      rw [hfx s hs.1, hfx _ (add_nonneg ht hs.1), hT.add t s ht hs.1]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_left, add_zero,
        intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _)]

private theorem mem_regularVectors (hT : IsContinuousSemigroup T) (x : E) :
    x ∈ regularVectors T := by
  let := FiniteDimensional.completeSpace ℂ E
  let f : ℝ → E := fun s => T (max s 0) x
  have hf : Continuous f :=
    (hT.continuous x).comp_continuous (continuous_id.max continuous_const)
      (fun s => le_max_right s 0)
  have hfx (s : ℝ) (hs : 0 ≤ s) : f s = T s x := by simp [f, max_eq_left hs]
  let F : ℝ → E := fun u => ∫ s in (0 : ℝ)..u, f s
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hreg (u : ℝ) (hu : 0 ≤ u) : F u ∈ regularVectors T := by
    refine ⟨T u x - x, fun t ht => ?_⟩
    have hd := ((hF (t + u)).comp_add_const t u).sub (hF t)
    rw [hfx _ (add_nonneg ht hu), hT.add t u ht hu, hfx t ht, ← map_sub] at hd
    exact hd.hasDerivWithinAt.congr_of_mem
      (fun s hs => translate_integral hT x hf hfx hu hs) ht
  -- The averages F(u)/u tend to x and lie in a closed subspace.
  have hzero : HasDerivAt F x 0 := by
    simpa only [hfx 0 le_rfl, hT.zero] using hF 0
  apply (regularVectors T).isClosed_of_finiteDimensional.mem_of_tendsto
    hzero.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (regularVectors T).smul_of_tower_mem _
    ((regularVectors T).sub_mem (hreg _ (add_nonneg le_rfl (le_of_lt hu))) (hreg 0 le_rfl))

/-- A continuous finite-dimensional semigroup has a linear generator defined on
the whole space. In particular the derivative at zero is a right derivative. -/
theorem IsContinuousSemigroup.exists_generator (hT : IsContinuousSemigroup T) :
    ∃ A : Module.End ℂ E, ∀ x : E, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => T s x) (T t (A x)) (Ici 0) t := by
  have hex (x : E) : ∃ y, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => T s x) (T t y) (Ici 0) t := mem_regularVectors hT x
  choose A hA using hex
  have h0 (x : E) : HasDerivWithinAt (fun s => T s x) (A x) (Ici 0) 0 := by
    simpa only [hT.zero] using hA x 0 le_rfl
  have hdom (x : E) : x ∈ (generator T).domain := (h0 x).differentiableWithinAt
  let G := (generator T).toFun.comp (LinearMap.id.codRestrict (generator T).domain hdom)
  have hG (x : E) : G x = A x := (h0 x).derivWithin (uniqueDiffWithinAt_Ici 0)
  refine ⟨G, fun x t ht => ?_⟩
  rw [hG]
  exact hA x t ht

end FiniteDimensional

private theorem hasDerivAt_exp_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (z * s)) (Complex.exp (z * t) * z) t := by
  simpa only [Complex.ofReal_one, mul_one] using
    (((hasDerivAt_id' t).ofReal_comp).const_mul z).cexp

/-- An exponential orbit puts its initial vector in the domain of the generator
and gives the generator eigenvalue, without any ambient differentiability hypothesis. -/
theorem hasDerivWithinAt_zero_of_exp {x : E} {z : ℂ}
    (hx : ∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (z * t) • x) :
    HasDerivWithinAt (fun t => T t x) (z • x) (Ici 0) 0 := by
  have hd := (hasDerivAt_exp_mul z 0).smul_const x
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hd
  exact hd.hasDerivWithinAt.congr_of_mem hx le_rfl

/-- In particular the generator is defined on the vector, with the stated value. -/
theorem generator_of_exp {x : E} {z : ℂ}
    (hx : ∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (z * t) • x) :
    ∃ h : x ∈ (generator T).domain, generator T ⟨x, h⟩ = z • x :=
  hasDerivWithinAt_iff_generator.mp (hasDerivWithinAt_zero_of_exp hx)

/-- Solve the scalar-coefficient vector ODE by the integrating factor exp(-zt). -/
private theorem orbit_eq_exp {g : ℝ → E} {z : ℂ}
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g (z • g t) (Ici 0) t)
    (t : ℝ) (ht : 0 ≤ t) : g t = Complex.exp (z * t) • g 0 := by
  let f : ℝ → E := fun s => Complex.exp (-z * s) • g s
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt f 0 (Ici 0) s := by
    change HasDerivWithinAt ((fun u : ℝ => Complex.exp (-z * u)) • g) 0 (Ici 0) s
    simpa only [smul_smul, mul_neg, neg_smul, add_neg_cancel] using
      (hasDerivAt_exp_mul (-z) s).hasDerivWithinAt.smul (hg s hs)
  have hc : ContinuousOn f (Icc 0 t) :=
    fun s hs => ((hd s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have heq := constant_of_has_deriv_right_zero hc
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t (right_mem_Icc.mpr ht)
  simpa only [f, neg_mul, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.ofReal_zero,
    mul_zero, neg_zero, add_zero, Complex.exp_zero, one_smul] using
      congrArg (fun v => Complex.exp (z * t) • v) heq

/-- The common eigenvector and its exponential eigenvalues for all nonnegative times. -/
theorem IsContinuousSemigroup.exists_exp_eigenvector [FiniteDimensional ℂ E] [Nontrivial E]
    (hT : IsContinuousSemigroup T) :
    ∃ (z : ℂ) (x : E), x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (z * t) • x := by
  obtain ⟨A, hA⟩ := hT.exists_generator
  obtain ⟨z, hz⟩ := A.exists_eigenvalue
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  refine ⟨z, x, hx.2, fun t ht => ?_⟩
  have hode (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt (fun r => T r x) (z • T s x) (Ici 0) s := by
    simpa only [hx.apply_eq_smul, map_smul] using hA x s hs
  simpa only [hT.zero] using orbit_eq_exp hode t ht

/-- Remark 4.2 in a purely algebraic function space. The supplied scalar measurements
are enough to put the required continuity on the finite-dimensional space itself.
No norm or topology on a space of ambient functions needs to be chosen. -/
theorem exists_exp_eigenvector_of_separating {F ι : Type*} [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ F] [Nontrivial F] {S : ℝ → Module.End ℂ F}
    (hzero : ∀ x, S 0 x = x)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x))
    (φ : ι → F →ₗ[ℂ] ℂ) (hsep : ∀ x, (∀ i, φ i x = 0) → x = 0)
    (hc : ∀ x i, ContinuousOn (fun t => φ i (S t x)) (Ici 0)) :
    ∃ (z : ℂ) (x : F), x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → S t x = Complex.exp (z * t) • x := by
  let e := (Module.finBasis ℂ F).equivFun
  let := NormedAddCommGroup.induced F _ e e.injective
  let := NormedSpace.induced ℂ F _ e
  have hS : IsContinuousSemigroup S :=
    ⟨hzero, hadd, fun x => continuousOn_of_separating φ hsep (hc x)⟩
  exact hS.exists_exp_eigenvector

/-- For a mild flow it is enough to know the laws and continuity on the candidate
invariant subspace. No continuity in the ambient space is required. -/
structure IsContinuousSemigroupOn (T : ℝ → Module.End ℂ E) (V : Submodule ℂ E) : Prop where
  invariant : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V
  zero : ∀ x ∈ V, T 0 x = x
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ V, T (s + t) x = T s (T t x)
  continuous : ∀ x ∈ V, ContinuousOn (fun t => T t x) (Ici 0)

variable {V : Submodule ℂ E}

theorem IsContinuousSemigroup.on_invariant (hT : IsContinuousSemigroup T)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) : IsContinuousSemigroupOn T V where
  invariant := hinv
  zero x _ := hT.zero x
  add s t hs ht x _ := hT.add s t hs ht x
  continuous x _ := hT.continuous x

namespace IsContinuousSemigroupOn

/-- Restrict the semigroup to the invariant subspace, preserving every orbit for t ≥ 0. -/
theorem exists_restriction (h : IsContinuousSemigroupOn T V) :
    ∃ S : ℝ → Module.End ℂ V, IsContinuousSemigroup S ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : V, (S t x : E) = T t x := by
  let S : ℝ → Module.End ℂ V := fun t =>
    (T (max t 0)).restrict (h.invariant _ (le_max_right t 0))
  have hS (t : ℝ) (ht : 0 ≤ t) (x : V) : (S t x : E) = T t x := by
    simp only [S, LinearMap.coe_restrict_apply, max_eq_left ht]
  refine ⟨S, ⟨?_, ?_, ?_⟩, hS⟩
  · intro x
    exact Subtype.ext ((hS 0 le_rfl x).trans (h.zero x x.property))
  · intro s t hs ht x
    apply Subtype.ext
    rw [hS _ (add_nonneg hs ht), hS _ hs, hS _ ht, h.add s t hs ht x x.property]
  · intro x
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (h.continuous x x.property).congr (fun t ht => hS t ht x)

variable [FiniteDimensional ℂ V]

/-- The restricted generator differentiates the orbits in the ambient norm as well.
In particular every vector of V is in the ambient generator domain. -/
theorem exists_generator (h : IsContinuousSemigroupOn T V) :
    ∃ A : Module.End ℂ V, ∀ x : V, ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => T s x) (T t (A x)) (Ici 0) t := by
  obtain ⟨S, hS, heq⟩ := h.exists_restriction
  obtain ⟨A, hA⟩ := hS.exists_generator
  refine ⟨A, fun x t ht => ?_⟩
  have hd := (V.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hA x t ht)
  rw [← heq t ht (A x)]
  exact hd.congr_of_mem (fun s hs => (heq s hs x).symm) ht

/-- The full invariant subspace lies in the domain of the ambient generator. -/
theorem le_generator_domain (h : IsContinuousSemigroupOn T V) : V ≤ (generator T).domain := by
  obtain ⟨A, hA⟩ := h.exists_generator
  intro x hx
  exact (hA ⟨x, hx⟩ 0 le_rfl).differentiableWithinAt

/-- A nonzero finite-dimensional invariant subspace contains a common eigenvector. -/
theorem exists_exp_eigenvector (h : IsContinuousSemigroupOn T V) (hne : V ≠ ⊥) :
    ∃ (z : ℂ) (x : E), x ∈ V ∧ x ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (z * t) • x := by
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨S, hS, heq⟩ := h.exists_restriction
  obtain ⟨z, x, hx, horbit⟩ := hS.exists_exp_eigenvector
  refine ⟨z, x, x.property, fun hx0 => hx (Subtype.ext hx0), fun t ht => ?_⟩
  rw [← heq t ht x, horbit t ht]
  rfl

/-- Remark 4.2. Excluding nonzero exponential solutions rules out the invariant subspace. -/
theorem eq_bot_of_no_exp_eigenvector (h : IsContinuousSemigroupOn T V)
    (hno : ∀ (z : ℂ) (x : E), (∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (z * t) • x) → x = 0) :
    V = ⊥ := by
  by_contra hne
  obtain ⟨z, x, _, hx, horbit⟩ := h.exists_exp_eigenvector hne
  exact hx (hno z x horbit)

/-- Theorem 4.1. The generator may be unbounded. The only derivative needed
for the exclusion argument is the right derivative at zero of the chosen orbit. -/
theorem eq_bot_of_no_generator_eigenvector (h : IsContinuousSemigroupOn T V)
    (hno : ∀ (z : ℂ) (x : E),
      HasDerivWithinAt (fun t => T t x) (z • x) (Ici 0) 0 → x = 0) : V = ⊥ :=
  h.eq_bot_of_no_exp_eigenvector fun z x hx => hno z x (hasDerivWithinAt_zero_of_exp hx)

/-- The generator eigenvector belongs both to the invariant subspace and to the
domain of the ambient operator. -/
theorem exists_generator_eigenvector (h : IsContinuousSemigroupOn T V) (hne : V ≠ ⊥) :
    ∃ (z : ℂ) (x : (generator T).domain), (x : E) ∈ V ∧ (x : E) ≠ 0 ∧
      generator T x = z • (x : E) := by
  obtain ⟨z, x, hxV, hx, horbit⟩ := h.exists_exp_eigenvector hne
  obtain ⟨hd, hgen⟩ := generator_of_exp horbit
  exact ⟨z, ⟨x, hd⟩, hxV, hx, hgen⟩

/-- Exclusion stated directly for the partial linear operator on its actual domain. -/
theorem eq_bot_of_no_eigenvalue (h : IsContinuousSemigroupOn T V)
    (hno : ∀ (z : ℂ) (x : (generator T).domain),
      generator T x = z • (x : E) → (x : E) = 0) : V = ⊥ := by
  by_contra hne
  obtain ⟨z, x, _, hx, hgen⟩ := h.exists_generator_eigenvector hne
  exact hx (hno z x hgen)

end IsContinuousSemigroupOn

/-- The five-dimensional space required for instantaneous closure in Theorem 4.1
is impossible even before imposing independence of the five moments. -/
theorem IsContinuousSemigroup.no_five_dimensional_invariant (hT : IsContinuousSemigroup T)
    (hno : ∀ (z : ℂ) (x : (generator T).domain),
      generator T x = z • (x : E) → (x : E) = 0) :
    ¬ ∃ V : Submodule ℂ E, Module.finrank ℂ V = 5 ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V := by
  rintro ⟨V, hdim, hinv⟩
  have : FiniteDimensional ℂ V := .of_finrank_pos (by rw [hdim]; norm_num)
  have hbot := (hT.on_invariant hinv).eq_bot_of_no_eigenvalue hno
  rw [hbot, finrank_bot] at hdim
  norm_num at hdim

end ExactFluid.Semigroup
