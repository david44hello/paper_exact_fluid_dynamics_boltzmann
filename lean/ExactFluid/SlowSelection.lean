-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Adapted
public import ExactFluid.SlowGas

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

/-!
For a split H and adapted coordinates D, use
`H.adapted_representation_selects D horbits` to obtain the physical
inclusion together with selection. If that inclusion was chosen already,
use `H.adapted_selects D hi horbits` with its density identity hi.
The time maps are `(H.adaptedGroup D).S`, with generator D.A.

The only input about the first shell is FirstShellOrbits. Its flow is
definitionally L.T when the evolution is that of L : LinearData m.
The ambient orbit is used only on the nonnegative half-line.
-/

open MeasureTheory Spectrum Adapted SlowGas.Modes

/-- The one kinetic input, before imposing any spectral cutoff. -/
def FirstShellOrbits (m : Maxwell) (T : Flow) : Prop :=
  ∀ (c : ℂ) (ψ : Profile), Mode m (frequencyVector first) c ψ →
    ∃ x : Space, actual m x =ᵐ[volume] (fun z => phase z.1 * ψ z.2) ∧
      ∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (c * (t : ℂ)) • x

/-- Use the same input for a bounded realization, or for an evolution
whose irrelevant negative-time values have been normalized. -/
theorem FirstShellOrbits.of_agrees {m : Maxwell} {T U : Flow}
    (h : FirstShellOrbits m T) (he : ∀ t ≥ 0, ∀ x, U t x = T t x) :
    FirstShellOrbits m U := by
  intro c ψ hψ
  obtain ⟨x,hx,ht⟩ := h c ψ hψ
  exact ⟨x,hx,fun t h₀ => (he t h₀ x).trans (ht t h₀)⟩

theorem FirstShellOrbits.normalized {m : Maxwell} {T : Flow} (h : FirstShellOrbits m T) :
    FirstShellOrbits m (Raw.normalized T) :=
  h.of_agrees fun _ ht _ => by rw [Raw.agrees T ht]

/-- The right derivative at zero exhibits a root of order one. -/
theorem mem_slowSpace_of_exp {T : Flow} {γ : ℝ} {c : ℂ} {x : Space}
    (hc : -γ < c.re) (hx : ∀ t : ℝ, 0 ≤ t → T t x = Complex.exp (c * (t : ℂ)) • x) :
    x ∈ slowSpace T γ := by
  obtain ⟨hd,he⟩ := Semigroup.generator_of_exp hx
  exact Submodule.subset_span ⟨c,hc,1,hd,sub_eq_zero.mpr he⟩

/-- The sign of the phase giving the imaginary part is negative. -/
theorem realPart_neg_I_ae (x : Space) :
    ∀ᵐ p : Phase, realPart (-Complex.I • x) p = ((x p).im : ℂ) := by
  filter_upwards [realPart_ae (-Complex.I • x), Lp.coeFn_smul (-Complex.I) x] with p hr hx
  rw [hr,hx,Pi.smul_apply,smul_eq_mul]
  simp

private theorem parts_sum (x : Space) :
    realPart x + Complex.I • realPart (-Complex.I • x) = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (realPart x) (Complex.I • realPart (-Complex.I • x)),
    Lp.coeFn_smul Complex.I (realPart (-Complex.I • x)), realPart_ae x,
    realPart_neg_I_ae x] with p ha hi hr him
  rw [ha, Pi.add_apply, hi, Pi.smul_apply, hr, him, smul_eq_mul]
  apply Complex.ext <;> simp

private theorem parts_re {x y : Space} (hx : IsReal x) (hy : IsReal y) :
    realPart (x + Complex.I • y) = x := by
  rw [map_add, show realPart x = x from hx]
  suffices realPart (Complex.I • y) = 0 by rw [this, add_zero]
  conv_lhs => rw [← show realPart y = y from hy]
  apply Lp.ext
  filter_upwards [realPart_ae (Complex.I • realPart y), Lp.coeFn_smul Complex.I (realPart y),
    realPart_ae y] with p h hi hr
  simp [h,hi,hr]

namespace RealEstimates

variable {P : Evolution Space} {γ q a b : ℝ} {Q : Splitting P.S γ} {m : Maxwell}
variable (H : RealEstimates P Q m q a b)

include H in
/-- Project the two real summands and use that the projection fixes x. -/
theorem slow_parts {x : Space} (hx : x ∈ slowSpace (flow P.S) γ) :
    ∃ u v : realSlow P.S γ, (u : Space) + Complex.I • (v : Space) = x := by
  refine ⟨⟨_,H.real_proj _ (realPart_isReal x)⟩,
    ⟨_,H.real_proj _ (realPart_isReal (-Complex.I • x))⟩,?_⟩
  change Q.proj (realPart x) + Complex.I • Q.proj (realPart (-Complex.I • x)) = x
  rw [← map_smul, ← map_add, parts_sum, Q.fix x hx]

include H in
theorem realPart_mem {x : Space} (hx : x ∈ slowSpace (flow P.S) γ) :
    realPart x ∈ realSlow P.S γ := by
  obtain ⟨u,v,rfl⟩ := H.slow_parts hx
  rw [parts_re (mem_realSlow.mp u.property).2 (mem_realSlow.mp v.property).2]
  exact u.property

include H in
theorem realPart_forward {t : ℝ} (ht : 0 ≤ t) {x : Space}
    (hx : x ∈ slowSpace (flow P.S) γ) :
    P.S t (realPart x) = realPart (P.S t x) := by
  obtain ⟨u,v,rfl⟩ := H.slow_parts hx
  rw [parts_re (mem_realSlow.mp u.property).2 (mem_realSlow.mp v.property).2,
    map_add, map_smul, parts_re (mem_realSlow.mp (H.real_forward ht u)).2
      (mem_realSlow.mp (H.real_forward ht v)).2]

/-- Realification of the entire complex line. The parameters 1 and -I
give the real part and imaginary part respectively. -/
def modePlane {x : Space} (hx : x ∈ slowSpace (flow P.S) γ) :
    ℂ →L[ℝ] realSlow P.S γ :=
  (realPart.comp ((ContinuousLinearMap.toSpanSingleton ℂ x).restrictScalars ℝ)).codRestrict
    (realSlow P.S γ) fun z => H.realPart_mem (Submodule.smul_mem _ z hx)

theorem modePlane_apply {x : Space} (hx : x ∈ slowSpace (flow P.S) γ) (z : ℂ) :
    (H.modePlane hx z : Space) = realPart (z • x) := rfl

/-- First prove the action for positive times in the ambient space.
For a negative time t, apply the inverse group action to the formula
at -t with an already rescaled phase. -/
theorem modePlane_action {x : Space} (hx : x ∈ slowSpace (flow P.S) γ) {c : ℂ}
    (horbit : ∀ t : ℝ, 0 ≤ t → P.S t x = Complex.exp (c * (t : ℂ)) • x)
    (t : ℝ) (z : ℂ) :
    H.slowGroup.S t (H.modePlane hx z) =
      H.modePlane hx (Complex.exp (c * (t : ℂ)) * z) := by
  have pos (s : ℝ) (hs : 0 ≤ s) (w : ℂ) :
      H.restricted s (H.modePlane hx w) =
        H.modePlane hx (Complex.exp (c * (s : ℂ)) * w) := by
    apply Subtype.ext
    rw [H.restricted_forward hs, H.modePlane_apply, H.modePlane_apply,
      H.realPart_forward hs (Submodule.smul_mem _ w hx), map_smul, horbit s hs,
      smul_smul, mul_comm w]
  rcases le_total 0 t with ht | ht
  · exact pos t ht z
  have he := congrArg (H.restricted t)
    (pos (-t) (neg_nonneg.mpr ht) (Complex.exp (c * (t : ℂ)) * z))
  rw [← H.restricted_add, add_neg_cancel, H.restricted_zero, ← mul_assoc,
    ← Complex.exp_add, Complex.ofReal_neg, mul_neg, neg_add_cancel,
    Complex.exp_zero, one_mul] at he
  exact he.symm

/-- Transport selection through any change of real coordinates preserving
the physical embedding and intertwining the time maps. -/
theorem selects_of_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : realSlow P.S γ ≃L[ℝ] E) (i : E →L[ℝ] Gas) (S : ℝ → E →L[ℝ] E)
    (hi : ∀ y, density q (i (e y)) =ᵐ[volume] physical m y)
    (hS : ∀ t y, S t (e y) = e (H.slowGroup.S t y))
    (horbits : FirstShellOrbits m (flow P.S)) :
    Selects q m γ i S := by
  intro c ψ hψ hc
  obtain ⟨x,hx,ht⟩ := horbits c ψ hψ
  have hmem := mem_slowSpace_of_exp hc ht
  refine ⟨e.toContinuousLinearMap.comp (H.modePlane hmem), ?_, ?_⟩
  · intro z
    refine (hi (H.modePlane hmem z)).trans ?_
    rw [H.modePlane_apply]
    apply (physical_part m (z • x)).trans
    filter_upwards [actual_scale m z x, hx] with p hs hp
    rw [physical, hs, Pi.smul_apply, smul_eq_mul, hp, mul_assoc]
  · intro t z
    change S t (e (H.modePlane hmem z)) = e (H.modePlane hmem _)
    rw [hS, H.modePlane_action hmem ht]

/-- Selection for the original slow group and any physical inclusion
as in RealEstimates.identification. -/
theorem slowGroup_selects {i : realSlow P.S γ →L[ℝ] Gas}
    (hi : ∀ y, density q (i y) =ᵐ[volume] physical m y)
    (horbits : FirstShellOrbits m (flow P.S)) :
    Selects q m γ i H.slowGroup.S :=
  H.selects_of_change (ContinuousLinearEquiv.refl ℝ _) i H.slowGroup.S hi
    (fun _ _ => rfl) horbits

variable {γ₁ : ℝ} (D : AdaptedCoordinates Q γ₁)

/-- The ambient generator identifies the conjugated generator with
the very operator in the Lyapunov identity of D. -/
theorem adapted_generator_eq (y : realSlow P.S γ) :
    D.change (H.slowGroup.A (D.change.symm y)) = D.A y := by
  apply D.change.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply Subtype.ext
  obtain ⟨_,h₁⟩ := H.slowGroup_generator (D.change.symm y)
  obtain ⟨_,h₂⟩ := D.generator y
  exact h₁.symm.trans h₂

/-- Conjugate both halves of the actual slow group into the adapted
coordinates. Its generator is definitionally D.A. -/
def adaptedGroup : SlowGroup (realSlow P.S γ) where
  S t := D.change.toContinuousLinearMap.comp
    ((H.slowGroup.S t).comp D.change.symm.toContinuousLinearMap)
  A := D.A
  zero y := by
    change D.change (H.slowGroup.S 0 (D.change.symm y)) = y
    rw [H.slowGroup.zero, ContinuousLinearEquiv.apply_symm_apply]
  add s t y := by
    change D.change (H.slowGroup.S (s+t) (D.change.symm y)) =
      D.change (H.slowGroup.S s (D.change.symm (D.change (H.slowGroup.S t (D.change.symm y)))))
    rw [H.slowGroup.add, ContinuousLinearEquiv.symm_apply_apply]
  gen y := by
    rw [← H.adapted_generator_eq D y]
    exact D.change.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (H.slowGroup.gen (D.change.symm y))

theorem adaptedGroup_apply (t : ℝ) (x : realSlow P.S γ) :
    (H.adaptedGroup D).S t (D.change x) = D.change (H.slowGroup.S t x) := by
  change D.change (H.slowGroup.S t (D.change.symm (D.change x))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The exact inclusion from adapted_representation works for every
first-shell profile, with the same group for all profiles. -/
theorem adapted_selects {i : realSlow P.S γ →L[ℝ] Gas}
    (hi : ∀ y, density q (i y) =ᵐ[volume] physical m (D.change.symm y))
    (horbits : FirstShellOrbits m (flow P.S)) :
    Selects q m γ i (H.adaptedGroup D).S := by
  apply H.selects_of_change D.change i _ _ (H.adaptedGroup_apply D) horbits
  intro y
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hi (D.change y)

/-- Keep the embedding and all its identification and translation laws
from Adapted, and establish selection for that same embedding. -/
theorem adapted_representation_selects (horbits : FirstShellOrbits m (flow P.S)) :
    ∃ i : realSlow P.S γ →L[ℝ] Gas, Function.Injective i ∧
      (∀ y, density q (i y) =ᵐ[volume] physical m (D.change.symm y)) ∧
      representsSpace m (flow P.S) q γ i ∧
      (∀ u y, ExactFluid.shift u (i y) = i (D.T u y)) ∧
      Selects q m γ i (H.adaptedGroup D).S := by
  obtain ⟨i,hinj,hi,hrep,hshift⟩ := H.adapted_representation D
  exact ⟨i,hinj,hi,hrep,hshift,H.adapted_selects D hi horbits⟩

/-- On the full slow space, positive-time commutation in the ambient
space suffices even for negative times in the adapted group. -/
theorem adaptedGroup_commutes (hab : a < b) (hc : ShiftCommutes P.S)
    (u : Box) (t : ℝ) (y : realSlow P.S γ) :
    D.T u ((H.adaptedGroup D).S t y) = (H.adaptedGroup D).S t (D.T u y) := by
  have hT (x : realSlow P.S γ) :
      D.T u (D.change x) = D.change (H.slowShift hab hc u x) := by
    apply D.change.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [← D.translation, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨x,rfl⟩ := D.change.surjective y
  rw [H.adaptedGroup_apply, hT, hT, H.adaptedGroup_apply, H.slowShift_commutes]

/-- Simultaneous formulas for a single real plane. Spatial translation
acts by the positive phase, and the generator by multiplication by c. -/
theorem adapted_mode {i : realSlow P.S γ →L[ℝ] Gas}
    (hi : ∀ y, density q (i y) =ᵐ[volume] physical m (D.change.symm y))
    (horbits : FirstShellOrbits m (flow P.S)) {c : ℂ} {ψ : Profile}
    (hψ : Mode m (frequencyVector first) c ψ) (hc : -γ < c.re) :
    ∃ J : ℂ →L[ℝ] realSlow P.S γ, Displays q i J ψ ∧ Function.Injective J ∧
      (∀ t : ℝ, ∀ z : ℂ, (H.adaptedGroup D).S t (J z) =
        J (Complex.exp (c * (t : ℂ)) * z)) ∧
      (∀ z : ℂ, D.A (J z) = J (c * z)) ∧
      ∀ u : Box, ∀ z : ℂ, D.T u (J z) = J (phase u * z) := by
  obtain ⟨J,hJ,ht⟩ := H.adapted_selects D hi horbits c ψ hψ hc
  refine ⟨J,hJ,hJ.injective hψ.2.1,ht,?_,?_⟩
  · intro z
    have hd : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) * z) (c * z) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul c).cexp.mul_const z)
    have h := (H.adaptedGroup D).gen (J z)
    simp_rw [ht] at h
    exact h.unique (J.hasFDerivAt.comp_hasDerivAt 0 hd)
  · obtain ⟨j,hinj,hj,_,hshift⟩ := H.adapted_representation D
    have he : i = j := ContinuousLinearMap.ext fun y =>
      SlowGas.density_ext q ((hi y).trans (hj y).symm)
    subst j
    intro u z
    apply hinj
    rw [← hshift, hJ.shifted]

end RealEstimates

/-- In the concrete construction from LinearData, this is exactly the
conjugation of H.slowGroup by the integrated backward-orbit norm. -/
theorem LinearData.adapted_selects {m : Maxwell} (L : LinearData m)
    {γ q a b γ₁ : ℝ} {Q : Splitting L.evolution.S γ}
    (H : RealEstimates L.evolution Q m q a b) (hab : a < b) (ha : a < γ₁)
    (horbits : FirstShellOrbits m L.T) :
    letI := H.finite
    let D := H.adapted hab L.shift_commutes ha
    let S := fun t => H.slowGroup.conjugate (H.growth ha) (H.slowGroup.S t)
    ∃ i : realSlow L.evolution.S γ →L[ℝ] Gas, Function.Injective i ∧
      (∀ y, density q (i y) =ᵐ[volume] physical m (D.change.symm y)) ∧
      representsSpace m L.T q γ i ∧
      (∀ u y, ExactFluid.shift u (i y) = i (D.T u y)) ∧
      (∀ u t y, D.T u (S t y) = S t (D.T u y)) ∧
      Selects q m γ i S := by
  intro D S
  obtain ⟨i,hinj,hi,hrep,hshift,hsel⟩ := H.adapted_representation_selects D horbits
  exact ⟨i,hinj,hi,hrep,hshift,H.adaptedGroup_commutes D hab L.shift_commutes,hsel⟩

end ExactFluid.SpectralSplit
end
