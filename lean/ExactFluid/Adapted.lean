-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.AdaptedOrbit
public import ExactFluid.AdaptedShift

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

/-!
# Theorem 2.1, adapted coordinates on the real slow space

For an existing split `H : RealEstimates P Q m q a b`, use
`D := H.adapted hab hc ha` with `hab : a < b`, `hc : ShiftCommutes P.S` and
`ha : a < γ₁`. Then `D.lower` is the bound for the cutoff, `D.T` gives the
spatial isometries, and `H.adapted_representation D` gives the corresponding
embedding into Gas. For kinetic linear data see `LinearData.exists_adapted`.

The general Hilbert space construction is in `AdaptedOrbit` and the kinetic
commutation proof is in `AdaptedShift`.
-/

open Adapted Spectrum Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

/-- The coordinates used for the cutoff. The input to `change` is in the
original Gaussian space. Both `A` and `T` act in the new coordinates. -/
structure AdaptedCoordinates {S : CFlow} {γ : ℝ} (Q : Splitting S γ) (γ₁ : ℝ) where
  change : realSlow S γ ≃L[ℝ] realSlow S γ
  A : realSlow S γ →L[ℝ] realSlow S γ
  T : Box → realSlow S γ →ₗᵢ[ℝ] realSlow S γ
  norm_sq : ∀ x, ‖change x‖^2 = ∫ t in Ioi 0, exp (-2*γ₁*t) * ‖Q.backward t x‖^2
  generator : ∀ y, ∃ hx : (change.symm y : Space) ∈ (Semigroup.generator (flow S)).domain,
    Semigroup.generator (flow S) ⟨change.symm y,hx⟩ = (change.symm (A y) : Space)
  translation : ∀ u y, ambientShift u (change.symm y) = (change.symm (T u y) : Space)
  lyapunov : ∀ y, 2 * (⟪A y, y⟫ + γ₁ * ‖y‖^2) = ‖change.symm y‖^2
  lower : ∀ y, -γ₁ * ‖y‖^2 ≤ ⟪A y, y⟫

namespace RealEstimates

variable {P : Evolution Space} {γ q a b : ℝ} {Q : Splitting P.S γ} {m : Maxwell}
variable (H : RealEstimates P Q m q a b)

include H in
/-- The backward map preserves real slow vectors. It is injective and
therefore onto, so positive time also preserves these vectors. -/
theorem real_forward {t : ℝ} (ht : 0 ≤ t) (x : realSlow P.S γ) :
    P.S t x ∈ realSlow P.S γ := by
  have := H.finite
  let B : Module.End ℝ (realSlow P.S γ) :=
    ((Q.backward t).restrictScalars ℝ).toLinearMap.restrict (H.real_back t ht)
  have hB (y : realSlow P.S γ) : P.S t (B y) = y :=
    (Q.backward_spec P.law ht (mem_realSlow.mp y.property).1).2.1
  have hinj : Function.Injective B := by
    intro u v huv
    apply Subtype.ext
    rw [← hB u, ← hB v, huv]
  obtain ⟨y,rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) x
  rw [hB]
  exact y.property

/-- Both halves of the actual slow flow on the Gaussian space. -/
def restricted (t : ℝ) : realSlow P.S γ →L[ℝ] realSlow P.S γ :=
  if ht : 0 ≤ t then
    (((P.S t).restrictScalars ℝ).comp (realSlow P.S γ).subtypeL).codRestrict
      (realSlow P.S γ) (H.real_forward ht)
  else
    (((Q.backward (-t)).restrictScalars ℝ).comp (realSlow P.S γ).subtypeL).codRestrict
      (realSlow P.S γ) (fun x => H.real_back _ (neg_nonneg.mpr (le_of_not_ge ht)) _ x.property)

theorem restricted_forward {t : ℝ} (ht : 0 ≤ t) (x : realSlow P.S γ) :
    (H.restricted t x : Space) = P.S t x := by
  rw [restricted, dite_eq_left ht]
  rfl

theorem restricted_backward {t : ℝ} (ht : 0 ≤ t) (x : realSlow P.S γ) :
    (H.restricted (-t) x : Space) = Q.backward t x := by
  rcases ht.eq_or_lt with he | he
  · subst t
    rw [neg_zero, H.restricted_forward le_rfl]
    have hz : ∀ y, P.S 0 y = y := P.law.zero
    have hb := (Q.backward_spec P.law le_rfl (mem_realSlow.mp x.property).1).2.1
    rw [hz] at hb
    rw [hz, hb]
  rw [restricted, dite_eq_right (not_le.mpr (neg_lt_zero.mpr he))]
  change Q.backward (- -t) x = _
  rw [neg_neg]

theorem restricted_zero (x : realSlow P.S γ) : H.restricted 0 x = x :=
  Subtype.ext ((H.restricted_forward le_rfl x).trans (P.law.zero _))

private theorem shift {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ r+t) (x : realSlow P.S γ) :
    P.S r (H.restricted t x) = P.S (r+t) x := by
  rcases le_total 0 t with hu | hu
  · rw [H.restricted_forward hu]
    exact (P.law.add r t hr hu x).symm
  have hb : P.S (-t) (H.restricted t x) = x := by
    have he := H.restricted_backward (neg_nonneg.mpr hu) x
    rw [neg_neg] at he
    rw [he]
    exact (Q.backward_spec P.law (neg_nonneg.mpr hu) (mem_realSlow.mp x.property).1).2.1
  have he : P.S (r+t + -t) (H.restricted t x) =
      P.S (r+t) (P.S (-t) (H.restricted t x)) :=
    P.law.add _ _ ht (neg_nonneg.mpr hu) _
  rwa [add_neg_cancel_right, hb] at he

theorem restricted_add (s t : ℝ) (x : realSlow P.S γ) :
    H.restricted (s+t) x = H.restricted s (H.restricted t x) := by
  let r := |s| + |t|
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ r+s := by unfold r; linarith [neg_le_abs s, abs_nonneg t]
  have ht : 0 ≤ r+s+t := by unfold r; linarith [neg_le_abs s, neg_le_abs t]
  have hinj : Function.Injective (fun y : realSlow P.S γ => P.S r y) := by
    intro y z hyz
    dsimp only at hyz
    apply Subtype.ext
    rw [← (Q.backward_spec P.law hr (mem_realSlow.mp y.property).1).2.2,
      ← (Q.backward_spec P.law hr (mem_realSlow.mp z.property).1).2.2, hyz]
  apply hinj
  dsimp only
  rw [H.shift hr (by rwa [← add_assoc]), H.shift hr hs, H.shift hs ht, ← add_assoc r s t]

/-- Differentiate at time one inside the complex slow space and move
back by one unit. This gives a two-sided derivative at zero, even though
the ambient generator is defined by a right derivative. -/
theorem exists_generator :
    ∃ A : realSlow P.S γ →L[ℝ] realSlow P.S γ,
      ∀ x, HasDerivAt (fun t => H.restricted t x) (A x) 0 := by
  have := H.finite
  have := Q.finite
  have hS : Semigroup.IsContinuousSemigroupOn (flow P.S) (slowSpace (flow P.S) γ) :=
    P.law.on_invariant (fun _ ht _ hx => Q.invariant ht hx)
  obtain ⟨A,hA⟩ := hS.exists_generator
  let j : realSlow P.S γ →ₗ[ℝ] slowSpace (flow P.S) γ :=
    { toFun := fun x => ⟨x,(mem_realSlow.mp x.property).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let D := (P.S 1).toLinearMap.comp ((slowSpace (flow P.S) γ).subtype.comp A)
  let B := (H.restricted (-1)).comp (realSlow P.S γ).orthogonalProjectionOnto
  refine ⟨B.comp ((D.restrictScalars ℝ).comp j).toContinuousLinearMap, fun x => ?_⟩
  have hd : HasDerivAt (fun t => P.S t x) (D (j x)) 1 :=
    (hA (j x) 1 zero_le_one).hasDerivAt (Ici_mem_nhds zero_lt_one)
  have ht : HasDerivAt (fun t => P.S (1+t) x) (D (j x)) 0 :=
    HasDerivAt.comp_const_add (f := fun t => P.S t x) (1:ℝ) 0 (by simpa using hd)
  apply (B.hasFDerivAt.comp_hasDerivAt 0 ht).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t h
  change H.restricted t x = H.restricted (-1)
    ((realSlow P.S γ).orthogonalProjectionOnto (P.S (1+t) x))
  rw [← H.restricted_forward (by linarith : 0 ≤ 1+t),
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, ← H.restricted_add,
    neg_add_cancel_left]

def slowGroup : SlowGroup (realSlow P.S γ) where
  S := H.restricted
  A := H.exists_generator.choose
  zero := H.restricted_zero
  add := H.restricted_add
  gen := H.exists_generator.choose_spec

/-- The generator of the real group is the actual ambient generator
on its domain, with the values included into the Gaussian space. -/
theorem slowGroup_generator (x : realSlow P.S γ) :
    ∃ hx : (x : Space) ∈ (Semigroup.generator (flow P.S)).domain,
      Semigroup.generator (flow P.S) ⟨x,hx⟩ = (H.slowGroup.A x : Space) := by
  rw [← Semigroup.hasDerivWithinAt_iff_generator]
  have hd := (realSlow P.S γ).subtypeL.hasFDerivAt.comp_hasDerivAt 0 (H.slowGroup.gen x)
  exact hd.hasDerivWithinAt.congr_of_mem (fun _ ht => (H.restricted_forward ht x).symm)
    (show (0:ℝ) ∈ Ici 0 from le_rfl)

theorem growth {γ₁ : ℝ} (ha : a < γ₁) : H.slowGroup.Growth γ₁ := by
  obtain ⟨C,_,hC⟩ := H.backward
  refine ⟨a,C,ha, fun t ht x => ?_⟩
  change ‖(H.restricted (-t) x : Space)‖ ≤ C * exp (a*t) * ‖(x : Space)‖
  rw [H.restricted_backward ht]
  exact hC t ht x

variable (hab : a < b) (hc : ShiftCommutes P.S)

/-- Restrict the ambient translation, using the spectral gap to preserve
the slow subspace and reality to preserve its real part. -/
def slowShift (H : RealEstimates P Q m q a b) (hab : a < b) (hc : ShiftCommutes P.S)
    (u : Box) : realSlow P.S γ →L[ℝ] realSlow P.S γ :=
  ((ambientShift u).toContinuousLinearMap.comp (realSlow P.S γ).subtypeL).codRestrict
    (realSlow P.S γ) fun x => mem_realSlow.mpr
      ⟨H.toEstimates.preserve_slow hab (ambientShift u).toContinuousLinearMap (hc u)
        (mem_realSlow.mp x.property).1, ambientShift_real u (mem_realSlow.mp x.property).2⟩

theorem slowShift_norm (u : Box) (x : realSlow P.S γ) :
    ‖H.slowShift hab hc u x‖ = ‖x‖ := (ambientShift u).norm_map x

theorem slowShift_commutes (u : Box) (t : ℝ) (x : realSlow P.S γ) :
    H.slowShift hab hc u (H.slowGroup.S t x) = H.slowGroup.S t (H.slowShift hab hc u x) := by
  let T := H.slowShift hab hc u
  have hf (r : ℝ) (hr : 0 ≤ r) (y : realSlow P.S γ) :
      T (H.restricted r y) = H.restricted r (T y) := by
    apply Subtype.ext
    change ambientShift u (H.restricted r y) = (H.restricted r (T y) : Space)
    rw [H.restricted_forward hr, H.restricted_forward hr]
    exact hc u r hr y
  rcases le_total 0 t with ht | ht
  · exact hf t ht x
  have he := congrArg (H.restricted t) (hf (-t) (neg_nonneg.mpr ht) (H.restricted t x))
  rw [← H.restricted_add, ← H.restricted_add, neg_add_cancel, add_neg_cancel,
    H.restricted_zero, H.restricted_zero] at he
  exact he.symm

/-- Theorem 2.1, equation (adapted), for the actual spectral split. Use
any intermediate rate between a and γ. Commutation is needed only for
positive time and is automatic for `LinearData.evolution`. -/
def adapted (H : RealEstimates P Q m q a b) (hab : a < b) (hc : ShiftCommutes P.S)
    {γ₁ : ℝ} (ha : a < γ₁) : AdaptedCoordinates Q γ₁ := by
  letI := H.finite
  let G := H.slowGroup
  have h : G.Growth γ₁ := H.growth ha
  let T := H.slowShift hab hc
  have hi (u : Box) := G.conjugate_isometry h (T u) (H.slowShift_norm hab hc u)
    (H.slowShift_commutes hab hc u)
  refine {
    change := G.change h
    A := G.conjugate h G.A
    T := fun u => {
      toLinearMap := (G.conjugate h (T u)).toLinearMap
      norm_map' := fun y => (hi u).norm_map_of_map_zero (map_zero _) y }
    norm_sq := ?_
    generator := ?_
    translation := ?_
    lyapunov := ?_
    lower := G.adapted h }
  · intro x
    rw [G.change_norm_sq]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change exp (-2*γ₁*t) * ‖(H.restricted (-t) x : Space)‖^2 = _
    rw [H.restricted_backward (le_of_lt ht)]
  · intro y
    change ∃ hx, Semigroup.generator (flow P.S) ⟨((G.change h).symm y : Space),hx⟩ =
      ((G.change h).symm (G.conjugate h G.A y) : Space)
    obtain ⟨x,rfl⟩ := (G.change h).surjective y
    simp only [G.conjugate_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact H.slowGroup_generator x
  · intro u y
    change ambientShift u ((G.change h).symm y) =
      ((G.change h).symm (G.conjugate h (T u) y) : Space)
    obtain ⟨x,rfl⟩ := (G.change h).surjective y
    rw [G.conjugate_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  · intro y
    obtain ⟨x,rfl⟩ := (G.change h).surjective y
    rw [G.conjugate_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact G.lyapunov h x

include H in
/-- Use the original physical inclusion after undoing the coordinate change.
This preserves the exact physical slow space and intertwines its translations. -/
theorem adapted_representation {γ₁ : ℝ} (D : AdaptedCoordinates Q γ₁) :
    ∃ i : realSlow P.S γ →L[ℝ] Gas, Function.Injective i ∧
      (∀ y, density q (i y) =ᵐ[volume] physical m (D.change.symm y)) ∧
      representsSpace m (flow P.S) q γ i ∧
      ∀ u y, ExactFluid.shift u (i y) = i (D.T u y) := by
  obtain ⟨j,hj,hphys,hspan⟩ := H.identification
  let i := j.comp D.change.symm.toContinuousLinearMap
  have hi (y) : density q (i y) =ᵐ[volume] physical m (D.change.symm y) := hphys _
  refine ⟨i,hj.comp D.change.symm.injective,hi,⟨fun y => hspan.1 _,?_⟩,?_⟩
  · intro f hf
    obtain ⟨x,hx⟩ := hspan.2 f hf
    refine ⟨D.change x,?_⟩
    change density q (j (D.change.symm (D.change x))) =ᵐ[volume] f
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  · intro u y
    apply Lp.ext
    have hy := hi (D.T u y)
    rw [← D.translation] at hy
    filter_upwards [Lp.coeFn_compMeasurePreserving (i y) (origin_preserves u),
      (origin_preserves u).quasiMeasurePreserving.ae (hi y),
      ambientShift_ae u (D.change.symm y), hy] with z hs hx hshift hz
    apply hs.trans
    apply (div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp
    change density q (i y) (origin u z) = density q (i (D.T u y)) z
    rw [hx,hz,physical,physical,actual,actual,hshift]
    rfl

end RealEstimates

/-- Obtain the adapted Euclidean coordinates from the kinetic linear data
and the same spectral inputs used in `linear_split`. The rate γ₁ can be
chosen anywhere strictly between the backward estimate and the cutoff. -/
theorem LinearData.exists_adapted {m : Maxwell} (P : LinearData m)
    (hk : Flights.GradCutoffs P.K) (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < P.ν) (hc : cut P.T bar γ) :
    ∃ (Q : Splitting P.evolution.S γ) (a b : ℝ), 0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧
      RealEstimates P.evolution Q m q a b ∧
      ∀ γ₁ : ℝ, a < γ₁ → Nonempty (AdaptedCoordinates Q γ₁) := by
  obtain ⟨_,Q,a,b,ha,hag,hgb,hb,H⟩ := linear_split P hk riesz hq hbar hc
  exact ⟨Q,a,b,ha,hag,hgb,hb,H, fun _ h₁ =>
    ⟨H.adapted (hag.trans hgb) P.shift_commutes h₁⟩⟩

end ExactFluid.SpectralSplit
end
