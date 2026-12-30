-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralExistenceKernel
public import ExactFluid.SpectralExistenceCharacteristics
public import ExactFluid.SpectralExistenceSeries

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralExistence
open MeasureTheory Set Filter Topology Real Spectrum SpectralSplit
open scoped ENNReal NNReal RealInnerProductSpace
/-! # The physical linearized Boltzmann semigroup on the torus
Existence, uniqueness and spatial covariance in Spectrum.Space.

* `physical_wellposed` uses positive coefficients and the static velocity
  identity `Physical.GradFormula`. The Schur bounds follow from the normalized rows.
* `physicalFlow_linear` uses the operator `Raw.collisionMap G` from the spectral
  splitting argument when the full `Flights.Grad` estimates are already available.

`Perturbation.identity` sums the Dyson series for damped free transport.
`of_duhamel` chooses a jointly measurable representative of the source, then
integrates it along each characteristic. The fixed-time L² identity follows
from `integral_ae`. The single exceptional set for all terminal times comes
from `lines` and `trace_gain`, followed by the scalar integrating factor.
-/

variable {m : Maxwell} {A B C : ℝ} {T U : Flow} {K : Space →L[ℂ] Space}

/-- Spatial translation uses the same sign as ExactFluid.origin on the torus. -/
def translation (a : Box) : Space →L[ℂ] Space :=
  (Lp.compMeasurePreservingₗᵢ ℂ (origin a) (origin_preserves a)).toContinuousLinearMap

theorem translation_ae (a : Box) (x : Space) :
    ∀ᵐ z : Phase, translation a x z = x (origin a z) :=
  Lp.coeFn_compMeasurePreserving x (origin_preserves a)

theorem translation_kernel {k : Velocity → Velocity → ℂ} (h : Flights.Acts K k)
    (a : Box) (x : Space) : translation a (K x) = K (translation a x) := by
  apply Lp.ext
  filter_upwards [translation_ae a (K x), (origin_preserves a).quasiMeasurePreserving.ae (h x),
    h (translation a x), Flights.slices (translation_ae a x)] with z hz he hk hs
  rw [hz,he,hk]
  apply integral_congr_ae
  filter_upwards [hs] with w hw
  rw [hw]
  rfl

theorem translation_free (r : Free.Rate) (a : Box) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    translation a (Free.flow r t x) = Free.flow r t (translation a x) := by
  apply Lp.ext
  filter_upwards [translation_ae a (Free.flow r t x),
    (origin_preserves a).quasiMeasurePreserving.ae (Free.flow_ae r t ht x),
    Free.flow_ae r t ht (translation a x),
    (Flights.shear t).quasiMeasurePreserving.ae (translation_ae a x)] with z hz he hu hx
  rw [hz,he,hu,hx]
  have h : Flights.move (a+z.1) t z.2 = a + Flights.move z.1 t z.2 := by
    funext i
    simp [Flights.move,Flights.fold,add_assoc]
  simp only [origin,h]

theorem unique_of_duhamel
    (h : ExactFluid.Semigroup.IsContinuousSemigroup T) (h' : ExactFluid.Semigroup.IsContinuousSemigroup U)
    (ht : ModeEnergy.Duhamel m T K) (hu : ModeEnergy.Duhamel m U K) {t : ℝ} (ht₀ : 0 ≤ t) :
    T t = U t := by
  apply LinearMap.ext
  intro x
  exact Perturbation.unique (ModeEnergy.rate m) K (x:=x)
    (f:=fun s => T s x) (g:=fun s => U s x)
    ⟨h.continuous x,fun s hs => ht s hs x⟩ ⟨h'.continuous x,fun s hs => hu s hs x⟩ ht₀

theorem commute_of_duhamel {k : Velocity → Velocity → ℂ} (hK : Flights.Acts K k)
    (hc : ExactFluid.Semigroup.IsContinuousSemigroup T) (hd : ModeEnergy.Duhamel m T K)
    (a : Box) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    translation a (T t x) = T t (translation a x) := by
  let r := ModeEnergy.rate m
  have h : Perturbation.Solves r K (translation a x) (fun s => translation a (T s x)) := by
    refine ⟨(translation a).continuous.comp_continuousOn (hc.continuous x),fun s hs => ?_⟩
    rw [hd s hs,map_add,translation_free _ a hs,
      ← (translation a).intervalIntegral_comp_comm
        (Perturbation.integrable r K (hc.continuous x) le_rfl hs s)]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro u hu
    dsimp only
    rw [translation_free r a (sub_nonneg.mpr hu.2),translation_kernel hK]
  exact Perturbation.unique r K h (g:=fun s => T s (translation a x))
    ⟨hc.continuous _,fun s hs => hd s hs _⟩ ht

/-- A concrete choice of flow, extended by the identity at negative times. -/
def physicalFlow (G : Flights.Grad (Physical.kernel m A B) C) : Flow :=
  Perturbation.evolution (ModeEnergy.rate m) (Raw.collisionMap G)

theorem physicalFlow_linear (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) :
    linearFlow m (physicalFlow G) :=
  of_duhamel (K:=Raw.collisionMap G)
    (Duhamel.of_velocity (Raw.collisionMap_acts G)
      (velocity_of_real G (fun _ _ => rfl) (ModeEnergy.real_velocity hg)))
    (Perturbation.semigroup _ _) (Perturbation.identity _ _)

theorem exists_linearFlow (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) :
    ∃ S : Flow, linearFlow m S :=
  ⟨physicalFlow G,physicalFlow_linear hg G⟩

/-- Negative times are unconstrained by Spectrum.linearFlow. -/
theorem linearFlow_unique (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (hT : linearFlow m T) (hU : linearFlow m U) {t : ℝ} (ht : 0 ≤ t) : T t = U t :=
  unique_of_duhamel hT.1 hU.1 (ModeEnergy.characteristic_formula hT hg G)
    (ModeEnergy.characteristic_formula hU hg G) ht

theorem translation_commutes (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (hT : linearFlow m T) (a : Box) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    translation a (T t x) = T t (translation a x) :=
  commute_of_duhamel (Raw.collisionMap_acts G) hT.1
    (ModeEnergy.characteristic_formula hT hg G) a ht x

theorem physicalFlow_negative (G : Flights.Grad (Physical.kernel m A B) C)
    {t : ℝ} (ht : t ≤ 0) (x : Space) : physicalFlow G t x = x :=
  Perturbation.negative (ModeEnergy.rate m) (Raw.collisionMap G) ht x

theorem physicalFlow_translation (G : Flights.Grad (Physical.kernel m A B) C)
    (a : Box) (t : ℝ) (x : Space) :
    translation a (physicalFlow G t x) = physicalFlow G t (translation a x) := by
  rcases le_total 0 t with ht|ht
  · exact commute_of_duhamel (m:=m) (T:=physicalFlow G) (Raw.collisionMap_acts G)
      (Perturbation.semigroup _ _) (Perturbation.identity _ _) a ht x
  · rw [physicalFlow_negative G ht,physicalFlow_negative G ht]

/-- For positive Grad coefficients, the classical static formula is the
only input. The constructed semigroup is bounded at each time, uniquely
determined on the half line and commutes with every spatial translation. -/
theorem physical_wellposed (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B) :
    ∃ S : Flow, linearFlow m S ∧
      (∀ t, Continuous (S t)) ∧
      (∀ t ≤ (0:ℝ), ∀ x, S t x = x) ∧
      (∀ V : Flow, linearFlow m V → ∀ t ≥ (0:ℝ), V t = S t) ∧
      ∀ a : Box, ∀ t : ℝ, ∀ x : Space, translation a (S t x) = S t (translation a x) := by
  obtain ⟨K,hact,hK⟩ := physical_kernel hA hB hg
  let r := ModeEnergy.rate m
  let S := Perturbation.evolution r K
  have hd : ModeEnergy.Duhamel m S K := Perturbation.identity r K
  have hc := Perturbation.semigroup r K
  refine ⟨S,of_duhamel hK hc hd,Perturbation.bounded r K,
    fun _ ht => Perturbation.negative r K ht,?_,?_⟩
  · intro V hV t ht
    exact unique_of_duhamel hV.1 hc (Duhamel.identity hK hV) hd ht
  · intro a t x
    rcases le_total 0 t with ht|ht
    · exact commute_of_duhamel hact hc hd a ht x
    · unfold S
      rw [Perturbation.negative r K ht,Perturbation.negative r K ht]

theorem exists_of_gradFormula (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B) :
    ∃ S : Flow, linearFlow m S := by
  obtain ⟨S,hS,_⟩ := physical_wellposed hA hB hg
  exact ⟨S,hS⟩

theorem unique_of_gradFormula (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (hT : linearFlow m T) (hU : linearFlow m U) {t : ℝ} (ht : 0 ≤ t) : T t = U t := by
  obtain ⟨_,_,_,_,hu,_⟩ := physical_wellposed hA hB hg
  exact (hu T hT t ht).trans (hu U hU t ht).symm

theorem commute_of_gradFormula (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (hT : linearFlow m T) (a : Box) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    translation a (T t x) = T t (translation a x) := by
  obtain ⟨_,_,_,_,hu,hc⟩ := physical_wellposed hA hB hg
  rw [hu T hT t ht]
  exact hc a t x

end ExactFluid.SpectralExistence
end
