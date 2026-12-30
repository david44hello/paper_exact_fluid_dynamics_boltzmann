-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PropositionFluid
public import ExactFluid.RawBranch

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Spectrum SpectralSplit SlowGas.Modes

/-- The full Fourier transform is separating on the Gaussian Hilbert
space. Countability allows one exceptional null set for every mode. -/
theorem separating (x : Space) (h : ∀ k J, Slice k J → J x = 0) : x = 0 := by
  have hi : Integrable (fun z : Velocity × Box => ‖x z.swap‖^2)
      ((volume : Measure Velocity).prod volume) := (sq_integrable x).swap
  have ht : ∀ᵐ v : Velocity, ∀ k : Wave, (∫ a, character k a * x (a,v)) = 0 := by
    apply ae_all_iff.mpr
    intro k
    obtain ⟨J,hJ⟩ := slices k
    have he := hJ x
    rw [h k J hJ] at he
    filter_upwards [he,Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv hz
    exact hv.symm.trans hz
  have hp : ∀ᵐ v : Velocity, ∀ᵐ a : Box, x (a,v) = 0 := by
    filter_upwards [ht,hi.prod_right_ae] with v hv hs
    have hm := (Lp.stronglyMeasurable x).measurable.comp (measurable_prodMk_right (y:=v))
    exact torus_unique (fun a => x (a,v))
      ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hs) hv
  have hm : MeasurableSet {z : Velocity × Box | x z.swap = 0} :=
    measurableSet_eq_fun ((Lp.stronglyMeasurable x).measurable.comp measurable_swap) measurable_const
  have hx := (Measure.ae_prod_iff_ae_ae (p:=fun z => x z.swap = 0) hm).mpr hp
  apply Lp.ext
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hx,
    Lp.coeFn_zero ℂ 2 (volume : Measure Phase)] with z hz hz'
  exact hz.trans hz'.symm

theorem fourier_eigen {m : Maxwell} {T : Flow} {A B C : ℝ}
    (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    {z : ℂ} (h : eigen T z) : Eigenvalue m z := by
  obtain ⟨x,hx,he⟩ := h
  have hu : ∃ k J, Slice k J ∧ J x.val ≠ 0 := by
    by_contra! hh
    exact hx (separating x.val hh)
  obtain ⟨k,J,hJ,hne⟩ := hu
  have hv := (hJ.equation hT hA hB hg (Raw.collisionMap_acts G)
    (characteristic_formula hT hg G) x).1
  rw [he,map_smul] at hv
  exact (eigenvalue_iff _ _).mpr ⟨k,Branches.to_profile hA hB hg hne hv⟩

end ModeEnergy

end ExactFluid
end
