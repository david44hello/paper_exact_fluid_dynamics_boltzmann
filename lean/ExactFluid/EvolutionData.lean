-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PhysicalRecovery
public import ExactFluid.Adapted
public import ExactFluid.LinearLift

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Spectrum SpectralSplit

variable {m : Maxwell} {T : Flow} {A B C : ℝ}

/-- One and the same evolution for the Fourier calculation, the adapted
norm and both parts of the source estimates. The continuation to t < 0
has no bearing on the spectrum. -/
def data (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) : LinearData m where
  T := Raw.normalized T
  linear := Raw.linear hT
  negative := by
    intro t ht x
    rw [Raw.normalized,max_eq_left ht.le]
    exact hT.1.zero x
  ν := minRate m
  νpos := minRate_pos m
  freq := collisionRate m.value
  lower := minRate_le m
  U := Free.flow (rate m)
  freeCont := Free.flow_continuous _
  flight := Free.flow_ae _
  K := Raw.collisionMap G
  realK := G.real_kernel (fun _ _ => rfl) (Raw.collisionMap_acts G)
  d := G.weighted.choose
  dnn := G.weighted.choose_spec.1
  weighted := ⟨_,Raw.collisionMap_acts G,G.weighted.choose_spec.2⟩
  duhamel := characteristic_formula (Raw.linear hT) hg G

theorem free_zero (P : LinearData m) (f : Space) : P.U 0 f = f := by
  simpa [P.linear.1.zero] using (P.duhamel 0 le_rfl f).symm

theorem restore_derivative (P : LinearData m) (x y : Space)
    (h : Tendsto (fun t : ℝ => t⁻¹ • (P.U t x - x)) (𝓝[>] 0) (𝓝 y)) :
    HasDerivWithinAt (fun t => P.T t x) (y + P.K x) (Ici 0) 0 := by
  apply (ExactFluid.Semigroup.hasDerivWithinAt_iff_generator (T:=P.T) (x:=x) (y:=y+P.K x)).mpr
  have hd := (ExactFluid.Semigroup.tendsto_quotient_iff_generator (y:=y+P.K x)
    (P.linear.1.zero x)).mp
  apply hd
  exact LinearLift.restore P.U P.K P.freeCont (free_zero P) _ (P.strong x) x y
    (P.linear.1.zero x) (fun t ht => P.duhamel t ht.le x) h

end ModeEnergy

end ExactFluid
end
