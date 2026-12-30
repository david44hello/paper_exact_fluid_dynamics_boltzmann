-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.SplitBridge
public import ExactFluid.TorusSpectrum
public import ExactFluid.SlowSelection

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SplitBridge
open SpectralSplit Spectrum ModeEnergy MemoryPDE

variable {m : Maxwell} {T : Spectrum.Flow} {A B C q γ : ℝ}

theorem physical_K (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) :
    Kinetic.CollisionAction (ModeEnergy.data hT hg G) := by
  intro x
  let P := ModeEnergy.data hT hg G
  have h : ∀ᵐ z : Phase, realDensity m x z = Complex.reCLM (actual m (up x) z) := by
    filter_upwards [up_ae x] with z hz
    simp [realDensity,SplitProjection.rootM,actual,hz]
  have he := SpectralSplit.Duhamel.of_velocity (Raw.collisionMap_acts G)
    (velocity_of_real G (fun _ _ => rfl) (real_velocity hg)) (up x) Complex.reCLM _
      (realDensity_meas m x) h
  filter_upwards [actual_down m (P.K (up x)),he] with z hz hz'
  exact hz.trans hz'.symm

theorem margin_pos (g : GainLarge q m) : 0 < margin g := half_pos (lt_min (by norm_num) g.pos)
theorem margin_lt (g : GainLarge q m) : margin g < 1/4 :=
  lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by norm_num)

theorem ceiling_pos (g : GainLarge q m) : 0 < ceilingRate g :=
  mul_pos (margin_pos g) (minRate_pos m)

theorem ceiling_lt (g : GainLarge q m) : ceilingRate g < minRate m :=
  mul_lt_of_lt_one_left (minRate_pos m) ((margin_lt g).trans (by norm_num))

theorem ceiling_bound (g : GainLarge q m) (v : Velocity) :
    ceilingRate g ≤ margin g * nu m v :=
  mul_le_mul_of_nonneg_left (minRate_le m v) (margin_pos g).le

/-- Lemma 2.3. Projection on uncut source terms, propagation, real
identification and gap estimates all refer to the same flow and split. -/
theorem physical_split (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) (riesz : RieszTheorem)
    (R : R1 q) (g : GainLarge q m) (hc : cut T (ceilingRate g) γ) :
    ∃ a b, 0 < a ∧ a < γ ∧ γ < b ∧ b < ceilingRate g ∧
      StrongResult q m (ModeEnergy.data hT hg G).evolution γ a b := by
  have hc' : cut (Raw.normalized T) (ceilingRate g) γ := by
    unfold cut
    rw [Raw.same_eigen]
    exact hc
  exact kinetic_split_strong (ModeEnergy.data hT hg G) (G.cutoffs (Raw.collisionMap_acts G))
    (physical_K hT hg G) riesz R g (ceiling_lt g) hc' (margin_pos g) (margin_lt g)
    ((half_le_self (le_min (by norm_num) g.pos.le)).trans (min_le_right _ _)) (ceiling_bound g)

end SplitBridge

end ExactFluid
end
