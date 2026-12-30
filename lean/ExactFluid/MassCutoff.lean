-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.KineticProjection

@[expose] public section

/-!
# Uniformity of the cutoff in the mass

Transport the high-velocity
gain estimate at fixed mean and temperature and identify the exact ceiling per unit mass.

The cutoff argument follows Proposition 2.9. `uniform_ceiling` needs only one `GainLarge` witness.
With the local spectral input, `admissible_for_large_mass` also avoids eigenvalues
and allows a second linear upper bound.
-/

noncomputable section
namespace ExactFluid.MassCutoff

open MeasureTheory MemoryPDE SlowGas.Modes ModeEnergy SplitBridge

variable {q : ℝ} {m n : Maxwell}

theorem unitMass_eq (hu : m.mean = n.mean) (ht : m.temperature = n.temperature) :
    unitMass m = unitMass n := by
  cases m
  cases n
  simp only at hu ht
  subst_vars
  rfl

theorem nu_scale (m : Maxwell) (v : Velocity) :
    nu m v = m.mass * nu (unitMass m) v := by
  unfold nu collisionRate
  rw [funext (maxwell_scale m), ← integral_const_mul m.mass]
  congr 1
  funext w
  exact mul_left_comm _ _ _

/-- Recover scaling of the gain alone from scaling of the collision operator
by adding back the two loss terms. -/
theorem gain_scale (m : Maxwell) (f : Velocity → ℝ) (v : Velocity) :
    gain m.value f v = m.mass * gain (unitMass m).value f v := by
  have h := collision_scale m f v
  unfold collision at h
  have hr : collisionRate m.value v = m.mass * collisionRate (unitMass m).value v :=
    nu_scale m v
  rw [maxwell_scale m v, hr] at h
  linear_combination h

private theorem high_iff_unit (m : Maxwell) (f : Velocity → ℝ) (v : Velocity) (q a η : ℝ) :
    (2 * gain m.value f v + m.value v * collisionRate f v) * poly q v ≤
        (1 - 2 * η) * nu m v * a ↔
    (2 * gain (unitMass m).value f v + (unitMass m).value v * collisionRate f v) * poly q v ≤
        (1 - 2 * η) * nu (unitMass m) v * a := by
  rw [gain_scale m, maxwell_scale m v, nu_scale m]
  conv =>
    rhs
    rw [← mul_le_mul_iff_right₀ m.mass_pos]
  ring_nf

/-- The high-velocity estimate is unchanged after cancellation of the positive
mass. Both the gain margin and the velocity threshold are retained verbatim. -/
def transport (g : GainLarge q n) (hu : m.mean = n.mean) (ht : m.temperature = n.temperature) :
    GainLarge q m where
  V := g.V
  η := g.η
  pos := g.pos
  le_half := g.le_half
  high := by
    intro f a ha hw hf
    filter_upwards [g.high ha hw hf] with v hv hV
    rw [high_iff_unit m, unitMass_eq hu ht, ← high_iff_unit n]
    exact hv hV

theorem minRate_scale (m : Maxwell) : minRate m = m.mass * minRate (unitMass m) :=
  nu_scale m m.mean

/-- The capped margin also covers the full range of η allowed by `GainLarge`. -/
theorem ceilingRate_div_mass (g : GainLarge q n) :
    ceilingRate g / n.mass = margin g * minRate (unitMass n) := by
  rw [ceilingRate, minRate_scale n, mul_left_comm, mul_div_cancel_left₀ _ n.mass_pos.ne']

theorem ratio_pos (g : GainLarge q n) : 0 < ceilingRate g / n.mass :=
  div_pos (ceiling_pos g) n.mass_pos

/-- Any two witnesses with the same η give the same ratio at fixed normalized
Maxwellian, even if they use different velocity thresholds. -/
theorem ratio_eq (g : GainLarge q n) (g' : GainLarge q m) (hu : m.mean = n.mean)
    (ht : m.temperature = n.temperature) (hη : g'.η = g.η) :
    ceilingRate g' / m.mass = ceilingRate g / n.mass := by
  simp only [ceilingRate_div_mass, margin, hη, unitMass_eq hu ht]

theorem ceilingRate_transport (g : GainLarge q n) (hu : m.mean = n.mean)
    (ht : m.temperature = n.temperature) :
    ceilingRate (transport g hu ht) = (ceilingRate g / n.mass) * m.mass :=
  (div_eq_iff m.mass_pos.ne').mp (ratio_eq g (transport g hu ht) hu ht rfl)

/-- Uniform upper cutoff for `content_of_chart`. The coefficient is fixed before
choosing the mass, and the same gain estimate works for all positive masses. -/
theorem uniform_ceiling (g : GainLarge q n) :
    0 < ceilingRate g / n.mass ∧
    ∀ m : Maxwell, m.mean = n.mean → m.temperature = n.temperature →
      ∃ g' : GainLarge q m, g'.η = g.η ∧ g'.V = g.V ∧
        ceilingRate g' = (ceilingRate g / n.mass) * m.mass :=
  ⟨ratio_pos g, fun _ hu ht => ⟨transport g hu ht, rfl, rfl, ceilingRate_transport g hu ht⟩⟩

theorem minRate_eq_iInf (m : Maxwell) : minRate m = ⨅ v, nu m v := by
  have hb : BddBelow (Set.range (nu m)) := by
    refine ⟨minRate m, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact minRate_le m v
  exact le_antisymm (le_ciInf (minRate_le m)) (ciInf_le hb m.mean)

/-- The paper takes η strictly below 1/4. In that range the coefficient is
half of η times the infimum of the unit-mass frequency. -/
theorem paper_ratio (g : GainLarge q n) (hη : g.η < 1 / 4) :
    ceilingRate g / n.mass = g.η / 2 * (⨅ v, nu (unitMass n) v) := by
  rw [ceilingRate_div_mass, margin, min_eq_right hη.le, minRate_eq_iInf]

/-- The physical split and the Fourier formulation of `content_of_chart` allow
exactly the same cutoffs when the latter uses the uniform coefficient. -/
theorem cut_iff_admissible (g : GainLarge q n) (hu : m.mean = n.mean)
    (ht : m.temperature = n.temperature) {T : Spectrum.Flow} {A B C : ℝ}
    (hT : Spectrum.linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B)
    (G : SpectralSplit.Flights.Grad (Physical.kernel m A B) C) (γ : ℝ) :
    Spectrum.cut T (ceilingRate (transport g hu ht)) γ ↔
      Admissible m ((ceilingRate g / n.mass) * m.mass) γ := by
  rw [ceilingRate_transport]
  exact PlaneWave.cutoff hT hA hB hg G _ _

/-- A cutoff at or above the inverse-mass lower bound exists for all sufficiently
large masses. The extra upper bound c times the mass can be taken from
Proposition 2.7. Spectral avoidance is part of `Admissible`. -/
theorem admissible_for_large_mass (g : GainLarge q n) (H : LocalSpectrum n)
    {Cstar c : ℝ} (hC : 0 < Cstar) (hc : 0 < c) :
    ∃ ρ₀ > (0 : ℝ), ∀ (m : Maxwell) (hu : m.mean = n.mean) (ht : m.temperature = n.temperature),
      ρ₀ ≤ m.mass → ∃ γ, Cstar / m.mass ≤ γ ∧ γ < c * m.mass ∧
        Admissible m (ceilingRate (transport g hu ht)) γ := by
  let β := ceilingRate g / n.mass
  let b := min β c
  let R := max 1 (Cstar / min b H.edge)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R + 1, hR.trans (lt_add_one R), ?_⟩
  intro m hu ht hm
  obtain ⟨γ, hlo, hp, hhi, havoid⟩ :=
    H.cutoff (lt_min (ratio_pos g) hc) hC ht ((lt_add_one R).trans_le hm)
  rw [ceilingRate_transport]
  exact ⟨γ, hlo, hhi.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) m.mass_pos.le),
    hp, hhi.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) m.mass_pos.le), havoid⟩

end ExactFluid.MassCutoff
end
