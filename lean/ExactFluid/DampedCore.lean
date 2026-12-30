-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedLaw
public import ExactFluid.DampedOperator

@[expose] public section
namespace ExactFluid.DampedCore

/-!
Version 1.10. Section 3, damped Gaussian evolution and the compact source.

## Inputs

* `Rows m` is the original, undamped K in X coordinates. It records the
  hard-sphere gain formula, Borel measurability and Grad(i) in the form of
  an absolute row bound and arbitrarily accurate compact row approximants.
* `Gap H` is Grad(ii) in the velocity form domain, on bounded X profiles.
  It uses the original K, the actual frequency and the five moment formula.
* Only the corollaries for polynomial data also take the companion bilinear
  and cutoff or gain-at-large-velocity inputs used by MemoryPDE.

## Derived here

* `Rows.kernel` subtracts the projection. `pairing_integral` computes its
  positive quadratic form and `weighted_power` bounds the frequency energy
  of the five modes by that form. Thus `Gap.grad` requires no additional
  projection assumption.
* `S₁ H.kernel` is the Borel Duhamel series in physical coordinates.
  `S₁_zero`, `S₁_congr`, and `S₁_add` hold up to phase-space null sets.
  On the quotient space X, `operator` is a bounded linear map, with
  `operator_zero`, `operator_add`, `operator_physical` and `operator_decay`.
  No strong continuity in the sup norm is used.
* `Grad.mass_decay` proves the local energy estimate along characteristics.
  It integrates the loss in time first. This avoids requiring a finite
  frequency moment of the initial datum. The independent generator proof
  `Gaussian.decay` is available if a classical L² realization is supplied.
* `second_long` changes w to the spatial displacement, paying exactly
  (s-r)⁻³. Testing against the full exponential spatial weight avoids a
  growing volume factor. `second_integral` chooses the cutoff, short time
  and spatial exponent in this order. `X_decay` applies Vidav absorption.
* `duhamelLaw` uses scalar Fubini for Borel representatives. The same
  exceptional set works for all terminal times. `gaussianResponse` and
  `coreResponse` use the bridges in MemoryPDE.
-/
noncomputable section
open MemoryPDE

variable {m : Maxwell} {K : Kernel m} {E : Evolution K}

/-- For a project that already has the damped row and form estimates. -/
theorem decay_of_damped (G : MicroscopicGap K) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), GaussianDecay m (S₁ K) σ B :=
  decay_of_local (G.grad.mass_decay (evolution K))

variable {H : Rows m}

/-- Homogeneous decay from Grad(i) and (ii), with a constructed propagator. -/
theorem gaussianDecay (G : Gap H) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), GaussianDecay m (S₁ H.kernel) σ B :=
  decay_of_local (G.grad.mass_decay (evolution H.kernel))

/-- A finite-time property for the same series, independent of the gap. -/
theorem duhamelLaw (K : Kernel m) {I : Set ℝ} (W : Window I) :
    DuhamelLaw m I (S₁ K) :=
  law_of_bounded (series_local K) W

/-- Alternative entry point for a supplied realization on Gaussian L². -/
theorem Gaussian.decay (G : Gaussian E) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), GaussianDecay m (propagator E) σ B :=
  decay_of_local G.mass_decay

/-- Section 3 inhomogeneous estimate with constants uniform in the window. -/
theorem gaussianResponse (G : Gap H) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ {I : Set ℝ}, Window I → GaussianResponse m I σ B := by
  obtain ⟨σ,hσ,B,hB,h⟩ := gaussianDecay G
  exact ⟨σ,hσ,B,hB,fun {_} W =>
    gaussianResponse_of_duhamel W h (duhamelLaw H.kernel W)⟩

theorem coreResponse (G : Gap H) {q : ℝ} (R : R1 q) (cut : Cutoff q m) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ {I : Set ℝ}, Window I → CoreResponse q m I cut.V σ B := by
  obtain ⟨σ,hσ,B,hB,h⟩ := gaussianResponse G
  obtain ⟨C,hC,hc⟩ := core_of_gaussian R hσ hB cut
  exact ⟨σ,hσ,C,hC,fun {_} W => hc W (h W)⟩

theorem fadingMemory (G : Gap H) {q : ℝ} (R : R1 q) (gain : GainLarge q m) :
    ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧ ∀ {I : Set ℝ} (W : Window I),
      ∃ fn : Functional I ε, FadingMemory q m I W ε C l fn := by
  obtain ⟨σ,hσ,B,hB,h⟩ := gaussianDecay G
  exact proposition31_uniform R gain hσ hB h (fun {_} W => duhamelLaw H.kernel W)


end
end ExactFluid.DampedCore
