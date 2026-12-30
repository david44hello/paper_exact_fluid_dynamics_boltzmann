-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Invariant
public import ExactFluid.Semigroup

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Spectrum
open ExactFluid.Semigroup

def upperSpectrum (T : Flow) (bar : ℝ) : Set ℂ := {z | eigen T z ∧ -bar ≤ z.re}

/-- Finiteness of the spectrum in the half-plane leaves room on either side
of a spectral cutoff. -/
theorem gap {T : Flow} {bar γ : ℝ} (hf : (upperSpectrum T bar).Finite)
    (hc : cut T bar γ) :
    ∃ a b : ℝ, 0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧
      (∀ z, eigen T z → -γ < z.re → -z.re < a) ∧
      (∀ z, eigen T z → z.re ≤ -γ → b < -z.re) := by
  have hnear : ∀ᶠ x in 𝓝 γ, ∀ z ∈ upperSpectrum T bar, x ≠ -z.re ∧
      (x < -z.re ↔ γ < -z.re) := by
    apply (hf.eventually_all).mpr
    intro z hz
    have hne : γ ≠ -z.re := by
      intro he
      exact hc.2.2 z hz.1 (by linarith)
    rcases lt_or_gt_of_ne hne with h|h
    · filter_upwards [gt_mem_nhds h] with x hx
      exact ⟨ne_of_lt hx,iff_of_true hx h⟩
    · filter_upwards [lt_mem_nhds h] with x hx
      exact ⟨ne_of_gt hx,iff_of_false (not_lt.mpr (le_of_lt hx)) (not_lt.mpr h.le)⟩
  obtain ⟨a,ha₁,ha₂,ha⟩ := (eventually_mem_nhdsWithin.and
    (((lt_mem_nhds hc.1 : ∀ᶠ x in 𝓝 γ, 0 < x).and hnear).filter_mono
      (nhdsWithin_le_nhds (s:=Iio γ)))).exists
  obtain ⟨b,hb₁,hb₂,hb⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds hc.2.1 : ∀ᶠ x in 𝓝 γ, x < bar).and hnear).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi γ)))).exists
  refine ⟨a,b,ha₂,ha₁,hb₁,hb₂,?_,?_⟩
  · intro z hz hs
    obtain ⟨hne,he⟩ := ha z ⟨hz,by linarith [hc.2.1]⟩
    exact lt_of_le_of_ne (le_of_not_gt (by rw [he]; linarith)) hne.symm
  · intro z hz hs
    by_cases hh : -bar ≤ z.re
    · exact (hb z ⟨hz,hh⟩).2.mpr (by have := hc.2.2 z hz; grind)
    · linarith

theorem first_rate {T : Flow} {bar γ : ℝ} (_hc : cut T bar γ)
    (z : ℂ) (hz : eigen T z) (_hs : -γ < z.re) : root T z 1
      (hz.choose : Space) := by
  exact ⟨hz.choose.property,sub_eq_zero.mpr hz.choose_spec.2⟩

end Spectrum

end ExactFluid
end
