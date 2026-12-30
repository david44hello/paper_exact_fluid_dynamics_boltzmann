-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.HydroRange
public import ExactFluid.PlanarFirst

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SlowGas.Modes

/-- Nonzero torus modes have length at least 2π. -/
theorem first_shell_min (k : Wave) (hk : k ≠ 0) :
    2 * Real.pi ≤ ‖frequencyVector k‖ := by
  rw [frequency_size]
  exact PlanarFirst.no_short k hk

/-- When γρ is small, no nonzero Fourier mode lies in the slow subspace.
The second clause gives this for sufficiently small mass at every
admissible cutoff below a fixed multiple of the mass. -/
theorem small_cut {m₀ : Maxwell} (H : LocalSpectrum m₀) :
    ∃ c α ρ₁ : ℝ, 0 < c ∧ 0 < α ∧ 0 < ρ₁ ∧
      ∀ m : Maxwell, m.temperature = m₀.temperature →
      ∀ γ > (0:ℝ), γ ≤ c*m.mass →
      (γ*m.mass ≤ α ∨ m.mass ≤ ρ₁) →
      ∀ k : Wave, k ≠ 0 → ∀ z, HasMode m (frequencyVector k) z → γ ≤ -z.re := by
  obtain ⟨c,b,a,hc,_,ha,h⟩ := hydrodynamic_range H
  let α := a*(2*Real.pi)^2
  have ha' : 0 < α := by unfold α; positivity
  refine ⟨c,α,Real.sqrt (α/c),hc,ha',by positivity,?_⟩
  intro m ht γ hg hcut hs k hk
  have hm := m.mass_pos
  have hlen := first_shell_min k hk
  have hp : 0 < 2*Real.pi := by positivity
  have hne := norm_pos_iff.mp (hp.trans_le hlen)
  apply (h m ht γ hg hcut (frequencyVector k) hne).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hlen 2) ha.le)
  rcases hs with hs|hs
  · exact hs
  · have hh : m.mass^2 ≤ α/c := (Real.le_sqrt hm.le (by positivity)).mp hs
    apply (mul_le_mul_of_nonneg_right hcut hm.le).trans
    rw [mul_assoc,← sq]
    exact (le_div_iff₀' hc).mp hh

end ExactFluid
end
