-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.HydroRange

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SlowGas.Modes
open Slow.Spectral

/-- Quantitative asymptotic in the proof of Proposition 2.9.
The error constant, like the five unit-mass coefficients, is fixed
before the mean velocity and mass. -/
theorem LocalSpectrum.sharp {n : Maxwell} (H : LocalSpectrum n) :
    ∃ j : Fin 5, 0 < H.coeff j ∧ (∀ k, H.coeff j ≤ H.coeff k) ∧
    ∃ ρ₀ E : ℝ, 0 < ρ₀ ∧ 0 < E ∧
      ∀ m : Maxwell, m.temperature = n.temperature → ρ₀ ≤ m.mass →
        ∀ σ Cstar, Slowest m σ Cstar →
          |σ - 4*Real.pi^2*H.coeff j / m.mass| ≤ E / m.mass^2 := by
  obtain ⟨j,_,hmin⟩ := Set.exists_min_image univ H.coeff finite_univ univ_nonempty
  obtain ⟨u,E,hu,hδ,hE,hex⟩ := uniform_expansion
    (rate:=fun k r => -(H.branch k r).re) (a:=H.coeff) H.expansion H.δpos
  have hc : 0 < H.coeff j := by
    have hl := coefficient_lower H.Cpos H.Cpos.le H.dpos hu hE.le (hex j)
      (fun r hr hru => ⟨_,le_add_of_nonneg_left (norm_nonneg _),
        H.lower r hr.le _ (H.realize j r hr (hru.trans hδ))⟩)
    have := H.Cpos
    have := H.dpos
    exact lt_of_lt_of_le (by positivity) hl
  let k := 2*Real.pi
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨ρ,c,C,hρ,_,hC,hl⟩ := large_mass H
  refine ⟨j,hc,fun i => hmin i (mem_univ i),
    max ρ (max (k/u) (max 1 (C/H.edge))) + 1,E*k^3,
    by have := H.edge_pos; positivity, by positivity,?_⟩
  intro m ht hm σ Cs hs
  have hM := m.mass_pos
  obtain ⟨hm₀,hm'⟩ := max_lt_iff.mp ((lt_add_one _).trans_le hm)
  obtain ⟨hk',hM'⟩ := max_lt_iff.mp hm'
  obtain ⟨hm1,hmC⟩ := max_lt_iff.mp hM'
  obtain ⟨σ',_,hσ',hs'⟩ := hl m ht hm₀.le
  obtain ⟨z,⟨ψ,hψ,hz,hne⟩⟩ := hs.attained
  obtain ⟨z',⟨ψ',hψ',hz',hne'⟩⟩ := hs'.attained
  have hσσ : σ ≤ σ' := (hs.global _ ((eigenvalue_iff m z').mpr ⟨_,ψ',hψ'⟩) hne').trans_eq hz'
  have hsmall : σ/m.mass < H.edge := by
    rw [div_lt_iff₀ hM]
    have hs₀ : C/m.mass ≤ C := div_le_self hC.le hm1.le
    exact hσσ.trans_lt (hσ'.trans_le (hs₀.trans
      ((div_lt_iff₀' H.edge_pos).mp hmC).le))
  let r := k/m.mass
  have hr : 0 < r := div_pos hk hM
  have hru : r ≤ u := ((div_lt_iff₀ hM).mpr ((div_lt_iff₀' hu).mp hk')).le
  obtain ⟨w,hw,_,he⟩ := spectral_member (frame m) hne ⟨ψ,hψ⟩
  rw [hz] at he
  rw [first_norm,centered_eq ht] at hw
  change HasMode (centered n) (axis r) w at hw
  have hnear : ‖w‖ + r ≤ H.δ := by
    by_contra! h
    have hh := coercive_gap H.Cpos H.Cpos.le H.dpos (H.lower r hr.le _ hw)
      (lt_min H.δpos one_pos) (min_le_right _ _) ((min_le_left _ _).trans h.le)
    exact hsmall.not_ge (hh.trans_eq he.symm)
  obtain ⟨i,rfl⟩ := ((H.isolate r hr.le w hw hnear).resolve_left
    (fun h => hr.ne' h.1)).2
  have hlow : H.coeff j * r^2 - E*r^3 ≤ σ/m.mass := by
    have hle := mul_le_mul_of_nonneg_right (hmin i (mem_univ i)) (sq_nonneg r)
    have h := (abs_le.mp (hex i r hr hru)).1
    linarith only [he,h,hle]
  let t := -(H.branch j r).re * m.mass
  have hn : normalized m r (t/m.mass) := by
    refine ⟨H.branch j r,?_,Or.inl hr.ne',?_⟩
    · rw [centered_eq ht]
      exact H.realize j r hr (hru.trans hδ)
    exact mul_div_cancel_right₀ _ hM.ne'
  obtain ⟨a,ha,ht'⟩ := first_realized (frame m) hn
  have hnz : a ≠ 0 := by
    obtain ⟨b,hb,hb'⟩ := all_modes_lower H
    have ht₀ : 0 < t := mul_pos ((mul_pos hb (pow_pos (lt_min hr one_pos) 2)).trans_le
      (hb' r hr _ (H.realize j r hr (hru.trans hδ)))) hM
    intro h
    rw [← ht',h,Complex.zero_re,neg_zero] at ht₀
    exact lt_irrefl _ ht₀
  have hhigh : σ/m.mass ≤ H.coeff j * r^2 + E*r^3 := by
    apply le_trans (div_le_div_of_nonneg_right
      ((hs.global _ ((eigenvalue_iff m a).mpr ⟨_,ha⟩) hnz).trans_eq ht') hM.le)
    unfold t
    rw [mul_div_cancel_right₀ _ hM.ne']
    linarith only [(abs_le.mp (hex j r hr hru)).2]
  have h₁ : 4*Real.pi^2*H.coeff j/m.mass = H.coeff j*r^2*m.mass := by
    unfold r k
    field_simp
    ring
  have h₂ : E*k^3/m.mass^2 = E*r^3*m.mass := by
    unfold r
    field_simp
  rw [h₁,h₂,abs_le]
  constructor <;> linarith only [(le_div_iff₀ hM).mp hlow,(div_le_iff₀ hM).mp hhigh]

end SlowGas.Modes

end ExactFluid
end
