-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowGas

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open SlowGas.Modes

/-- Lower spectral bound at any normalized frequency. There is no restriction
on the imaginary part or on the size of the spectral parameter. -/
theorem all_modes_lower {m : Maxwell} (H : LocalSpectrum m) :
    ∃ a > (0 : ℝ), ∀ r > (0 : ℝ), ∀ z : ℂ, HasMode (centered m) (axis r) z →
      a * (min r 1)^2 ≤ -z.re := by
  have hC := H.Cpos
  have hd := H.dpos
  refine ⟨H.d / (H.C + 2*H.C)^2, by positivity, ?_⟩
  intro r hr z hz
  exact Slow.Spectral.coercive_gap hC hC.le hd
    (y := ‖z‖ + r) (H.lower r hr.le _ hz)
    (lt_min hr one_pos) (min_le_right _ _) ((min_le_left _ _).trans (le_add_of_nonneg_left (norm_nonneg _)))

/-- The matching upper estimate near zero uses one realized branch. -/
theorem one_mode_upper {m : Maxwell} (H : LocalSpectrum m) :
    ∃ u b : ℝ, 0 < u ∧ 0 < b ∧ ∀ r > (0:ℝ), r ≤ u →
      ∃ z, HasMode (centered m) (axis r) z ∧ -z.re ≤ b * r^2 := by
  obtain ⟨u,E,hu,huδ,hE,h⟩ := Slow.Spectral.uniform_expansion
    (rate := fun j r => -(H.branch j r).re) (a := H.coeff) H.expansion H.δpos
  refine ⟨u, |H.coeff 0| + E*u,hu,by positivity,?_⟩
  intro r hr hru
  refine ⟨_,H.realize 0 r hr (hru.trans huδ),?_⟩
  have h₁ := (le_abs_self _).trans (h 0 r hr hru)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (H.coeff 0)) (sq_nonneg r)
  have h₃ := mul_le_mul_of_nonneg_left hru (mul_nonneg hE.le (sq_nonneg r))
  linarith only [h₁,h₂,h₃]

/-- Remark 2.8, in squared wave-number units. For k ≠ 0 the inner
threshold guarantees a mode with decay rate below γ. The outer threshold
excludes all such modes. The constants are fixed at the reference temperature. -/
theorem hydrodynamic_range {m₀ : Maxwell} (H : LocalSpectrum m₀) :
    ∃ c b a : ℝ, 0 < c ∧ 0 < b ∧ 0 < a ∧
    ∀ m : Maxwell, m.temperature = m₀.temperature → ∀ γ > (0:ℝ), γ ≤ c*m.mass →
      ∀ k : Velocity, k ≠ 0 →
      (b * ‖k‖^2 ≤ γ*m.mass → ∃ z, HasMode m k z ∧ -z.re < γ) ∧
      (γ*m.mass ≤ a * ‖k‖^2 → ∀ z, HasMode m k z → γ ≤ -z.re) := by
  obtain ⟨a,ha,hlo⟩ := all_modes_lower H
  obtain ⟨u,b,hu,hb,hhi⟩ := one_mode_upper H
  refine ⟨min a (b*u^2), 2*b, a, lt_min ha (by positivity), by positivity,ha,?_⟩
  intro m ht γ hγ hcut k hk
  have hm := m.mass_pos
  have hr : 0 < ‖k‖ / m.mass := div_pos (norm_pos_iff.mpr hk) hm
  rw [← centered_eq ht] at hlo hhi
  have hf := mode_normalized (frame m) k
  have him (z : ℂ) : -(z / m.mass + offset m k).re = -z.re / m.mass := by
    rw [Complex.add_re, offset_re, add_zero, Complex.div_ofReal_re, neg_div]
  constructor
  · intro hinner
    have hsml : 2*b * (‖k‖/m.mass)^2 ≤ γ / m.mass := by
      field_simp
      simpa only [mul_comm m.mass γ] using hinner
    have hgap : b * (‖k‖/m.mass)^2 < γ / m.mass := by
      linarith [div_pos hγ hm]
    have hco : γ / m.mass ≤ b*u^2 := (div_le_iff₀ hm).mpr
      (hcut.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le))
    have hr' : ‖k‖ / m.mass ≤ u := by
      have := lt_of_mul_lt_mul_left (hgap.trans_le hco) hb.le
      nlinarith
    obtain ⟨z,hz,hsmall⟩ := hhi _ hr hr'
    let w := (z - offset m k) * ↑m.mass
    have hw : w / ↑m.mass + offset m k = z := by
      unfold w
      rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hm.ne'),sub_add_cancel]
    refine ⟨w, (hf w).mpr (hw.symm ▸ hz), ?_⟩
    have h := hsmall.trans_lt hgap
    rw [← hw,him] at h
    exact (div_lt_div_iff_of_pos_right hm).mp h
  · intro houter z hz
    have h := hlo _ hr _ ((hf z).mp hz)
    rw [him] at h
    apply (div_le_div_iff_of_pos_right hm).mp
    apply le_trans _ h
    rcases le_total (‖k‖/m.mass) 1 with ht|ht
    · rw [min_eq_left ht]
      field_simp
      exact houter
    · rw [min_eq_right ht,one_pow,mul_one]
      exact ((div_le_iff₀ hm).mpr hcut).trans (min_le_left _ _)

end ExactFluid
end
