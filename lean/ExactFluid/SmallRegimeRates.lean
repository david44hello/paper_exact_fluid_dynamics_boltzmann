-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Attainment and size of the slowest physical rate at each low wave number.
module
public import ExactFluid.SmallRegimeModes

@[expose] public section
noncomputable section
namespace ExactFluid.SmallRegime
open MeasureTheory Set Filter Topology Spectrum SpectralSplit SlowGas.Modes
open scoped NNReal ENNReal RealInnerProductSpace

variable {n m : Maxwell} {T : Flow} {A B C : ℝ}

/-- Inside the uniform strip every nonzero wave comes from one of the
five hydrodynamic branches, after the change of rest frame and mass. -/
theorem on_branch (H : LocalSpectrum n) (ht : m.temperature = n.temperature)
    {v : Velocity} (hv : v ≠ 0) {z : ℂ} (hz : HasMode m v z)
    (he : -z.re < H.edge * m.mass) :
    ‖v‖ / m.mass < H.δ ∧ ∃ j, z / m.mass + offset m v = H.branch j (‖v‖ / m.mass) := by
  let w := z / m.mass + offset m v
  let r := ‖v‖ / m.mass
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hv) m.mass_pos
  have hw : HasMode (centered n) (axis r) w := by
    rw [← centered_eq ht]
    exact (mode_normalized (frame m) v z).mp hz
  have hs : -w.re < H.edge := by
    unfold w
    rw [Complex.add_re,offset_re,add_zero,Complex.div_ofReal_re,← neg_div]
    exact (div_lt_iff₀ m.mass_pos).mpr he
  have hnear : ‖w‖ + r < H.δ := by
    by_contra! hn
    exact hs.not_ge (Slow.Spectral.coercive_gap H.Cpos H.Cpos.le H.dpos
      (H.lower r hr.le w hw) (lt_min H.δpos one_pos) (min_le_right _ _)
      ((min_le_left _ _).trans hn))
  refine ⟨(le_add_of_nonneg_left (norm_nonneg w)).trans_lt hnear,?_⟩
  exact ((H.isolate r hr.le w hw hnear.le).resolve_left (fun h => hr.ne' h.1)).2

/-- At each fixed nonzero lattice wave in the indicated range, the lower
endpoint of the decay rates is attained by a true eigenvalue. Both rate
constants and the normalized wave-number bound precede the mass. -/
def RateBounds (m : Maxwell) (T : Flow) (u a b : ℝ) : Prop :=
  ∀ k : Wave, k ≠ 0 → ‖frequencyVector k‖ ≤ u * m.mass →
    ∃ z, HasMode m (frequencyVector k) z ∧ eigen T z ∧
      a * ‖frequencyVector k‖^2 / m.mass ≤ -z.re ∧
      -z.re < b * ‖frequencyVector k‖^2 / m.mass ∧
      ∀ w, HasMode m (frequencyVector k) w → -z.re ≤ -w.re

theorem slowest_rates (H : LocalSpectrum n) :
    ∃ u a b : ℝ, 0 < u ∧ 0 < a ∧ 0 < b ∧
    ∀ m : Maxwell, m.temperature = n.temperature →
    ∀ T, linearFlow m T → ∀ {A B C : ℝ}, Physical.GradFormula m A B →
      Flights.Grad (Physical.kernel m A B) C → RateBounds m T u a b := by
  obtain ⟨c,b,a,hc,hb,ha,h⟩ := hydrodynamic_range H
  let u := Real.sqrt (min c H.edge / b)
  have he := H.edge_pos
  refine ⟨u,min a b,b,by unfold u; positivity,lt_min ha hb,hb,?_⟩
  intro m ht T hT A B C hg G k hk hlen
  let v := frequencyVector k
  have hm := m.mass_pos
  have hv : 0 < ‖v‖ := (show 0 < 2*Real.pi by positivity).trans_le (first_shell_min k hk)
  let β := b * ‖v‖^2 / m.mass
  let α := min a b * ‖v‖^2 / m.mass
  have hβ : 0 < β := by unfold β; positivity
  have hα : 0 < α := by unfold α; positivity
  have hab : α ≤ β := by
    unfold α β
    gcongr
    exact min_le_right _ _
  have hu : β ≤ min c H.edge * m.mass := by
    have hw : ‖v‖^2 ≤ (min c H.edge / b) * m.mass^2 := by
      have hh := pow_le_pow_left₀ hv.le hlen 2
      rwa [mul_pow,show u^2 = min c H.edge / b from Real.sq_sqrt (by positivity)] at hh
    change b * ‖v‖^2 / m.mass ≤ _
    apply (div_le_iff₀ hm).mpr
    calc
      _ ≤ b * (min c H.edge / b * m.mass^2) := mul_le_mul_of_nonneg_left hw hb.le
      _ = _ := by field_simp
  have hc' := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le)
  have he' := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le)
  obtain ⟨z₀,hz₀,h₀⟩ := (h m ht β hβ hc' v (norm_pos_iff.mp hv)).1
    (by unfold β; rw [div_mul_cancel₀ _ hm.ne'])
  let S := {r : ℝ | r < β ∧ ∃ z, HasMode m v z ∧ -z.re = r}
  have hfin : S.Finite := by
    apply (H.finite_band ht).subset
    rintro _ ⟨hr,z,hz,rfl⟩
    exact ⟨hr.trans_le he',z,(eigenvalue_iff _ _).mpr ⟨k,hz⟩,rfl⟩
  obtain ⟨_,⟨hlt,z,hz,rfl⟩,hmin⟩ := Set.exists_min_image S id hfin ⟨_,h₀,z₀,hz₀,rfl⟩
  obtain ⟨ψ,hψ⟩ := hz
  refine ⟨z,⟨ψ,hψ⟩,PlaneWave.eigenvector hT hg G hψ,?_,hlt,?_⟩
  · apply (h m ht α hα (hab.trans hc') v (norm_pos_iff.mp hv)).2 _ z ⟨ψ,hψ⟩
    unfold α
    rw [div_mul_cancel₀ _ hm.ne']
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  · intro w hw
    rcases lt_or_ge (-w.re) β with h'|h'
    · exact hmin _ ⟨h',w,hw,rfl⟩
    exact hlt.le.trans h'

/-- Spectrum and wave numbers of Remark 2.8, independently of the nonlinear
construction. The real-space bounds apply to any exact representation of
the slow root span. -/
theorem spectral_range (n : Maxwell) {c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (centered n) c)
    (riesz : RieszTheorem) (kato : Branches.Kato) :
    ∃ (H : LocalSpectrum n) (s cIn cOut u a b : ℝ),
      0 < s ∧ 0 < cIn ∧ 0 < cOut ∧ 0 < u ∧ 0 < a ∧ 0 < b ∧
    ∀ m : Maxwell, m.temperature = n.temperature →
    ∀ T, linearFlow m T → RateBounds m T u a b ∧
    ∀ {q bar γ : ℝ}, 0 ≤ q → bar < ModeEnergy.minRate m → cut T bar γ → γ ≤ s*m.mass →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E →L[ℝ] Gas},
      representsSpace m T q γ i →
      (∀ k, (∃ x, Fluid.active q (i x) k) ↔
        ∃ z, HasMode m (frequencyVector k) z ∧ -z.re < γ) ∧
      WaveBounds q γ m.mass cIn cOut i ∧
      (∀ k : Wave, k ≠ 0 → ∀ z, HasMode m (frequencyVector k) z → -z.re < γ →
        eigen T z ∧ ‖frequencyVector k‖ / m.mass < H.δ ∧
        ∃ j, z / m.mass + offset m (frequencyVector k) =
          H.branch j (‖frequencyVector k‖ / m.mass)) := by
  obtain ⟨_,Gc⟩ := rows (centered n)
  obtain ⟨f⟩ := Branches.hard_sphere hA hB (hg _) hc gap Gc kato
  obtain ⟨H⟩ := Branches.local_spectrum f hA hB (hg _) hc gap
  obtain ⟨d,b,a,hd,hb,ha,hw⟩ := hydrodynamic_range H
  obtain ⟨u,l,r,hu,hl,hr,hbounds⟩ := slowest_rates H
  refine ⟨H,min d H.edge,(Real.sqrt b)⁻¹,(Real.sqrt a)⁻¹,u,l,r,
    lt_min hd H.edge_pos,by positivity,by positivity,hu,hl,hr,?_⟩
  intro m ht T hT
  obtain ⟨_,G⟩ := rows m
  refine ⟨hbounds m ht T hT (hg m) G,?_⟩
  intro q bar γ hq hbar hcut hγ E _ _ i hi
  have hd' := hγ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m.mass_pos.le)
  have he := hγ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m.mass_pos.le)
  have hs := active_iff_mode hT hA hB (hg m) G riesz hq hbar hcut hi
  refine ⟨hs,wave_bounds hb ha hcut.1 hs (hw m ht γ hcut.1 hd'),?_⟩
  intro k hk z hz hslow
  have hv := norm_pos_iff.mp ((show 0 < 2*Real.pi by positivity).trans_le
    (first_shell_min k hk))
  refine ⟨?_,on_branch H ht hv hz (hslow.trans_le he)⟩
  obtain ⟨ψ,hψ⟩ := hz
  exact PlaneWave.eigenvector hT (hg m) G hψ

end ExactFluid.SmallRegime
end
