-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.SlowCone
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

private lemma cone_lower_bound (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hf0 : 0 < f 0)
    (hm : ∀ u : ℝ, (∀ t ∈ Ioo 0 u, 0 < f t) → MonotoneOn f (Icc 0 u))
    (T : ℝ) (hT : 0 ≤ T) : f 0 ≤ f T := by
  have hpos (U : ℝ) (hU : 0 ≤ U) : 0 < f U := by
    by_contra! hbad
    let s : Set (Icc (0 : ℝ) U) := {x | f (x : ℝ) ≤ 0}
    have hc : Continuous (fun x : Icc (0 : ℝ) U => f (x : ℝ)) := by
      have h : ContinuousOn f (Icc 0 U) := hf.mono (fun _ hx => hx.1)
      exact continuousOn_iff_continuous_domRestrict.mp h
    have hc0 : Continuous (fun _ : Icc (0 : ℝ) U => (0 : ℝ)) :=
      continuous_const
    have hsc : IsCompact s := (isClosed_le hc hc0).isCompact
    have hs : s.Nonempty := ⟨⟨U, hU, le_rfl⟩, hbad⟩
    have hval : ContinuousOn (fun x : Icc (0 : ℝ) U => (x : ℝ)) s :=
      continuous_subtypeVal.continuousOn
    obtain ⟨x, hx, hmin⟩ := hsc.exists_isMinOn hs hval
    have hbefore : ∀ t ∈ Ioo 0 (x : ℝ), 0 < f t := by
      intro t ht
      by_contra! htbad
      let y : Icc (0 : ℝ) U :=
        ⟨t, ht.1.le, ht.2.le.trans x.property.2⟩
      have hy : y ∈ s := htbad
      have hxy : (x : ℝ) ≤ (y : ℝ) := @hmin y hy
      exact ht.2.not_ge hxy
    have hx0 : 0 ≤ (x : ℝ) := x.property.1
    have hle : f 0 ≤ f (x : ℝ) :=
      hm (x : ℝ) hbefore ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hxnonpos : f (x : ℝ) ≤ 0 := hx
    exact (hf0.trans_le hle).not_ge hxnonpos
  exact hm T (fun t ht => hpos t ht.1.le)
    ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

/-- Backwards cone growth contradicts a slower spectral bound.
Time here is the negative of the physical time. -/
theorem impossible (a b a' b' : ℝ → ℝ) (c C : ℝ) (hc : 0 < c)
    (ha : ∀ t ≥ 0, HasDerivAt a (a' t) t)
    (hb : ∀ t ≥ 0, HasDerivAt b (b' t) t)
    (hz : 0 < b 0 - a 0)
    (hcone : ∀ t ≥ 0, a t ≤ b t → c * (b t - a t) ≤ b' t - a' t)
    (hslow : ∀ t ≥ 0, b t - a t ≤ C * Real.exp (c/2 * t)) : False := by
  let f : ℝ → ℝ := fun t => Real.exp (-c * t) * (b t - a t)
  have hf0 : 0 < f 0 := by
    simpa [f] using hz
  have hf (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f
        (Real.exp (-c * t) * (-c) * (b t - a t) +
          Real.exp (-c * t) * (b' t - a' t)) t := by
    have hg : HasDerivAt (fun u : ℝ => -c * u) (-c) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-c)
    exact hg.exp.mul ((hb t ht).sub (ha t ht))
  have hcont : ContinuousOn f (Ici 0) := by
    intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  have hmono (u : ℝ) (hpos : ∀ t ∈ Ioo 0 u, 0 < f t) :
      MonotoneOn f (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (hcont.mono (fun _ hx => hx.1)) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf t ht.1.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hle : a t ≤ b t := by
        by_contra! hlt
        have hnp : f t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-c * t)).le
            (sub_nonpos.mpr hlt.le)
        exact (hpos t ht).not_ge hnp
      rw [(hf t ht.1.le).deriv]
      calc
        0 ≤ Real.exp (-c * t) * ((b' t - a' t) - c * (b t - a t)) :=
          mul_nonneg (Real.exp_pos _).le
            (sub_nonneg.mpr (hcone t ht.1.le hle))
        _ = _ := by ring
  have hlower : ∀ T : ℝ, 0 ≤ T → f 0 ≤ f T :=
    cone_lower_bound f hcont hf0 hmono
  have hr : 0 < f 0 * (c / 2) := mul_pos hf0 (half_pos hc)
  obtain ⟨T, hT⟩ := exists_gt (max (0 : ℝ) (C / (f 0 * (c / 2))))
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT.le
  have hdiv : C / (f 0 * (c / 2)) < T :=
    lt_of_le_of_lt (le_max_right _ _) hT
  have hexp : c / 2 * T ≤ Real.exp (c / 2 * T) := by
    linarith only [Real.add_one_le_exp (c / 2 * T)]
  refine (lt_irrefl C) ?_
  calc
    C < T * (f 0 * (c / 2)) := (div_lt_iff₀ hr).mp hdiv
    _ = f 0 * (c / 2 * T) := by ring
    _ ≤ f 0 * Real.exp (c / 2 * T) :=
      mul_le_mul_of_nonneg_left hexp hf0.le
    _ ≤ f T * Real.exp (c / 2 * T) :=
      mul_le_mul_of_nonneg_right (hlower T hT0) (Real.exp_pos _).le
    _ ≤ (Real.exp (-c * T) * (C * Real.exp (c / 2 * T))) *
          Real.exp (c / 2 * T) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hslow T hT0) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = C * Real.exp (-c * T + c / 2 * T + c / 2 * T) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ = C := by
      rw [show -c * T + c / 2 * T + c / 2 * T = 0 by ring,
        Real.exp_zero, mul_one]

end ExactFluid.SlowCone
end
