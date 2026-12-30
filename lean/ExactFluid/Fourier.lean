-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Coordinates
public import ExactFluid.FiniteModes
public import ExactFluid.EnergyGap
public import ExactFluid.SlowCone
public import ExactFluid.MomentCone

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Fluid

def momentAt (q : ℝ) (g : Gas) (k : Wave) (j : Fin 5) : ℂ :=
  ∫ z : Phase, character k z.1 * (invariantTest z.2 j * density q g z : ℝ)

structure Constants where
  C : ℝ
  c : ℝ
  d : ℝ
  gap : ℝ
  Cpos : 0 < C
  cpos : 0 < c
  dpos : 0 < d
  gap_pos : 0 < gap

/-- The estimates for one normalized eigenvector. Here r = |λ| + |ℓ|,
a is the norm of the macroscopic part and e the weighted microscopic norm. -/
def spectralEstimate (p : Constants) (ℓ cutoff : ℝ) : Prop :=
  ∃ a e r rate : ℝ, 0 ≤ a ∧ 0 ≤ e ∧ ℓ ≤ r ∧ 1 ≤ a + p.C * e ∧
    r * a ≤ p.C * (1+r) * e ∧ p.c * e^2 ≤ rate ∧ rate < cutoff

/-- Squared norms in reversed time, for each slow Fourier coefficient.
The spectral growth estimate uses the gap between the cutoff and gap/4. -/
def backwardEstimate (c : ℝ) (macroscopicZero : Prop) : Prop :=
  ∃ (a b a' b' : ℝ → ℝ) (η C : ℝ), 0 ≤ η ∧ 4*η ≤ c ∧
    (∀ t ≥ 0, 0 ≤ a t) ∧ (∀ t ≥ 0, 0 ≤ b t) ∧
    (∀ t ≥ 0, HasDerivAt a (a' t) t) ∧ (∀ t ≥ 0, HasDerivAt b (b' t) t) ∧
    (macroscopicZero → a 0 = 0) ∧ 0 < b 0 + a 0 ∧
    (∀ t ≥ 0, 2*c*b t - 2*η*Real.sqrt (a t * b t) ≤ b' t) ∧
    (∀ t ≥ 0, |a' t| ≤ 2*η*Real.sqrt (a t*b t)) ∧
    ∀ t ≥ 0, b t - a t ≤ C * Real.exp (c/2 * t)

theorem backward_contradiction {c : ℝ} (hc : 0 < c) : ¬ backwardEstimate c True := by
  rintro ⟨a,b,a',b',η,C,hη,hsmall,ha,hb,ha',hb',hz,hp,hd,he,hsl⟩
  apply SlowCone.impossible a b a' b' c C hc ha' hb' _ _ hsl
  · simpa [hz trivial] using hp
  · exact MomentCone.macro_exclusion a b a' b' c η hc hη hsmall ha hb hd he

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure SlowEstimates (p : Constants) (q ρ γ : ℝ) (i : E →L[ℝ] Gas) : Prop where
  unique : ∀ x, (∀ k, ¬ active q (i x) k) → x = 0
  spectrum : ∀ x k, active q (i x) k →
    spectralEstimate p (FiniteModes.size k / ρ) (γ / ρ)
  reversed : ∀ x k, active q (i x) k → FiniteModes.size k / ρ < p.d →
    γ / ρ ≤ p.gap / 4 →
    backwardEstimate p.gap (∀ j, momentAt q (i x) k j = 0)

/-- Low frequency selection and injectivity from the spectral and energy estimates.
The constant is chosen before the mass. -/
theorem finite_recovery (p : Constants) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (q γ : ℝ) (i : E →L[ℝ] Gas),
      γ ≤ cStar * ρ → SlowEstimates p q ρ γ i →
      (∀ x k, active q (i x) k → k ∈ K) ∧
      ∀ J : Gas →L[ℝ] Fields K, (∀ g, J g = moments q K g) →
        Function.Injective (J.comp i) := by
  obtain ⟨c₂,hc₂,hlarge⟩ := EnergyGap.spectral_gap p.C p.c p.d p.Cpos p.cpos p.dpos
  refine ⟨min (p.gap/4) c₂, lt_min (div_pos p.gap_pos (by norm_num)) hc₂, ?_⟩
  intro ρ hρ
  obtain ⟨K,hK⟩ := FiniteModes.modes (p.d * ρ)
  refine ⟨K, ?_⟩
  intro E _ _ q γ i hcut H
  have ht := (div_le_iff₀ hρ).mpr hcut
  have hsmall (x : E) (k : Wave) (ha : active q (i x) k) : FiniteModes.size k / ρ < p.d := by
    by_contra! hn
    obtain ⟨a,e,r,y,h1,h2,h3,h4,h5,h6,h7⟩ := H.spectrum x k ha
    exact (not_lt.mpr (hlarge a e r y h1 h2 (hn.trans h3) h4 h5 h6))
      (h7.trans_le (ht.trans (min_le_right _ _)))
  have hs (x : E) (k : Wave) (ha : active q (i x) k) :=
    hK k ((div_lt_iff₀ hρ).mp (hsmall x k ha))
  refine ⟨hs, ?_⟩
  intro J hJ x y hxy
  apply sub_eq_zero.mp
  apply H.unique
  intro k ha
  have hj : moments q K (i (x-y)) = 0 := by
    rw [← hJ, map_sub, map_sub]
    exact sub_eq_zero.mpr hxy
  have hzero : ∀ j, momentAt q (i (x-y)) k j = 0 :=
    fun j => congrFun (congrFun hj ⟨k,hs _ k ha⟩) j
  have hrev := H.reversed _ _ ha (hsmall _ _ ha) (ht.trans (min_le_left _ _))
  rw [eq_true hzero] at hrev
  exact backward_contradiction p.gap_pos hrev

end Fluid

end ExactFluid
end
