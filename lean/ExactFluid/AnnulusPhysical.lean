-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveFlow
public import ExactFluid.OuterCutoff

@[expose] public section

noncomputable section
namespace ExactFluid.PositiveFlow.Model

open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
  {r : Rates} {A : Model q m M i P r} {L : Dynamics r P Gas}
  {T R d : ℝ} {u : ℝ → Gas}

/-! ## Lemma 2.4(ii)

The window bound is used only for projecting the equation. The small bound
on the source is applied at a single time, after differentiation.
-/

/-- The printed conclusion on each finite window, with the derivative's
existence explicit. The exceptional set is taken before the two norm tests. -/
def AnnularGrowth (A : Model q m M i P r) : Prop :=
  ∀ {T : ℝ} {u : ℝ → Gas}, 0 ≤ T → A.Physical T u →
    (∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) →
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → ‖slow M P u t‖ ∈ Icc (2*r.δ) (4*r.δ) →
      ‖fast M i P (u t)‖ ≤ r.δ →
      DifferentiableAt ℝ (fun s => ‖slow M P u s‖ ^ 2) t ∧
      2 * ‖slow M P u t‖ ^ 2 ≤ deriv (fun s => ‖slow M P u s‖ ^ 2) t

/-- A coarse estimate, valid even far from the equilibrium. -/
theorem bounded_noise (A : Model q m M i P r)
    (hb : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    BoundedPair M T u (A.noise u) := by
  obtain ⟨C,hC⟩ := hb
  let R := C + ‖M‖
  let b := ‖(2:ℝ)‖ * (‖i‖ * (‖P‖ * R))
  refine ⟨max R (‖A.Q‖ * R * R + A.κ * (‖A.J‖ * b)),fun t ht => ?_⟩
  have hf : ‖u t-M‖ ≤ R :=
    (norm_sub_le _ _).trans (add_le_add (hC t ht) le_rfl)
  have hx := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg P))
  have hρ : ‖rho M i (P (u t-M))‖ ≤ b := by
    have h := (lipschitzWith_negPart (α := Gas)).dist_le_mul
      (M + (2:ℝ) • i (P (u t-M))) M
    rw [negPart_eq_zero.mpr (equilibrium_nonneg A.eq), dist_zero_right,
      NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left, norm_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((i.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg i))) (norm_nonneg _))
  exact ⟨le_max_of_le_left hf, le_max_of_le_right
    (OuterCutoff.source_norm A.Q A.J (A.range _) hf hρ)⟩

/-- Absorb the damping into the source in the undamped projection, then
use compatibility of the two projections to recover the slow velocity. -/
theorem Physical.slow_integral (p : A.Physical T u) (D : A.Spectral L) (ht : 0 ≤ T)
    (hb : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    IntegralCurve T (slow M P u) (D.split.rate u) :=
  D.projected ht (fun _ _ => A.range _) (A.bounded_noise hb) (A.solves_iff.mp p.solves)

theorem Physical.slow_derivative [CompleteSpace E] (p : A.Physical T u)
    (D : A.Spectral L) (ht : 0 ≤ T)
    (hb : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ C) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt (slow M P u) (D.split.rate u t) t := by
  have eq := p.slow_integral D ht hb
  have hi := (eq T ⟨ht,le_rfl⟩).1.ae_hasDerivAt_integral
  rw [uIcc_of_le ht] at hi
  filter_upwards [hi, volume.ae_ne (0:ℝ), volume.ae_ne T] with t h h₀ hT
  intro hm
  refine ((h hm 0 ⟨le_rfl,ht⟩).const_add (slow M P u 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hm.1 (Ne.symm h₀))
    (lt_of_le_of_ne hm.2 hT)] with s hs
  exact (eq s hs).2

/-- The fast remainder is measured in Gas. This estimate only uses the
state being tested and does not impose a bound at neighboring times. -/
theorem annulus_bound {δ : ℝ} {g : Gas} (hx : ‖P (g-M)‖ ≤ 4*δ)
    (hz : ‖fast M i P g‖ ≤ δ) : ‖g-M‖ ≤ ‖i‖ * (4*δ) + δ := by
  have he : i (P (g-M)) + fast M i P g = g-M := by unfold fast; abel
  calc
    ‖g-M‖ ≤ ‖i (P (g-M))‖ + ‖fast M i P g‖ := by
      simpa only [he] using norm_add_le (i (P (g-M))) (fast M i P g)
    _ ≤ _ := add_le_add ((i.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg i))) hz

/-- Twice the restart radius in Sizes.box already includes the annulus. -/
theorem Sizes.annular_source {πs : Gas →L[ℝ] E} (h : A.Sizes πs R d)
    {g : Gas} (hx : ‖P (g-M)‖ ≤ 4*r.δ) (hz : ‖fast M i P g‖ ≤ r.δ) :
    ‖πs (A.source (g-M))‖ ≤ 2*r.δ := by
  have hf : ‖g-M‖ ≤ R := (annulus_bound hx hz).trans (by
    linarith only [h.box, r.δpos, mul_nonneg (norm_nonneg i) r.δpos.le])
  exact (πs.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (h.source hf) (norm_nonneg πs)).trans h.small)

theorem Spectral.annular_growth_of_source [CompleteSpace E] (D : A.Spectral L)
    (hs : ∀ g : Gas, ‖P (g-M)‖ ≤ 4*r.δ → ‖fast M i P g‖ ≤ r.δ →
      ‖D.πs (A.source (g-M))‖ ≤ 2*r.δ) : A.AnnularGrowth := by
  intro T u ht p hb
  filter_upwards [p.slow_derivative D ht hb] with t hd
  intro hm hx hz
  have hsq := (hd hm).norm_sq
  refine ⟨hsq.differentiableAt, ?_⟩
  rw [hsq.deriv]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  let x := slow M P u t
  let y := D.πs (A.noise u t)
  have hy : ‖y‖ ≤ ‖x‖ := (hs (u t) hx.2 hz).trans hx.1
  have hh : -⟪y,x⟫ ≤ ‖x‖ ^ 2 := by
    rw [sq]
    exact (neg_le_abs _).trans ((Real.norm_eq_abs _).ge.trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))))
  change ‖x‖ ^ 2 ≤ ⟪x, D.B x + A.θ x • x + y⟫
  rw [real_inner_comm, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, A.on _ hx.1]
  nlinarith only [D.adapted x, hh]

/-- Lemma 2.4(ii) at the very same radius as the numerical estimates. -/
theorem Spectral.annular_growth [CompleteSpace E] (D : A.Spectral L)
    (h : A.Sizes D.πs R d) : A.AnnularGrowth :=
  D.annular_growth_of_source fun _ hx hz => h.annular_source hx hz

/-- A single exceptional set for a path on an open or infinite lifespan.
Every time under consideration lies before the end of some bounded window.
Use rational endpoints so no uncountable intersection is needed. -/
theorem AnnularGrowth.locally (h : A.AnnularGrowth) (u : ℝ → Gas) :
    ∀ᵐ t : ℝ, 0 ≤ t →
      (∃ T > t, A.Physical T u ∧ ∃ C : ℝ, ∀ s ∈ Icc 0 T, ‖u s‖ ≤ C) →
      ‖slow M P u t‖ ∈ Icc (2*r.δ) (4*r.δ) → ‖fast M i P (u t)‖ ≤ r.δ →
      DifferentiableAt ℝ (fun s => ‖slow M P u s‖ ^ 2) t ∧
      2 * ‖slow M P u t‖ ^ 2 ≤ deriv (fun s => ‖slow M P u s‖ ^ 2) t := by
  let eligible (b : ℚ) := 0 ≤ (b:ℝ) ∧ A.Physical b u ∧
    ∃ C : ℝ, ∀ s ∈ Icc 0 (b:ℝ), ‖u s‖ ≤ C
  filter_upwards [ae_all_iff.mpr (fun b : {b : ℚ // eligible b} =>
    h b.property.1 b.property.2.1 b.property.2.2)] with t ht
  rintro ht₀ ⟨T,htT,p,C,hC⟩
  obtain ⟨b,htb,hbT⟩ := exists_rat_btwn htT
  have he : eligible b := ⟨ht₀.trans htb.le, p.restrict hbT.le, C,
    fun s hs => hC s ⟨hs.1,hs.2.trans hbT.le⟩⟩
  exact ht ⟨b,he⟩ ⟨ht₀,htb.le⟩

end ExactFluid.PositiveFlow.Model
end
