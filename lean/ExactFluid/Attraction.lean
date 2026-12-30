-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Tracking

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Tracking

variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Signed invariance is needed before positivity is known for a partner. -/
def invariantTube (q : ℝ) (M : Gas) (S : Set Gas) (r : ℝ) : Prop :=
  ∀ G : Orbit, signedMild q G → G 0 ∈ S → (∀ t, ‖G t - M‖ ≤ r) → onGraph S G

theorem Response.partner_exists {m : Maxwell} {q γ : ℝ} {i : E →L[ℝ] Gas}
    {P : Gas →L[ℝ] E} {F : Orbit} (L : Response m q γ i P F H Y)
    (M : Gas) (h : E → Gas) (D δ R b : ℝ)
    (hF : solution q F) (hg : 0 < γ) (hb : ∀ t, ‖F t - M‖ ≤ b)
    (hfast : ∀ x, P (h x) = 0) (hi : ∀ x, P (i x) = x)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hh : ∀ x y, ‖h x - h y‖ ≤ δ * ‖x-y‖)
    (hinit : ‖L.T (h (P (F 0 - M)) - fast i P (F 0 - M))‖ ≤ R/2)
    (hs : ‖L.S‖ * (‖L.A‖ + 2 * ‖L.B‖ * R) + ‖L.T‖ * δ * ‖L.originMap‖ ≤ 1/2)
    (hsmall : ‖P‖ * (b+R) < D)
    (hinv : invariantTube q M (graphSet M i h D) (b+R))
    (hpos : ∀ g ∈ graphSet M i h D, nonnegative g) :
    ∃ G, partner q γ (graphSet M i h D) F G := by
  obtain ⟨x,hx,hcorr,h0⟩ := L.find_correction M h hF hfast hi δ R hδ hR hh hinit hs
  let G := F + L.path x
  have hb' (t) : ‖G t - M‖ ≤ b + R := by
    rw [show G t - M = F t - M + L.path x t by
      unfold G; simp only [Pi.add_apply]; abel]
    exact (norm_add_le _ _).trans (add_le_add (hb t) (L.uniform hg.le x hx t))
  have hG0 : G 0 ∈ graphSet M i h D := by
    refine ⟨P (G 0-M), ?_, ?_⟩
    · rw [Metric.mem_ball,dist_zero_right]
      exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb' 0) (norm_nonneg _))).trans_lt hsmall
    · change G 0 - M - i (P (G 0 - M)) = h (P (G 0 - M)) at h0
      dsimp only
      rw [← h0]
      abel
  have hstay := hinv G hcorr.add hG0 hb'
  exact ⟨G,hcorr.add.to_solution (fun t => hpos _ (hstay t)) M (b+R) hb',hstay,L.follows x⟩

omit [CompleteSpace H] in
/-- Initial fast datum estimate, in terms of the given solution alone. -/
theorem initial_bound (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (T : Gas →L[ℝ] H)
    (h : E → Gas) (h0 : h 0 = 0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hh : ∀ x y, ‖h x - h y‖ ≤ δ * ‖x-y‖) (u : Gas) :
    ‖T (h (P u) - fast i P u)‖ ≤ ‖T‖ * (δ * ‖P‖ + (1 + ‖i‖ * ‖P‖)) * ‖u‖ := by
  have hv := hh (P u) 0
  rw [h0,sub_zero,sub_zero] at hv
  apply (T.le_opNorm _).trans
  rw [mul_assoc,add_mul,add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
  apply (norm_sub_le _ _).trans
  refine add_le_add (hv.trans ?_) ((norm_sub_le _ _).trans (add_le_add le_rfl ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm _) hδ
  · rw [mul_assoc]
    exact (i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _))

/-- Theorem 2.1(iii), conditional on the quantitative linear estimates,
the forward graph properties and local stability. -/
theorem attraction (m : Maxwell) (q γ r : ℝ) (M : Gas) (i : E →L[ℝ] Gas)
    (P : Gas →L[ℝ] E) (h : E → Gas) (D δ R b : ℝ)
    (hg : 0 < γ) (hfast : ∀ x, P (h x) = 0) (hi : ∀ x, P (i x) = x)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (h0 : h 0 = 0)
    (hh : ∀ x y, ‖h x - h y‖ ≤ δ * ‖x-y‖)
    (hsmall : ‖P‖ * (b+R) < D)
    (hinv : invariantTube q M (graphSet M i h D) (b+R))
    (hpos : ∀ g ∈ graphSet M i h D, nonnegative g)
    (stability : ∀ F, solution q F → dist (F 0) M < r → ∀ t, ‖F t - M‖ ≤ b)
    (R1 : ∀ U V, solution q U → solution q V → U 0 = V 0 → U = V)
    (back : ∀ U V, solution q U → onGraph (graphSet M i h D) U →
      solution q V → onGraph (graphSet M i h D) V →
      ∃ a C : ℝ, a < γ ∧ 0 ≤ C ∧
        ∀ t : ℝ≥0, dist (U 0) (V 0) ≤ C * Real.exp (a * t) * dist (U t) (V t))
    (linear : ∀ F, solution q F → dist (F 0) M < r →
      ∃ L : Response m q γ i P F H Y,
        ‖L.T‖ * (δ * ‖P‖ + (1 + ‖i‖ * ‖P‖)) * r ≤ R/2 ∧
        ‖L.S‖ * (‖L.A‖ + 2 * ‖L.B‖ * R) + ‖L.T‖ * δ * ‖L.originMap‖ ≤ 1/2) :
    trackingNear q γ r M (graphSet M i h D) := by
  intro F hF hnear
  obtain ⟨L,hT,hS⟩ := linear F hF hnear
  have hinit := initial_bound i P L.T h h0 δ hδ hh (F 0-M)
  rw [dist_eq_norm] at hnear
  have he := (hinit.trans (mul_le_mul_of_nonneg_left hnear.le (by positivity))).trans hT
  rw [← dist_eq_norm] at hnear
  obtain ⟨G,hG⟩ := L.partner_exists M h D δ R b hF hg (stability F hF hnear)
    hfast hi hδ hR hh he hS hsmall hinv hpos
  exact ⟨G,hG,fun J hj => unique J G hj hG R1 back⟩

end Tracking

end ExactFluid
end
