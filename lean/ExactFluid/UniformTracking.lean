-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Attraction

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Tracking

/-- Choose the tracking neighborhood only after the rate, graph and
linear constants. The free parameter t scales the data radius. -/
theorem small_radius {C K D ρ τ L : ℝ} (_hC : 0 < C) (_hK : 0 < K) (hD : 0 < D)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hL : C * L * C < 1/2) (p : ℝ) :
    ∃ t > (0:ℝ), t < τ ∧ C*t + K*t < ρ ∧ p*(C*t+K*t) < D ∧
      C*(C*t + 2*C*(K*t)) + C*L*C < 1/2 := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, t < τ := gt_mem_nhds hτ
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, C*t + K*t < ρ :=
    (show Continuous (fun t => C*t + K*t) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hρ))
  have h₃ : ∀ᶠ t : ℝ in 𝓝 0, p*(C*t + K*t) < D :=
    (show Continuous (fun t => p*(C*t+K*t)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hD))
  have h₄ : ∀ᶠ t : ℝ in 𝓝 0, C*(C*t + 2*C*(K*t)) + C*L*C < 1/2 :=
    (show Continuous (fun t => C*(C*t + 2*C*(K*t)) + C*L*C) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hL))
  have hall := (h₁.and (h₂.and (h₃.and h₄))).filter_mono (nhdsWithin_le_nhds
    (s := Ioi (0:ℝ)))
  exact (eventually_mem_nhdsWithin.and hall).exists

variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Quantitative response bounds for the linear estimates with the given rate.
The linear part of the source vanishes with the amplitude of F − M. -/
def boundedResponse (m : Maxwell) (q γ : ℝ) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (F : Orbit) (H Y : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (C r : ℝ) : Prop :=
  ∃ L : Response m q γ i P F H Y, ‖L.S‖ ≤ C ∧ ‖L.T‖ ≤ C ∧
    ‖L.originMap‖ ≤ C ∧ ‖L.A‖ ≤ C*r ∧ ‖L.B‖ ≤ C

/-- The threshold r is fixed simultaneously for all nearby solutions. -/
theorem uniform_attraction (m : Maxwell) (q γ : ℝ) (M : Gas) (i : E →L[ℝ] Gas)
    (P : Gas →L[ℝ] E) (h : E → Gas) (D δ C ρ τ : ℝ)
    (hg : 0 < γ) (hfast : ∀ x, P (h x) = 0) (hi : ∀ x, P (i x) = x)
    (hδ : 0 ≤ δ) (hD : 0 < D) (hC : 0 < C) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hL : C * δ * C < 1/2) (h0 : h 0 = 0)
    (hh : ∀ x y, ‖h x - h y‖ ≤ δ * ‖x-y‖)
    (hinv : invariantTube q M (graphSet M i h D) ρ)
    (hpos : ∀ g ∈ graphSet M i h D, nonnegative g)
    (stability : ∀ F, solution q F → dist (F 0) M < τ →
      ∀ t, ‖F t - M‖ ≤ C * dist (F 0) M)
    (R1 : ∀ U V, solution q U → solution q V → U 0 = V 0 → U = V)
    (back : ∀ U V, solution q U → onGraph (graphSet M i h D) U →
      solution q V → onGraph (graphSet M i h D) V →
      ∃ a B : ℝ, a < γ ∧ 0 ≤ B ∧
        ∀ t : ℝ≥0, dist (U 0) (V 0) ≤ B * Real.exp (a * t) * dist (U t) (V t))
    (linear : ∀ F, solution q F → dist (F 0) M < τ →
      boundedResponse m q γ i P F H Y C (dist (F 0) M)) :
    ∃ r > (0:ℝ), trackingNear q γ r M (graphSet M i h D) := by
  let K := 2 * (C * (δ * ‖P‖ + (1 + ‖i‖ * ‖P‖)))
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨r, hr, hτ', hρ', hP, hsm⟩ := small_radius hC hK hD hρ hτ hL ‖P‖
  refine ⟨r,hr,attraction (H:=H) (Y:=Y) m q γ r M i P h D δ (K*r) (C*r) hg hfast hi
    hδ (by positivity) h0 hh hP ?_ hpos ?_ R1 back ?_⟩
  · exact fun G hs hx hb => hinv G hs hx fun t => (hb t).trans hρ'.le
  · exact fun F hF hn t => (stability F hF (hn.trans hτ') t).trans
      (mul_le_mul_of_nonneg_left hn.le hC.le)
  · intro F hF hn
    obtain ⟨L,hS,hT,ho,ha,hb⟩ := linear F hF (hn.trans hτ')
    refine ⟨L,?_,?_⟩
    · calc
        _ ≤ C * (δ * ‖P‖ + (1 + ‖i‖ * ‖P‖)) * r := by gcongr
        _ = K * r / 2 := by unfold K; ring
    · apply le_trans _ hsm.le
      have hA := ha.trans (mul_le_mul_of_nonneg_left hn.le hC.le)
      gcongr

end Tracking

end ExactFluid
end
