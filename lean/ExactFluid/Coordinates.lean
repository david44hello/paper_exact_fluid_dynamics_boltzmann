-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Planar
public import ExactFluid.SlowInjective
public import ExactFluid.FluidInverse

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def conserves (q : ℝ) (K : Finset Wave) (F : Orbit) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun s : ℝ => moments q K (F s.toNNReal))
      (flux q K (F t.toNNReal)) (Ici 0) t

theorem inverse_graph (M : Gas) (i : E →L[ℝ] Gas) (h : E → Gas)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J : Gas →L[ℝ] W) (D : W →L[ℝ] E) (δ L : ℝ)
    (hleft : ∀ x, D (J (i x)) = x)
    (hL : 0 ≤ L)
    (hh : ∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
      ‖h x - h y‖ ≤ L * ‖x - y‖)
    (hsmall : ‖D‖ * ‖J‖ * L ≤ 1/2) :
    ∀ g ∈ graphSet M i h δ, ∀ f ∈ graphSet M i h δ,
      ‖g-f‖ ≤ 2*(‖i‖+L) * ‖D (J g) - D (J f)‖ ∧
      ‖g-f‖ ≤ 2*(‖i‖+L) * ‖D‖ * ‖J g - J f‖ := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨h₁, h₂⟩ := FluidInverse.inverse_estimate i J D h _ M hleft L hh hsmall x hx y hy
  refine ⟨?_,h₂⟩
  dsimp only at *
  calc
    _ ≤ (‖i‖+L)*‖x-y‖ := by
      rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← map_sub, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (i.le_opNorm _) (hh x hx y hy))
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ‖i‖+L)).trans_eq (by ring)

/-- Proposition 2.7 after injectivity on E. The choice of D comes before
the graph and hence before the final choice of its radius. -/
theorem fluid_coordinates [FiniteDimensional ℝ E] (q : ℝ) (K : Finset Wave)
    (i : E →L[ℝ] Gas) (J Φ : Gas →L[ℝ] Fields K) (hJ : ∀ g, J g = moments q K g)
    (hΦ : ∀ g, Φ g = flux q K g)
    (hj : Function.Injective (J.comp i))
    (conservation : ∀ G, solution q G → conserves q K G) :
    ∃ D : Fields K →L[ℝ] E, (∀ x, D (J (i x)) = x) ∧
      ∀ (M : Gas) (h : E → Gas) (δ L : ℝ), 0 ≤ L →
        (∀ x ∈ Metric.ball (0:E) δ, ∀ y ∈ Metric.ball (0:E) δ,
          ‖h x - h y‖ ≤ L * ‖x - y‖) →
        ‖D‖ * ‖J‖ * L ≤ 1/2 → closedLaw q (graphSet M i h δ) K D := by
  classical
  obtain ⟨D, hd⟩ := SlowInjective.recover (J.comp i) hj
  refine ⟨D, hd, ?_⟩
  intro M h δ L hL hh hsmall
  let S := graphSet M i h δ
  let π := fun g => D (moments q K g)
  let R := Function.invFunOn π S
  have hb := inverse_graph M i h J D δ L hd hL hh hsmall
  have hin : InjOn π S := by
    intro g hg f hf he
    have hj' : D (J g) = D (J f) := by rw [hJ, hJ]; exact he
    have hgf := (hb g hg f hf).1
    rw [hj',sub_self,norm_zero,mul_zero] at hgf
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgf)
  have hR : ∀ g ∈ S, R (π g) = g := hin.leftInvOn_invFunOn
  let V := fun x => D (flux q K (R x))
  let C := 2*(‖i‖+L)
  let B := max (C * ‖D‖) (‖D‖ * ‖Φ‖ * C)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨R,V,B,(mul_nonneg hC (norm_nonneg D)).trans (le_max_left _ _),hR,?_,
    fun _ => rfl,?_,?_⟩
  · intro g hg f hf
    have hh' := (hb g hg f hf).2
    rw [hJ,hJ] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨f,hf,rfl⟩
    change ‖D (flux q K (R (π g))) - D (flux q K (R (π f)))‖ ≤ B * ‖π g - π f‖
    rw [hR g hg, hR f hf, ← hΦ, ← hΦ, ← map_sub, ← map_sub]
    have hi := (hb g hg f hf).1
    rw [hJ,hJ] at hi
    calc
      _ ≤ ‖D‖ * ‖Φ (g-f)‖ := D.le_opNorm _
      _ ≤ ‖D‖ * (‖Φ‖ * ‖g-f‖) := mul_le_mul_of_nonneg_left (Φ.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖D‖ * (‖Φ‖ * (C * ‖π g - π f‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · intro G sol mem t ht
    change HasDerivWithinAt (fun s : ℝ => D (moments q K (G s.toNNReal)))
      (D (flux q K (R (π (G t.toNNReal))))) (Ici 0) t
    rw [hR _ (mem _)]
    exact D.hasFDerivAt.comp_hasDerivWithinAt t (conservation G sol t ht)

end ExactFluid
end
