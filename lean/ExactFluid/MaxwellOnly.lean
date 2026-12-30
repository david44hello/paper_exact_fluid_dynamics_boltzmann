-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ThermalChart
public import ExactFluid.QuadraticShift
public import ExactFluid.ExpError
public import ExactFluid.TiltError
public import ExactFluid.StrictLimit

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Thermal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gas_weight {q : ℝ} (g : Gas) (z : Phase) :
    g z = density q g z * bracket z.2^q :=
  (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').symm

variable {q : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas}
    {P : Gas →L[ℝ] E} (c : Coefficients E)

theorem tilted (hq : 0 ≤ q) (hm : equilibrium q m M) :
    ∃ F : E → Gas, F 0 = M ∧
      ∀ᶠ x in 𝓝 0, (∃ m', equilibrium q m' (F x)) ∧
        ∀ᵐ z : Phase, density q (F x) z = m.value z.2 * Real.exp (c.atVelocity m x z.2) := by
  have ht := m.temp_pos
  have hs : ∀ᶠ x in 𝓝 0, c.d x < 1/(2*m.temperature) :=
    c.d.continuous.continuousAt.eventually
      (gt_mem_nhds (by rw [map_zero]; positivity))
  let good (x : E) (f : Gas) :=
    (∃ m', equilibrium q m' f) ∧
      ∀ᵐ z : Phase, density q f z = m.value z.2 * Real.exp (c.atVelocity m x z.2)
  have hgood (x : E) : ∃ f : Gas, (x = 0 → f = M) ∧
      (c.d x < 1/(2*m.temperature) → good x f) := by
    by_cases hx : x = 0
    · subst x
      refine ⟨M,fun _ => rfl,fun _ => ⟨⟨m,hm⟩,?_⟩⟩
      simpa [Coefficients.atVelocity,equilibrium] using hm
    by_cases hd : c.d x < 1/(2*m.temperature)
    · obtain ⟨T,ρ,hT,hρ,u,he⟩ := QuadraticShift.recenter m.temperature m.mass
        m.mean (c.a x) (c.b x) (c.d x) ht m.mass_pos hd
      let m' : Maxwell := ⟨ρ,u,T,hρ,hT⟩
      obtain ⟨f,hf,_⟩ := maxwell_realization m' hq
      refine ⟨f,fun he => (hx he).elim,fun _ => ⟨⟨m',hf⟩,?_⟩⟩
      filter_upwards [hf] with z hz
      exact hz.trans (he z.2).symm
    · exact ⟨M,fun _ => rfl,fun hd' => (hd hd').elim⟩
  choose F hF hF' using hgood
  exact ⟨F,hF 0 rfl,hs.mono hF'⟩

theorem differentiable_tilt (hq : 0 ≤ q) (hm : equilibrium q m M) (hr : c.realizes m q i) :
    ∃ F : E → Gas, F 0 = M ∧ HasStrictFDerivAt F i 0 ∧
      ∀ᶠ x in 𝓝 0, ∃ m', equilibrium q m' (F x) := by
  obtain ⟨F,hF,hgood⟩ := tilted c hq hm
  refine ⟨F,hF,?_,hgood.mono fun x hx => hx.1⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff_ball.mp hgood
  obtain ⟨B,hB,htail⟩ := tail m hq
  have ht := m.temp_pos
  have hd := c.bound_pos
  have ha := amplitude_pos m
  let r := min (δ/2) ((1/(4*m.temperature))/(2*c.bound))
  have hb (x : E) (hx : ‖x‖ ≤ r) := (hball x (show x ∈ Metric.ball (0:E) δ by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hδ))).2
  let C := amplitude m * Real.exp (1/(4*m.temperature)) * B * c.bound^2
  have hC : 0 < C := by unfold C; positivity
  apply StrictLimit.strict F i C r hC (by unfold r; positivity)
  intro x y hx hy
  have hsum : c.bound * (‖x‖+‖y‖) ≤ 1/(4*m.temperature) := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 2*c.bound)).mp (hx.trans (min_le_right _ _))
    have h₂ := (le_div_iff₀ (by positivity : 0 < 2*c.bound)).mp (hy.trans (min_le_right _ _))
    linarith
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [hb x hx,hb y hy,hr (x-y),Lp.coeFn_sub (F x) (F y),
    Lp.coeFn_sub (F x - F y) (i (x-y))] with z hx' hy' hi hs he
  rw [he,Pi.sub_apply,hs,Pi.sub_apply,gas_weight (q:=q) (F x),gas_weight (q:=q) (F y),
    gas_weight (q:=q) (i (x-y)),hx',hy',hi,c.sub]
  let v := z.2
  let a := c.atVelocity m x v
  let b := c.atVelocity m y v
  have hdiff : |a-b| ≤ c.bound * ‖x-y‖ * (1+‖v-m.mean‖^2) := by
    simpa only [c.sub] using c.estimate m (x-y) v
  have hb' : 0 < bracket v ^ q := Real.rpow_pos_of_pos (bracket_pos v) _
  have her := TiltError.error a b ‖v-m.mean‖ (amplitude m) c.bound m.temperature
    ‖x‖ ‖y‖ ‖x-y‖ hd ht (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    ha.le (c.estimate m x v) (c.estimate m y v) hdiff hsum ExpError.exp_error
  rw [← sub_mul,← sub_mul,← mul_sub,← mul_sub,Real.norm_eq_abs,abs_mul,
    abs_of_pos hb',abs_mul,abs_of_pos (m.value_pos v)]
  apply (mul_le_mul_of_nonneg_right her hb'.le).trans
  have hmain := mul_le_mul_of_nonneg_left (htail v)
    (show 0 ≤ amplitude m * Real.exp (1/(4*m.temperature)) * c.bound^2 *
      (‖x‖+‖y‖) * ‖x-y‖ by positivity)
  unfold C
  linarith only [hmain]

/-- Remark 2.8. If the slow vectors consist of the conserved Gaussian
polynomials only, an open neighborhood of the graph consists of Maxwellians. -/
theorem maxwellians_only [FiniteDimensional ℝ E] {δ γ : ℝ}
    {A : Box → E →ₗᵢ[ℝ] E} {h : E → Gas}
    (hq : 6 < q) (hm : equilibrium q m M) (hr : c.realizes m q i)
    (hg : FluidGraph q M i P δ γ A h) (hi : ∀ x, P (i x) = x) :
    ∃ d > (0:ℝ), d ≤ δ ∧ ∀ v ∈ graphSet M i h d, ∃ m', equilibrium q m' v := by
  obtain ⟨F,h0,hf,he⟩ := differentiable_tilt c (by linarith : 0 ≤ q) hm hr
  exact only_equilibria hg hi F h0 hf he

end Thermal

end ExactFluid
end
