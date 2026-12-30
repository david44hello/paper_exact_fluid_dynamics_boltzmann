-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Invariant
public import ExactFluid.Witness

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Thermal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coefficients in the centered collision invariants. -/
structure Coefficients (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : E →L[ℝ] ℝ
  b : E →L[ℝ] Velocity
  d : E →L[ℝ] ℝ

namespace Coefficients

variable (c : Coefficients E) (m : Maxwell)

def atVelocity (x : E) (v : Velocity) :=
  c.a x + inner ℝ (c.b x) (v - m.mean) + c.d x * ‖v-m.mean‖^2

def realizes (q : ℝ) (i : E →L[ℝ] Gas) : Prop :=
  ∀ x : E, ∀ᵐ z : Phase, density q (i x) z = m.value z.2 * c.atVelocity m x z.2

def bound := 1 + ‖c.a‖ + ‖c.b‖ + ‖c.d‖

theorem bound_pos : 0 < c.bound := by unfold bound; positivity

theorem sub (x y : E) (v : Velocity) :
    c.atVelocity m (x-y) v = c.atVelocity m x v - c.atVelocity m y v := by
  simp only [atVelocity,map_sub,inner_sub_left]
  ring

theorem estimate (x : E) (v : Velocity) :
    |c.atVelocity m x v| ≤ c.bound * ‖x‖ * (1 + ‖v-m.mean‖^2) := by
  let r := ‖v-m.mean‖
  have hr : 0 ≤ r := norm_nonneg _
  have h₁ : |c.a x| ≤ ‖c.a‖ * ‖x‖ := c.a.le_opNorm _
  have h₂ : |inner ℝ (c.b x) (v-m.mean)| ≤ ‖c.b‖ * ‖x‖ * r :=
    (norm_inner_le_norm (𝕜 := ℝ) (c.b x) (v-m.mean)).trans (mul_le_mul_of_nonneg_right (c.b.le_opNorm _) hr)
  have h₃ : |c.d x * r^2| ≤ ‖c.d‖ * ‖x‖ * r^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_right (c.d.le_opNorm _) (sq_nonneg _)
  unfold atVelocity bound
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  have h : r ≤ 1 + r^2 := by nlinarith [sq_nonneg (r-1/2)]
  have hg := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg c.b) (norm_nonneg x))
  change _ ≤ _ * _ * (1 + r^2)
  linarith only [hg, norm_nonneg x, mul_nonneg (norm_nonneg x) (sq_nonneg r),
    mul_nonneg (mul_nonneg (norm_nonneg c.a) (norm_nonneg x)) (sq_nonneg r),
    mul_nonneg (norm_nonneg c.d) (norm_nonneg x)]

end Coefficients

def amplitude (m : Maxwell) :=
  m.mass / (2 * Real.pi * m.temperature) ^ (3/2:ℝ)

theorem amplitude_pos (m : Maxwell) : 0 < amplitude m := by
  have := m.mass_pos
  have := m.temp_pos
  unfold amplitude
  positivity

theorem tail (m : Maxwell) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C > (0:ℝ), ∀ v : Velocity, Real.exp (-‖v-m.mean‖^2/(4*m.temperature)) *
      (1+‖v-m.mean‖^2)^2 * bracket v ^ q ≤ C := by
  let b := (4*m.temperature)⁻¹
  let K := 3 + 2*‖m.mean‖^2
  have hb : 0 < b := by have := m.temp_pos; unfold b; positivity
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨D,hD⟩ := MemoryPDE.pow_exp_bound (q/2+2) b hb
  refine ⟨Real.exp b * K^(q/2) * (|D| + 1),by positivity,?_⟩
  intro v
  let r := 1+‖v-m.mean‖^2
  have hr : 1 ≤ r := by unfold r; simp
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hdist := norm_le_norm_sub_add v m.mean
  have he : 1+‖v‖^2 ≤ K*r := by
    unfold K r
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdist 2, sq_nonneg (‖v-m.mean‖-‖m.mean‖),
      mul_nonneg (sq_nonneg ‖m.mean‖) (sq_nonneg ‖v-m.mean‖)]
  have hw : bracket v ^ q ≤ K^(q/2) * r^(q/2) := by
    rw [← Real.mul_rpow hk.le hr'.le]
    exact (MemoryPDE.poly_eq q v).trans_le (Real.rpow_le_rpow (by positivity) he (by positivity))
  have hx : Real.exp (-‖v-m.mean‖^2/(4*m.temperature)) = Real.exp b * Real.exp (-b*r) := by
    rw [← Real.exp_add]
    unfold b r
    congr 1
    ring
  rw [hx]
  apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
  have hh := mul_le_mul_of_nonneg_left ((hD r hr).trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one)))
    (show 0 ≤ Real.exp b * K^(q/2) by positivity)
  rw [Real.rpow_add hr',Real.rpow_two] at hh
  change _ * r^2 * _ ≤ _
  convert hh using 1
  ring

theorem only_equilibria {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {q δ γ : ℝ} {M : Gas}
    {h : E → Gas} {A : Box → E →ₗᵢ[ℝ] E} [CompleteSpace E]
    (hg : FluidGraph q M i P δ γ A h) (hi : ∀ x, P (i x) = x)
    (F : E → Gas) (h0 : F 0 = M) (hf : HasStrictFDerivAt F i 0)
    (hm : ∀ᶠ x in 𝓝 0, ∃ m, equilibrium q m (F x)) :
    ∃ δ' > (0:ℝ), δ' ≤ δ ∧ ∀ v ∈ graphSet M i h δ', ∃ m, equilibrium q m v := by
  obtain ⟨ε,hε,he⟩ := hg.equilibria
  let J := fun x => P (F x - M)
  have hd : HasStrictFDerivAt J (P.comp i) 0 :=
    P.hasStrictFDerivAt.comp 0 (hf.sub_const M)
  have hs : (P.comp i).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact fun x => ⟨x,hi x⟩
  have hJ : Filter.map J (𝓝 0) = 𝓝 0 := by
    rw [hd.map_nhds_eq_of_surj hs]
    simp [J,h0]
  have hnear : ∀ᶠ x in 𝓝 0, dist (F x) M < ε := by
    exact hf.hasFDerivAt.continuousAt.eventually (by rw [h0]; exact Metric.ball_mem_nhds _ hε)
  have hs' : ∀ᶠ y in 𝓝 (0:E), ∃ m, equilibrium q m (M + i y + h y) := by
    rw [← hJ]
    apply Filter.eventually_map.mpr
    filter_upwards [hm,hnear] with x hx hn
    obtain ⟨m,hx⟩ := hx
    have hv := ((Manifold.mem_iff hi hg.fast).mp (he m _ hx hn)).2
    refine ⟨m,?_⟩
    rw [show M + i (J x) + h (J x) = F x by unfold J; rw [← hv]; abel]
    exact hx
  obtain ⟨d,hp,hb⟩ := Metric.eventually_nhds_iff_ball.mp hs'
  refine ⟨min d δ,lt_min hp hg.radius,min_le_right _ _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hb x (Metric.ball_subset_ball (min_le_left _ _) hx)

end Thermal

end ExactFluid
end
