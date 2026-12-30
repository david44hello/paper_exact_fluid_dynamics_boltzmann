-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedKernel

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Spatially localized L² in translated, Maxwellian-conjugated coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


abbrev Y := Lp ℝ 2 (volume : Measure Point)

/-- In the paper the spatial exponent of the squared norm is 2ε. -/
def ρ (ε : ℝ) (p : Point) := Real.exp (-ε * ‖p.1‖) * (1 / poly 2 p.2)

@[fun_prop] theorem ρ_meas (ε : ℝ) : Measurable (ρ ε) := by unfold ρ; fun_prop

theorem ρ_pos (ε : ℝ) (p : Point) : 0 < ρ ε p :=
  mul_pos (Real.exp_pos _) (one_div_pos.mpr (poly_pos _ _))

theorem vel_int : Integrable (fun v : Velocity => (1 / poly 2 v)^2) := by
  have hd : (Module.finrank ℝ Velocity : ℝ) < 4 := by simp [Velocity]; norm_num
  refine (integrable_rpow_neg_one_add_norm_sq (μ := volume) hd).congr ?_
  filter_upwards with v
  rw [poly_eq, show (-4:ℝ)/2 = -2 by norm_num, Real.rpow_neg (by positivity)]
  norm_num

theorem spatial_int {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x : Velocity => Real.exp (-ε * ‖x‖)^2) := by
  obtain ⟨D,hD⟩ := pow_exp_bound 4 (2*ε) (by positivity)
  have hd : (Module.finrank ℝ Velocity : ℝ) < 4 := by simp [Velocity]; norm_num
  refine ((integrable_one_add_norm (μ := volume) hd).const_mul
    (Real.exp (2*ε) * D)).mono' (by fun_prop) ?_
  filter_upwards with x
  have hr : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left (hD (1+‖x‖) hr) (Real.exp_pos (2*ε)).le using 1
  rw [sq, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  ring_nf

theorem ρ_mem {ε : ℝ} (hε : 0 < ε) : MemLp (ρ ε) 2 (volume : Measure Point) := by
  apply (memLp_two_iff_integrable_sq (ρ_meas ε).aestronglyMeasurable).mpr
  simpa only [ρ, mul_pow] using! (spatial_int hε).mul_prod vel_int

def shiftY (ε : ℝ) (x : Velocity) (g : Density) (p : Point) :=
  ρ ε p * g (x + p.1,p.2)

theorem shift_mem {ε : ℝ} (hε : 0 < ε) (x : Velocity) {g : Density}
    (hg : Measurable g) {A : ℝ} (h : ∀ z, |g z| ≤ A) :
    MemLp (shiftY ε x g) 2 (volume : Measure Point) := by
  refine ((ρ_mem hε).mul_const A).mono' ((ρ_meas ε).mul (hg.comp ((measurable_const.add measurable_fst).prodMk measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs, shiftY, abs_mul, abs_of_pos (ρ_pos _ _)]
  exact mul_le_mul_of_nonneg_left (h _) (ρ_pos _ _).le

theorem Y_bound {ε A : ℝ} (hε : 0 < ε) {x : Velocity} {g : Density} {y : Y}
    (he : ⇑y =ᵐ[volume] shiftY ε x g) (ha : 0 ≤ A) (h : ∀ z, |g z| ≤ A) :
    ‖y‖ ≤ A * ‖(ρ_mem hε).toLp _‖ := by
  rw [← Real.norm_of_nonneg ha, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he, Lp.coeFn_smul A ((ρ_mem hε).toLp _), (ρ_mem hε).coeFn_toLp]
    with p hp hs hr
  rw [hp, hs, Pi.smul_apply, hr, shiftY, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_nonneg ha, mul_comm A]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

/-- A positive scalar test for the inner kernel. This L¹ average avoids any
need to evaluate Y elements at individual spatial points. -/
def mass (ε : ℝ) (x : Velocity) (g : Density) (y : Velocity) :=
  ∫ u, |g (x+y,u)| * (ρ ε (y,u))^2

theorem mass_nonneg (ε : ℝ) (x : Velocity) (g : Density) (y : Velocity) :
    0 ≤ mass ε x g y := integral_nonneg fun _ => by positivity

theorem mass_bound {ε : ℝ} (hε : 0 < ε) {x : Velocity} {g : Density} {y : Y}
    (he : ⇑y =ᵐ[volume] shiftY ε x g) :
    Integrable (mass ε x g) ∧
    (∫ u, mass ε x g u) ≤ ‖y‖ * ‖(ρ_mem hε).toLp _‖ := by
  let a : Y := (Lp.memLp y).norm.toLp _
  let b : Y := (ρ_mem hε).toLp _
  have heq : (fun p => ⟪a p, b p⟫) =ᵐ[volume]
      fun p : Point => |g (x+p.1,p.2)| * (ρ ε p)^2 := by
    filter_upwards [(Lp.memLp y).norm.coeFn_toLp, (ρ_mem hε).coeFn_toLp, he] with p ha hb hp
    change a p = ‖y p‖ at ha
    change b p = ρ ε p at hb
    rw [ha, hb, hp, shiftY, Real.norm_eq_abs, abs_mul, abs_of_pos (ρ_pos _ _), Real.inner_apply]
    ring
  have hi := (L2.integrable_inner (𝕜 := ℝ) a b).congr heq
  have ha : ‖a‖ ≤ ‖y‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp y).norm.coeFn_toLp] with p hp
    change a p = ‖y p‖ at hp
    rw [hp, norm_norm]
  refine ⟨hi.integral_prod_left, ?_⟩
  have hb := (real_inner_le_norm a b).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg b))
  rw [L2.inner_def, integral_congr_ae heq] at hb
  exact (integral_prod _ hi).symm.le.trans hb

variable {m : Maxwell}

/-- A pointwise realization of the bounded perturbation series. Local
boundedness here is only on each finite time interval, for each datum.
The parameter clause refers to Borel families, with no separability in X. -/
structure Evolution (K : Kernel m) where
  S : Density → ℝ → Density
  measurable : ∀ g, Measurable g → (∃ A, ∀ z, |g z| ≤ A) →
    Measurable (Function.uncurry (S g))
  family : ∀ f : History, Measurable f → (∃ A, ∀ p, |f p| ≤ A) →
    Measurable (fun a : ℝ × ℝ × Point => S (fun z => f (a.1,z)) a.2.1 a.2.2)
  bounded : ∀ g, Measurable g → (∃ A, ∀ z, |g z| ≤ A) →
    ∀ T ≥ (0:ℝ), ∃ C, ∀ t ∈ Icc 0 T, ∀ z, |S g t z| ≤ C
  duhamel : ∀ g, Measurable g → (∃ A, ∀ z, |g z| ≤ A) →
    ∀ t ≥ (0:ℝ), ∀ z, S g t z = weight (nu m z.2) t 0 * g (flow (-t) z) +
      ∫ r in (0:ℝ)..t, weight (nu m z.2) t r * gainX K (S g r) (flow (r-t) z)

/-- Classical Gaussian semigroup data at a fixed spatial exponent.
All operators act in translated Y coordinates. On the common invariant
domain, T is conjugated transport, L the linearized collision, P the
orthogonal macroscopic projection and N multiplication by √ν. Only
their static quadratic form estimates are required. The last identity
fixes the dynamics on the concrete X data independently of the center. -/
structure LocalFlow {K : Kernel m} (E : Evolution K) (c C α β ε : ℝ) where
  U : ℝ → Y →L[ℝ] Y
  zero : ∀ y, U 0 y = y
  add : ∀ s ≥ 0, ∀ t ≥ 0, ∀ y, U (s+t) y = U s (U t y)
  continuous : ∀ y, ContinuousOn (fun t => U t y) (Ici 0)
  dom : Set Y
  dense : Dense dom
  invariant : ∀ y ∈ dom, ∀ t ≥ 0, U t y ∈ dom
  T : Y → Y
  L : Y → Y
  P : Y → Y
  N : Y → Y
  generator : ∀ y ∈ dom, ∀ t ≥ 0, HasDerivWithinAt (fun s => U s y)
    (T (U t y) + L (U t y) - P (U t y)) (Ici 0) t
  frequency : ∀ y ∈ dom, α * ‖y‖^2 ≤ ‖N y‖^2
  linear : ∀ y ∈ dom, N (y - P y) = N y - N (P y)
  finite_dim : ∀ y ∈ dom, ‖N (P y)‖^2 ≤ C * ‖P y‖^2
  orthogonal : ∀ y ∈ dom, ⟪y, P y⟫ = ‖P y‖^2
  grad : ∀ y ∈ dom, c * ‖N (y - P y)‖^2 ≤ -⟪y, L y⟫
  transport : ∀ y ∈ dom, 2 * ⟪y, T y⟫ ≤ β * ε * ‖N y‖^2
  compatible : ∀ g, Measurable g → (∃ A, ∀ z, |g z| ≤ A) →
    ∀ x y, ⇑(y : Y) =ᵐ[volume] shiftY ε x g →
      ∀ t ≥ 0, ⇑(U t y) =ᵐ[volume] shiftY ε x (E.S g t)

/-- The constants in the static estimates are independent of small ε. -/
structure Gaussian {K : Kernel m} (E : Evolution K) where
  c : ℝ
  C : ℝ
  α : ℝ
  β : ℝ
  ε₀ : ℝ
  gap_pos : 0 < c
  macro_pos : 0 < C
  lower_pos : 0 < α
  transport_pos : 0 < β
  radius : 0 < ε₀
  localFlow : ∀ ε > 0, ε ≤ ε₀ → LocalFlow E c C α β ε

variable {K : Kernel m} {E : Evolution K} {c C α β ε : ℝ}

def LocalFlow.energy (U : LocalFlow E c C α β ε) {y : Y} (hy : y ∈ U.dom) :
    Damped.Energy c C α where
  E t := ‖U.U t y‖^2
  dE t := 2 * ⟪U.U t y, U.T (U.U t y) + U.L (U.U t y) - U.P (U.U t y)⟫
  W t := ‖U.N (U.U t y)‖^2
  X t := ‖U.N (U.U t y - U.P (U.U t y))‖^2
  Y t := ‖U.N (U.P (U.U t y))‖^2
  P t := ‖U.P (U.U t y)‖^2
  D t := -⟪U.U t y, U.L (U.U t y)⟫
  derivative t ht := (U.generator y hy t ht).norm_sq
  lower t ht := U.frequency _ (U.invariant y hy t ht)
  nonneg _ _ := sq_nonneg _
  micro _ _ := sq_nonneg _
  macro_energy _ _ := sq_nonneg _
  split t ht := by
    rw [U.linear _ (U.invariant y hy t ht)]
    have h := norm_le_norm_sub_add (U.N (U.U t y)) (U.N (U.P (U.U t y)))
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,
      sq_nonneg (‖U.N (U.U t y) - U.N (U.P (U.U t y))‖ - ‖U.N (U.P (U.U t y))‖)]
  dim t ht := U.finite_dim _ (U.invariant y hy t ht)
  coercivity t ht := U.grad _ (U.invariant y hy t ht)

theorem Gaussian.local_decay (G : Gaussian E) :
    ∃ ε₁ > (0:ℝ), ∃ l > (0:ℝ), ∀ ε > 0, ε ≤ ε₁ →
      ∃ U : LocalFlow E G.c G.C G.α G.β ε, ∀ y t, 0 ≤ t →
        ‖U.U t y‖ ≤ Real.exp (-l*t) * ‖y‖ := by
  obtain ⟨η,hη,l,hl,h⟩ := Damped.weighted_energy G.gap_pos G.macro_pos G.lower_pos
  have hb := G.transport_pos
  refine ⟨min G.ε₀ (η / G.β), lt_min G.radius (div_pos hη hb), l,hl,?_⟩
  intro ε hε hsmall
  let U := G.localFlow ε hε (le_min_iff.mp hsmall).1
  have hs := (le_div_iff₀' hb).mp (le_min_iff.mp hsmall).2
  refine ⟨U,fun y t ht => ?_⟩
  have hclosed : IsClosed {z : Y | ‖U.U t z‖ ≤ Real.exp (-l*t) * ‖z‖} :=
    isClosed_le (U.U t).continuous.norm (continuous_const.mul continuous_norm)
  apply closure_minimal _ hclosed (U.dense y)
  intro z hz
  have hd (s : ℝ) (hs' : 0 ≤ s) : (U.energy hz).dE s ≤
      η * (U.energy hz).W s - 2*((U.energy hz).D s + (U.energy hz).P s) := by
    have hv := U.invariant z hz s hs'
    simp only [LocalFlow.energy, inner_sub_right, inner_add_right, U.orthogonal _ hv]
    linarith only [(U.transport _ hv).trans
      (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖U.N (U.U s z)‖))]
  change ‖U.U t z‖ ≤ _
  simpa only [LocalFlow.energy, Real.sqrt_sq (norm_nonneg _), U.zero] using h (U.energy hz) hd t ht

/-- The positive test mass has a uniform exponential estimate about every center. -/
def LocalEstimate (E : Evolution K) : Prop :=
    ∃ ε₁ > (0:ℝ), ∃ l > (0:ℝ), ∀ ε > 0, ε ≤ ε₁ → ∃ B ≥ (0:ℝ),
      ∀ (g : Density) (A : ℝ), Measurable g → 0 ≤ A → (∀ z, |g z| ≤ A) →
      ∀ t ≥ 0, ∀ x, Integrable (mass ε x (E.S g t)) ∧
      (∫ u, mass ε x (E.S g t) u) ≤ B * A * Real.exp (-l*t)

theorem Gaussian.mass_decay (G : Gaussian E) : LocalEstimate E := by
  obtain ⟨ε₁,he,l,hl,h⟩ := G.local_decay
  refine ⟨ε₁,he,l,hl,?_⟩
  intro ε hε hs
  obtain ⟨U,hu⟩ := h ε hε hs
  refine ⟨‖(ρ_mem hε).toLp _‖^2, sq_nonneg _, ?_⟩
  intro g A hg ha hb t ht x
  let y : Y := (shift_mem hε x hg hb).toLp _
  have hy : ⇑y =ᵐ[volume] shiftY ε x g := (shift_mem hε x hg hb).coeFn_toLp
  obtain ⟨hi,hb'⟩ := mass_bound hε (U.compatible g hg ⟨A,hb⟩ x y hy t ht)
  refine ⟨hi,hb'.trans ?_⟩
  have hx := (hu y t ht).trans (mul_le_mul_of_nonneg_left (Y_bound hε hy ha hb)
    (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (by ring)

end
end ExactFluid.DampedCore
