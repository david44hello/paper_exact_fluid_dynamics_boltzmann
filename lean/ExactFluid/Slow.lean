-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

namespace ExactFluid.Slow

/-!
# Slow solutions on a local Lipschitz graph
Proposition 2.9. Time is nonnegative. The Banach space
for the unknown correction is the space of bounded continuous paths after
multiplication by exp(σt). All source and orbit estimates use physical units.

## Entry points

* `Projected.exists_graph` takes the slow group, the projected linear estimates,
  a bilinear map, a local chart and two bounds for the free profile. Its output
  includes `GraphTrajectory`, the ordinary mild equation and the asymptotic
  profile. Take X to be the slow space, Y the full space of perturbations, Z
  the source space and σ the slowest positive decay rate.
* `LocalGraph.ofRemainder` constructs the chart from the embedding and h.
  `diagonal_orbit_bounds` gives the free estimates in diagonal coordinates.
* `graph_trajectory` accepts separate projected families. For weaker linear
  inputs use `exists_mild_graph_decay`, or `exists_graph_decay` with a bounded
  linear response on quadratically decaying sources.
* `Spectral.slowest_of_asymptotic` uses a finite family of radial expansions,
  local realization and classification, and the normalized eigenvector
  inequalities. `Spectral.Branches.firstShell` exposes the numerical constants.

## Boundaries

The mode decomposition, normalized eigenvalue expansions and coercivity,
and the actual group and chart are inputs. To lift a slow path to a PDE,
use `GraphTrajectory.terminal` with the previously constructed backward path
on each finite interval. The PDE identity of that path, the unmodified
regime of the chart, and the translation action are problem-specific.
-/

open scoped NNReal
open BoundedContinuousFunction

noncomputable section

abbrev Time := ℝ≥0
abbrev Path (X : Type*) [NormedAddCommGroup X] := Time →ᵇ X

def weight (σ : ℝ) (t : Time) : ℝ := Real.exp (-σ * t)

theorem weight_pos (σ : ℝ) (t : Time) : 0 < weight σ t := Real.exp_pos _

theorem weight_le_one {σ : ℝ} (hσ : 0 ≤ σ) (t : Time) : weight σ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) t.coe_nonneg)

theorem continuous_weight (σ : ℝ) : Continuous (weight σ) := by
  unfold weight
  fun_prop

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem norm_weight (σ : ℝ) (t : Time) (x : X) : ‖weight σ t • x‖ = weight σ t * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (weight_pos σ t).le]

/-- Solve for a correction in physical units using bounds in a weighted supremum norm.
Only candidates in the closed ball need to give continuous outputs. -/
theorem weighted_fixed_point [CompleteSpace X] (σ : ℝ) (step : Path X → Time → X)
    {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hk' : k < 1)
    (hc : ∀ g, ‖g‖ ≤ r → Continuous (step g))
    (hself : ∀ g, ‖g‖ ≤ r → ∀ t, ‖step g t‖ ≤ weight σ t * r)
    (hlip : ∀ g, ‖g‖ ≤ r → ∀ h, ‖h‖ ≤ r → ∀ t,
      ‖step g t - step h t‖ ≤ weight σ t * (k * ‖g - h‖)) :
    ∃! g : Path X, ‖g‖ ≤ r ∧ ∀ t, weight σ t • g t = step g t := by
  let D := Metric.closedBall (0 : Path X) r
  have mem (g : Path X) : g ∈ D ↔ ‖g‖ ≤ r := by simp [D, Metric.mem_closedBall]
  have : Nonempty D := ⟨⟨0, (mem _).mpr (by simpa using hr)⟩⟩
  have : CompleteSpace D := (Metric.isClosed_closedBall : IsClosed D).isComplete.completeSpace_coe
  let T (g : D) : Time → X := fun t => (weight σ t)⁻¹ • step g t
  have TC (g : D) : Continuous (T g) :=
    ((continuous_weight σ).inv₀ (fun t => (weight_pos σ t).ne')).smul
      (hc g ((mem _).mp g.property))
  have TB (g : D) (t : Time) : ‖T g t‖ ≤ r := by
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (weight_pos σ t)).le,
      inv_mul_le_iff₀ (weight_pos σ t)]
    exact hself g ((mem _).mp g.property) t
  let F (g : D) : D := ⟨ofNormedAddCommGroup (T g) (TC g) r (TB g),
    (mem _).mpr ((BoundedContinuousFunction.norm_le hr).mpr (TB g))⟩
  have hf : ContractingWith (⟨k, hk⟩ : ℝ≥0) F := by
    refine ⟨hk', lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro g h
    change dist (F g).val (F h).val ≤ k * dist g.val h.val
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hk (norm_nonneg _))).mpr
    intro t
    change ‖(weight σ t)⁻¹ • step g t - (weight σ t)⁻¹ • step h t‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (weight_pos σ t)).le,
      inv_mul_le_iff₀ (weight_pos σ t)]
    exact hlip g ((mem _).mp g.property) h ((mem _).mp h.property) t
  let g := hf.fixedPoint F
  refine ⟨g.val, ⟨(mem _).mp g.property, ?_⟩, ?_⟩
  · intro t
    have e : T g t = g.val t :=
      congrArg (fun x : D => x.val t) (hf.fixedPoint_isFixedPt : F g = g)
    rw [← e]
    exact smul_inv_smul₀ (weight_pos σ t).ne' _
  · rintro h ⟨hh, he⟩
    let y : D := ⟨h, (mem _).mpr hh⟩
    have hy : F y = y := by
      apply Subtype.ext
      ext t
      change (weight σ t)⁻¹ • step h t = h t
      rw [← he, inv_smul_smul₀ (weight_pos σ t).ne']
    exact congrArg Subtype.val (hf.fixedPoint_unique hy)

/-- A chart for the graph, in coordinates centered at the equilibrium. The set where
the graph estimates hold is open. No assumptions are made about the extension outside it. -/
structure LocalGraph (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  radius : ℝ
  radius_pos : 0 < radius
  lift : X → Y
  proj : Y →L[ℝ] X
  lip : ℝ≥0
  zero : lift 0 = 0
  recover : ∀ {x}, ‖x‖ < radius → proj (lift x) = x
  lipschitz : LipschitzOnWith lip lift {x | ‖x‖ < radius}

variable (G : LocalGraph X Y) (B : Y →L[ℝ] Y →L[ℝ] Z)

theorem LocalGraph.sub_le {x y : X} (hx : ‖x‖ < G.radius) (hy : ‖y‖ < G.radius) :
    ‖G.lift x - G.lift y‖ ≤ G.lip * ‖x - y‖ := by
  simpa only [dist_eq_norm_sub] using G.lipschitz.dist_le_mul x hx y hy

theorem LocalGraph.upper {x : X} (hx : ‖x‖ < G.radius) :
    ‖G.lift x‖ ≤ G.lip * ‖x‖ := by
  simpa [G.zero] using G.sub_le hx (x := x) (y := 0) (by simpa using G.radius_pos)

theorem LocalGraph.lower {x : X} (hx : ‖x‖ < G.radius) :
    ‖x‖ ≤ (‖G.proj‖ + 1) * ‖G.lift x‖ := by
  calc
    ‖x‖ = ‖G.proj (G.lift x)‖ := by rw [G.recover hx]
    _ ≤ ‖G.proj‖ * ‖G.lift x‖ := G.proj.le_opNorm _
    _ ≤ _ := by rw [add_mul, one_mul]; exact le_add_of_nonneg_right (norm_nonneg _)

/-- The source on the graph. B may already incorporate the slow projection. -/
def forcing (x : X) : Z := B (G.lift x) (G.lift x)

def quadConst : ℝ := ‖B‖ * (G.lip : ℝ) ^ 2

theorem quadConst_nonneg : 0 ≤ quadConst G B := by unfold quadConst; positivity

theorem forcing_bound {x : X} (hx : ‖x‖ < G.radius) :
    ‖forcing G B x‖ ≤ quadConst G B * ‖x‖ ^ 2 := by
  exact (B.le_of_opNorm₂_le_of_le le_rfl (G.upper hx) (G.upper hx)).trans_eq
    (by unfold quadConst; ring)

theorem forcing_sub_bound {x y : X} (hx : ‖x‖ < G.radius) (hy : ‖y‖ < G.radius) :
    ‖forcing G B x - forcing G B y‖ ≤ quadConst G B * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have e : forcing G B x - forcing G B y =
      B (G.lift x - G.lift y) (G.lift x) + B (G.lift y) (G.lift x - G.lift y) := by
    simp only [forcing, map_sub]
    change _ = (B (G.lift x) (G.lift x) - B (G.lift y) (G.lift x)) + _
    abel
  rw [e]
  exact (norm_add_le _ _).trans ((add_le_add
    (B.le_of_opNorm₂_le_of_le le_rfl (G.sub_le hx hy) (G.upper hx))
    (B.le_of_opNorm₂_le_of_le le_rfl (G.upper hy) (G.sub_le hx hy))).trans_eq
      (by unfold quadConst; ring))

/-- The source norm corresponds to twice the decay exponent of the slow solution. -/
def SourceBound (σ : ℝ) (f : Time → Z) (A : ℝ) : Prop :=
  Continuous f ∧ ∀ t, ‖f t‖ ≤ A * weight σ t ^ 2

/-- Linear input for the Lyapunov-Perron formula. Only the action on continuous
sources with a quadratic decay bound matters. In particular the operator need
not act linearly on unbounded inputs for which the tail integral may diverge. -/
structure Green (σ : ℝ) (Z X : Type*) [NormedAddCommGroup Z] [NormedAddCommGroup X] where
  run : (Time → Z) → Time → X
  C : ℝ
  nonneg : 0 ≤ C
  estimate : ∀ {f A}, SourceBound σ f A →
    Continuous (run f) ∧ ∀ t, ‖run f t‖ ≤ weight σ t * (C * A)
  sub : ∀ {f g A D}, SourceBound σ f A → SourceBound σ g D → run (f - g) = run f - run g

variable {σ : ℝ}

/-- The free orbit and the correction are added in physical coordinates. -/
def orbit (σ : ℝ) (v : Time → X) (g : Path X) (t : Time) : X :=
  v t + weight σ t • g t

theorem orbit_continuous {v : Time → X} (hv : Continuous v) (g : Path X) :
    Continuous (orbit σ v g) := hv.add ((continuous_weight σ).smul g.continuous)

theorem orbit_le {v : Time → X} {b r : ℝ} (hv : ∀ t, ‖v t‖ ≤ b * weight σ t)
    {g : Path X} (hg : ‖g‖ ≤ r) (t : Time) : ‖orbit σ v g t‖ ≤ (b + r) * weight σ t := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_weight, add_mul, mul_comm r]
  exact add_le_add (hv t) (mul_le_mul_of_nonneg_left
    ((g.norm_coe_le_norm t).trans hg) (weight_pos σ t).le)

theorem orbit_ge {v : Time → X} {a r : ℝ} (hv : ∀ t, a * weight σ t ≤ ‖v t‖)
    {g : Path X} (hg : ‖g‖ ≤ r) (t : Time) : (a - r) * weight σ t ≤ ‖orbit σ v g t‖ := by
  have u := norm_sub_norm_le (v t) (-(weight σ t • g t))
  rw [norm_neg, norm_weight, sub_neg_eq_add] at u
  rw [sub_mul, mul_comm r]
  exact (sub_le_sub (hv t) (mul_le_mul_of_nonneg_left
    ((g.norm_coe_le_norm t).trans hg) (weight_pos σ t).le)).trans u

theorem orbit_sub_le (σ : ℝ) (v : Time → X) (g h : Path X) (t : Time) :
    ‖orbit σ v g t - orbit σ v h t‖ ≤ ‖g - h‖ * weight σ t := by
  unfold orbit
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_weight, mul_comm]
  exact mul_le_mul_of_nonneg_right ((g - h).norm_coe_le_norm t) (weight_pos σ t).le

theorem LocalGraph.lift_continuous {x : Time → X} (hc : Continuous x)
    (hin : ∀ t, ‖x t‖ < G.radius) : Continuous (fun t => G.lift (x t)) :=
  G.lipschitz.continuousOn.comp_continuous hc hin

theorem source_bound {x : Time → X} {R : ℝ} (hc : Continuous x)
    (hin : ∀ t, ‖x t‖ < G.radius) (hx : ∀ t, ‖x t‖ ≤ R * weight σ t) :
    SourceBound σ (fun t => forcing G B (x t)) (quadConst G B * R ^ 2) := by
  have h := G.lift_continuous hc hin
  refine ⟨(B.continuous.comp h).clm_apply h, fun t => ?_⟩
  refine (forcing_bound G B (hin t)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx t) 2)
    (quadConst_nonneg G B)

theorem source_sub_bound {x y : Time → X} {R D : ℝ}
    (cx : Continuous x) (cy : Continuous y)
    (ix : ∀ t, ‖x t‖ < G.radius) (iy : ∀ t, ‖y t‖ < G.radius)
    (hx : ∀ t, ‖x t‖ ≤ R * weight σ t) (hy : ∀ t, ‖y t‖ ≤ R * weight σ t)
    (hd : ∀ t, ‖x t - y t‖ ≤ D * weight σ t) :
    SourceBound σ ((fun t => forcing G B (x t)) - (fun t => forcing G B (y t)))
      (2 * quadConst G B * R * D) := by
  refine ⟨(source_bound G B cx ix hx).1.sub (source_bound G B cy iy hy).1, fun t => ?_⟩
  refine (forcing_sub_bound G B (ix t) (iy t)).trans ?_
  have q := quadConst_nonneg G B
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hx t) (hy t)) q)
    (hd t) (norm_nonneg _) (mul_nonneg q ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (add_le_add (hx t) (hy t))))).trans_eq (by ring)

/-- The fixed-point identity, the quadratic improvement to the correction bound,
and decay in both slow and full norms. The bound on the full norm is unchanged
if one writes it as the distance from equilibrium after translating the graph. -/
structure SlowOrbit (K : Green σ Z X) (v : Time → X) (a b r : ℝ) (g : Path X) : Prop where
  small : ‖g‖ ≤ r
  fixed : ∀ t, weight σ t • g t = K.run (fun s => forcing G B (orbit σ v g s)) t
  quadratic : ∀ t, ‖weight σ t • g t‖ ≤
    weight σ t * (K.C * (quadConst G B * (b + r) ^ 2))
  inside : ∀ t, ‖orbit σ v g t‖ < G.radius
  slow_lower : ∀ t, (a - r) * weight σ t ≤ ‖orbit σ v g t‖
  slow_upper : ∀ t, ‖orbit σ v g t‖ ≤ (b + r) * weight σ t
  full_lower : ∀ t, (a - r) / (‖G.proj‖ + 1) * weight σ t ≤ ‖G.lift (orbit σ v g t)‖
  full_upper : ∀ t, ‖G.lift (orbit σ v g t)‖ ≤ (G.lip * (b + r)) * weight σ t

/-- Nonlinear construction with independently chosen lower bound a, upper bound b,
and correction radius r. The linear response may include different forward and
backward spectral projections. Uniqueness is for this mixed boundary problem. -/
theorem exists_unique_slowOrbit [CompleteSpace X] (K : Green σ Z X)
    (hσ : 0 ≤ σ) {v : Time → X} {a b r : ℝ}
    (hc : Continuous v) (ha : ∀ t, a * weight σ t ≤ ‖v t‖)
    (hb : ∀ t, ‖v t‖ ≤ b * weight σ t)
    (hr : 0 ≤ r) (hin : b + r < G.radius)
    (hball : K.C * (quadConst G B * (b + r) ^ 2) ≤ r)
    (hcon : K.C * (2 * quadConst G B * (b + r)) < 1) :
    ∃! g, SlowOrbit G B K v a b r g := by
  let f (g : Path X) := fun t => forcing G B (orbit σ v g t)
  have hb₀ : 0 ≤ b := by simpa [weight] using (norm_nonneg _).trans (hb 0)
  have hR := add_nonneg hb₀ hr
  have inside (g : Path X) (hg : ‖g‖ ≤ r) (t : Time) : ‖orbit σ v g t‖ < G.radius :=
    lt_of_le_of_lt ((orbit_le hb hg t).trans (mul_le_of_le_one_right hR
      (weight_le_one hσ t))) hin
  have src (g : Path X) (hg : ‖g‖ ≤ r) :
      SourceBound σ (f g) (quadConst G B * (b + r) ^ 2) :=
    source_bound G B (orbit_continuous hc g) (inside g hg) (orbit_le hb hg)
  have est (g : Path X) (hg : ‖g‖ ≤ r) := K.estimate (src g hg)
  have hk := mul_nonneg K.nonneg (mul_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (quadConst_nonneg G B)) hR)
  have fp := weighted_fixed_point σ (fun g => K.run (f g)) hr hk hcon
    (fun g hg => (est g hg).1)
    (fun g hg t => ((est g hg).2 t).trans (mul_le_mul_of_nonneg_left hball
      (weight_pos σ t).le))
  have diff (g : Path X) (hg : ‖g‖ ≤ r) (h : Path X) (hh : ‖h‖ ≤ r) (t : Time) :
      ‖K.run (f g) t - K.run (f h) t‖ ≤
        weight σ t * (K.C * (2 * quadConst G B * (b + r)) * ‖g - h‖) := by
    have hs : SourceBound σ (f g - f h) (2 * quadConst G B * (b + r) * ‖g - h‖) :=
      source_sub_bound G B (orbit_continuous hc g) (orbit_continuous hc h)
        (inside g hg) (inside h hh) (orbit_le hb hg) (orbit_le hb hh) (orbit_sub_le σ v g h)
    have e := (K.estimate hs).2 t
    rw [K.sub (src g hg) (src h hh), Pi.sub_apply, ← mul_assoc K.C] at e
    exact e
  obtain ⟨g, ⟨hg, he⟩, uniq⟩ := fp diff
  refine ⟨g, ⟨hg, he, ?_, inside g hg, orbit_ge ha hg, orbit_le hb hg, ?_, ?_⟩,
    fun h hh => uniq h ⟨hh.small, hh.fixed⟩⟩
  · intro t
    rw [he]
    exact (est g hg).2 t
  · intro t
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (‖G.proj‖ + 1)]
    exact (orbit_ge ha hg t).trans (G.lower (inside g hg t))
  · intro t
    rw [mul_assoc]
    exact (G.upper (inside g hg t)).trans
      (mul_le_mul_of_nonneg_left (orbit_le hb hg t) G.lip.coe_nonneg)

open Filter Topology

/-- For any prescribed two-sided free profile, all sufficiently small positive
amplitudes work. The correction costs at most half the free lower bound. -/
theorem small_slowOrbit [CompleteSpace X] (K : Green σ Z X) (hσ : 0 ≤ σ)
    {v : Time → X} {a b : ℝ} (hc : Continuous v) (ha : 0 < a)
    (hlo : ∀ t, a * weight σ t ≤ ‖v t‖) (hhi : ∀ t, ‖v t‖ ≤ b * weight σ t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃! g, SlowOrbit G B K (fun t => ε • v t)
      (ε * a) (ε * b) (ε * (a / 2)) g := by
  have ev (u d : ℝ) (hd : 0 < d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, u * ε < d := by
    have h : Continuous (fun ε : ℝ => u * ε) := by fun_prop
    exact (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using hd))
  filter_upwards [self_mem_nhdsWithin, ev (b + a/2) G.radius G.radius_pos,
    ev (K.C * (quadConst G B * (b + a/2)^2)) (a/2) (half_pos ha),
    ev (K.C * (2 * quadConst G B * (b + a/2))) 1 one_pos] with ε hε h₁ h₂ h₃
  change 0 < ε at hε
  apply exists_unique_slowOrbit G B K hσ (v := fun t => ε • v t) (continuous_const.smul hc) _ _ (by positivity)
  · convert h₁ using 1
    ring
  · convert mul_le_mul_of_nonneg_left h₂.le hε.le using 1
    ring
  · convert h₃ using 1
    ring
  · intro t
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlo t) hε.le
  · intro t
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hhi t) hε.le

/-- Existence with arbitrarily small amplitude. The starting point on the
graph is allowed a correction, as required by the backward integral.
The slow equation is recorded explicitly, before any PDE lifting argument. -/
theorem exists_graph_decay [CompleteSpace X] (K : Green σ Z X) (hσ : 0 ≤ σ)
    {v : Time → X} {a b : ℝ} (hc : Continuous v) (ha : 0 < a)
    (hlo : ∀ t, a * weight σ t ≤ ‖v t‖) (hhi : ∀ t, ‖v t‖ ≤ b * weight σ t)
    (M : Y) {η : ℝ} (hη : 0 < η) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) η, ∃ (x : Time → X) (F : Time → Y),
      Continuous x ∧ Continuous F ∧
      (∀ t, ‖x t‖ < G.radius) ∧
      (∀ t, x t = ε • v t + K.run (fun s => forcing G B (x s)) t) ∧
      (∀ t, ‖x t - ε • v t‖ ≤ ε * (a / 2) * weight σ t) ∧
      (∀ t, F t = M + G.lift (x t)) ∧
      (∀ t, G.proj (F t - M) = x t) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t,
        c * weight σ t ≤ ‖F t - M‖ ∧ ‖F t - M‖ ≤ C * weight σ t := by
  have ev := small_slowOrbit G B K hσ hc ha hlo hhi
  obtain ⟨ε, ⟨g, hg, _⟩, hε, hεη⟩ := (ev.and (Ioo_mem_nhdsGT hη)).exists
  let x := orbit σ (fun t => ε • v t) g
  have hx : Continuous x := orbit_continuous (continuous_const.smul hc) g
  have hu := G.lift_continuous hx hg.inside
  refine ⟨ε, ⟨hε, hεη⟩, x, fun t => M + G.lift (x t), hx, continuous_const.add hu,
    hg.inside, ?_, ?_, fun t => rfl, ?_, ?_⟩
  · intro t
    exact congrArg (ε • v t + ·) (hg.fixed t)
  · intro t
    dsimp only [x, orbit]
    rw [add_sub_cancel_left, norm_weight, mul_comm]
    exact mul_le_mul_of_nonneg_right ((g.norm_coe_le_norm t).trans hg.small) (weight_pos σ t).le
  · intro t
    rw [add_sub_cancel_left]
    exact G.recover (hg.inside t)
  · have hp : 0 < ε * a - ε * (a / 2) := by nlinarith [mul_pos hε ha]
    let c := (ε * a - ε * (a / 2)) / (‖G.proj‖ + 1)
    let C := (G.lip : ℝ) * (ε * b + ε * (a / 2))
    refine ⟨c, max 1 C, by unfold c; positivity, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    intro t
    rw [add_sub_cancel_left]
    exact ⟨hg.full_lower t, (hg.full_upper t).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (weight_pos σ t).le)⟩

/-! ## A mixed Green operator from the linear spectral bounds

The fast family needs only a bound at rate σ. A polynomial times exp(-2σt)
is sufficient. On the backward family leave a gap η below 2σ, shrinking η
to at most σ. These assumptions also cover nontrivial Jordan blocks.
-/

open MeasureTheory Set

structure Split (σ : ℝ) (Z X : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  forward : ℝ → Z →L[ℝ] X
  backward : ℝ → Z →L[ℝ] X
  cf : Continuous forward
  cb : Continuous backward
  M : ℝ
  η : ℝ
  M_nonneg : 0 ≤ M
  η_pos : 0 < η
  η_le : η ≤ σ
  fast : ∀ u : ℝ, 0 ≤ u → ‖forward u‖ ≤ M * Real.exp (-σ * u)
  slow : ∀ u : ℝ, 0 ≤ u → ‖backward (-u)‖ ≤ M * Real.exp ((2 * σ - η) * u)

namespace Split

variable (P : Split σ Z X) {f : Time → Z} {A : ℝ}

include P in
theorem rate_pos : 0 < σ := P.η_pos.trans_le P.η_le

/-- The signed integrand of the two integrals, combined on the positive half-line. -/
def density (q : Time → Z) (t : Time) (s : ℝ) : X :=
  if s ≤ (t : ℝ) then P.forward (t - s) (q s.toNNReal)
  else -P.backward (t - s) (q s.toNNReal)

def response (q : Time → Z) (t : Time) : X :=
  ∫ s in Ioi (0 : ℝ), P.density q t s

theorem measurable_density (hf : Continuous f) (t : Time) :
    StronglyMeasurable (P.density f t) := by
  have hc : Continuous (fun s : ℝ => f s.toNNReal) := hf.comp (by fun_prop)
  have cp : Continuous (fun s : ℝ => P.forward (t - s)) := P.cf.comp (by fun_prop)
  have cm : Continuous (fun s : ℝ => P.backward (t - s)) := P.cb.comp (by fun_prop)
  exact StronglyMeasurable.ite (p := fun s : ℝ => s ≤ t) measurableSet_Iic
    (cp.clm_apply hc).stronglyMeasurable (cm.clm_apply hc).neg.stronglyMeasurable

theorem continuousAt_density (q : Time → Z) (t : Time) (s : ℝ) (hs : s ≠ (t : ℝ)) :
    ContinuousAt (fun u => P.density q u s) t := by
  have c : Continuous (fun u : Time => (u : ℝ) - s) := by fun_prop
  have d : Continuous (fun u : Time => (u : ℝ)) := by fun_prop
  rcases lt_or_gt_of_ne hs with h | h
  · apply ((P.cf.comp c).clm_apply (continuous_const (y := q s.toNNReal))).continuousAt.congr
    filter_upwards [d.continuousAt.eventually (lt_mem_nhds h)] with u hu
    simp only [density, ite_eq_left (le_of_lt hu), Function.comp_apply]
  · apply ((P.cb.comp c).clm_apply
      (continuous_const (y := q s.toNNReal))).neg.continuousAt.congr
    filter_upwards [d.continuousAt.eventually (gt_mem_nhds h)] with u hu
    simp only [density, ite_eq_right (not_le.mpr hu), Function.comp_apply, Pi.neg_apply]

omit [NormedSpace ℝ Z] in
theorem source_nonneg (hf : SourceBound σ f A) : 0 ≤ A := by
  simpa [weight] using (norm_nonneg _).trans (hf.2 0)

/-- The common exponential majorant is integrable in s uniformly in t. -/
theorem density_bound (hf : SourceBound σ f A) (t : Time) {s : ℝ} (hs : 0 < s) :
    ‖P.density f t s‖ ≤ weight σ t * (P.M * A) * Real.exp (-P.η * s) := by
  have hq := hf.2 s.toNNReal
  rw [weight, Real.coe_toNNReal _ hs.le, sq, ← Real.exp_add] at hq
  have hM := P.M_nonneg
  have hA := source_nonneg hf
  have comp (L : Z →L[ℝ] X) (e : ℝ) (hl : ‖L‖ ≤ P.M * Real.exp e)
      (he : e + (-σ * s + -σ * s) ≤ -σ * (t : ℝ) + -P.η * s) :
      ‖L (f s.toNNReal)‖ ≤ weight σ t * (P.M * A) * Real.exp (-P.η * s) := by
    calc
      _ ≤ P.M * Real.exp e * (A * Real.exp (-σ * s + -σ * s)) :=
        L.le_of_opNorm_le_of_le hl hq
      _ = P.M * A * Real.exp (e + (-σ * s + -σ * s)) := by rw [Real.exp_add e]; ring
      _ ≤ P.M * A * Real.exp (-σ * (t : ℝ) + -P.η * s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (mul_nonneg hM hA)
      _ = _ := by rw [Real.exp_add, weight]; ring
  unfold density
  split_ifs with h
  · apply comp _ _ (P.fast _ (sub_nonneg.mpr h))
    nlinarith [mul_le_mul_of_nonneg_right P.η_le hs.le]
  · rw [norm_neg, ← neg_sub s (t : ℝ)]
    apply comp _ _ (P.slow _ (sub_nonneg.mpr (le_of_not_ge h)))
    nlinarith [mul_le_mul_of_nonneg_right P.η_le t.coe_nonneg]

theorem majorant_integrable (D : ℝ) :
    IntegrableOn (fun s : ℝ => D * Real.exp (-P.η * s)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos P.η_pos) 0).const_mul D

theorem integrable_density (hf : SourceBound σ f A) (t : Time) :
    IntegrableOn (P.density f t) (Ioi 0) :=
  (P.majorant_integrable (weight σ t * (P.M * A))).mono'
    (P.measurable_density hf.1 t).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => P.density_bound hf t hs)

theorem continuous_response (hf : SourceBound σ f A) : Continuous (P.response f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply continuousAt_of_dominated (F := P.density f)
    (bound := fun s => P.M * A * Real.exp (-P.η * s))
  · exact Eventually.of_forall fun u => (P.measurable_density hf.1 u).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (P.density_bound hf u hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (mul_nonneg P.M_nonneg (source_nonneg hf))
        (weight_le_one P.rate_pos.le u)) (Real.exp_pos _).le)
  · exact P.majorant_integrable _
  · exact ((volume.restrict (Ioi 0)).ae_ne (t : ℝ)).mono (P.continuousAt_density f t)

theorem response_bound (hf : SourceBound σ f A) (t : Time) :
    ‖P.response f t‖ ≤ weight σ t * (P.M / P.η * A) := by
  refine (norm_integral_le_of_norm_le (f := P.density f t)
    (P.majorant_integrable (weight σ t * (P.M * A)))
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => P.density_bound hf t hs))).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos P.η_pos),
    mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

theorem response_sub {q : Time → Z} {D : ℝ} (hf : SourceBound σ f A)
    (hq : SourceBound σ q D) : P.response (f - q) = P.response f - P.response q := by
  funext t
  have e : P.density (f - q) t = fun s => P.density f t s - P.density q t s := by
    funext s
    unfold density
    split <;> simp only [Pi.sub_apply, map_sub]; abel
  exact (congrArg (fun l => ∫ s in Ioi (0 : ℝ), l s) e).trans
    (integral_sub (P.integrable_density hf t) (P.integrable_density hq t))

/-- Explicit linear constant M/η from the two one-sided linear estimates. -/
def green : Green σ Z X where
  run := P.response
  C := P.M / P.η
  nonneg := div_nonneg P.M_nonneg P.η_pos.le
  estimate hf := ⟨P.continuous_response hf, P.response_bound hf⟩
  sub := P.response_sub

/-- Recover the ordinary forward mild equation from the mixed Green formula.
Only propagation of the backward family from time zero is needed for this step.
For projected semigroups this is the group law on the intermediate modes. -/
theorem response_duhamel [CompleteSpace X] (hf : SourceBound σ f A)
    (S : Time → X →L[ℝ] X)
    (propagate : ∀ (t : Time) (s : ℝ), 0 < s → ∀ z,
      S t (P.backward (-s) z) = P.backward (t - s) z) (t : Time) :
    P.response f t = S t (P.response f 0) +
      ∫ s in Ioc (0 : ℝ) t, (P.forward (t - s) + P.backward (t - s)) (f s.toNNReal) := by
  let q := fun s : ℝ => (P.forward (t - s) + P.backward (t - s)) (f s.toNNReal)
  have h : (fun s => P.density f t s - S t (P.density f 0 s)) =ᵐ[volume.restrict (Ioi 0)]
      (Iic (t : ℝ)).indicator q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change 0 < s at hs
    simp only [density, NNReal.coe_zero, ite_eq_right (not_le.mpr hs), zero_sub, map_neg,
      propagate t s hs, sub_neg_eq_add]
    by_cases hst : s ≤ (t : ℝ)
    · rw [indicator_of_mem (mem_Iic.mpr hst), ite_eq_left hst]
      rfl
    · rw [indicator_of_notMem (mt mem_Iic.mp hst), ite_eq_right hst]
      exact neg_add_cancel _
  have e := integral_congr_ae h
  rw [integral_sub (P.integrable_density hf t) ((S t).integrable_comp
    (P.integrable_density hf 0)), (S t).integral_comp_comm (P.integrable_density hf 0),
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic] at e
  exact sub_eq_iff_eq_add'.mp e

end Split

theorem Split.response_eq (P : Split σ Z X) {f : Time → Z} {A : ℝ}
    (hf : SourceBound σ f A) (t : Time) :
    P.response f t =
      (∫ s in Ioc (0 : ℝ) t, P.forward (t - s) (f s.toNNReal)) -
      ∫ s in Ioi (t : ℝ), P.backward (t - s) (f s.toNNReal) := by
  have h := P.integrable_density hf t
  have h₁ := h.mono_set (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ioi 0 from fun _ hs => hs.1)
  have h₂ := h.mono_set (Ioi_subset_Ioi t.coe_nonneg)
  have e := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂
  rw [Ioc_union_Ioi_eq_Ioi t.coe_nonneg] at e
  unfold Split.response
  rw [e, sub_eq_add_neg, ← integral_neg]
  apply congrArg₂ (· + ·)
  · exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => ite_eq_left hs.2)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => ite_eq_right (not_le.mpr hs))

/-- A direct form of the construction for the two spectral families. Here
`v t = S t (v 0)`. The mild formula propagates the *corrected* initial value.
The slow-to-PDE lifting property of the graph is independent of this theorem. -/
theorem exists_mild_graph_decay [CompleteSpace X] (P : Split σ Z X)
    (S : Time → X →L[ℝ] X)
    (propagate : ∀ (t : Time) (s : ℝ), 0 < s → ∀ z,
      S t (P.backward (-s) z) = P.backward (t - s) z)
    {v : Time → X} (free : ∀ t, v t = S t (v 0))
    {a b : ℝ} (hc : Continuous v) (ha : 0 < a)
    (hlo : ∀ t, a * weight σ t ≤ ‖v t‖) (hhi : ∀ t, ‖v t‖ ≤ b * weight σ t)
    (M : Y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo (0 : ℝ) δ, ∃ (x : Time → X) (F : Time → Y),
      Continuous x ∧ Continuous F ∧
      (∀ t, ‖x t‖ < G.radius) ∧
      (∀ t, ‖x t - ε • v t‖ ≤ ε * (a / 2) * weight σ t) ∧
      SourceBound σ (fun s => forcing G B (x s))
        (quadConst G B * (ε * b + ε * (a/2)) ^ 2) ∧
      (∀ t, x t = ε • v t +
        ((∫ s in Ioc (0 : ℝ) t, P.forward (t - s) (forcing G B (x s.toNNReal))) -
         ∫ s in Ioi (t : ℝ), P.backward (t - s) (forcing G B (x s.toNNReal)))) ∧
      (∀ t, x t = S t (x 0) +
        ∫ s in Ioc (0 : ℝ) t, (P.forward (t - s) + P.backward (t - s))
          (forcing G B (x s.toNNReal))) ∧
      (∀ t, F t = M + G.lift (x t)) ∧ (∀ t, G.proj (F t - M) = x t) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t,
        c * weight σ t ≤ ‖F t - M‖ ∧ ‖F t - M‖ ≤ C * weight σ t := by
  obtain ⟨ε, hε, x, F, hx, hF, hin, he, hg, hG, hp, hdec⟩ :=
    exists_graph_decay G B P.green P.rate_pos.le hc ha hlo hhi M hδ
  have bound (t : Time) : ‖x t‖ ≤ (ε * b + ε * (a/2)) * weight σ t := by
    have hl := norm_sub_norm_le (x t) (ε • v t)
    rw [norm_smul, Real.norm_of_nonneg hε.1.le] at hl
    rw [add_mul, mul_assoc ε b]
    exact (sub_le_iff_le_add'.mp (hl.trans (hg t))).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hhi t) hε.1.le) le_rfl)
  have hs := source_bound G B hx hin bound
  refine ⟨ε, hε, x, F, hx, hF, hin, hg, hs, ?_, ?_, hG, hp, hdec⟩
  · intro t
    exact (he t).trans (congrArg (ε • v t + ·) (P.response_eq hs t))
  · intro t
    refine (he t).trans ?_
    change ε • v t + P.response (fun s => forcing G B (x s)) t = _
    rw [P.response_duhamel hs S propagate t, free t, he 0, map_add, map_smul, add_assoc]
    rfl

/-! ## Supplying the graph and the free linear profile -/

/-- Construct the chart from ξ ↦ ι ξ + h ξ. The remainder may be merely
locally Lipschitz. The slow norm need not be the induced ambient norm. -/
def LocalGraph.ofRemainder (ι : X →L[ℝ] Y) (π : Y →L[ℝ] X) (h : X → Y)
    {δ : ℝ} (hδ : 0 < δ) (left : ∀ x, π (ι x) = x)
    (hz : h 0 = 0) (ker : ∀ x, ‖x‖ < δ → π (h x) = 0)
    {l : ℝ≥0} (hl : LipschitzOnWith l h {x | ‖x‖ < δ}) : LocalGraph X Y where
  radius := δ
  radius_pos := hδ
  lift x := ι x + h x
  proj := π
  lip := ‖ι‖₊ + l
  zero := by simp [hz]
  recover := fun {x} hx => by rw [map_add, left, ker x hx, add_zero]
  lipschitz := ι.lipschitzWith.lipschitzOnWith.add hl

/-- Coordinate information on the real span of slowest eigenvectors. A complex
coordinate can represent a pair of conjugate modes. Only the phase moduli
matter, so the statement applies also to standing waves. -/
theorem diagonal_orbit_bounds {J : Type*} [Fintype J] (v : Time → X)
    (encode : X →L[ℝ] (J → ℂ)) (decode : (J → ℂ) →L[ℝ] X)
    (inv : ∀ t, decode (encode (v t)) = v t)
    (hne : v 0 ≠ 0) (phase : Time → J → ℂ)
    (hphase : ∀ t j, ‖phase t j‖ = 1)
    (diag : ∀ t j, encode (v t) j = weight σ t • (phase t j * encode (v 0) j)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (∀ t, a * weight σ t ≤ ‖v t‖) ∧
      ∀ t, ‖v t‖ ≤ b * weight σ t := by
  have henc : 0 < ‖encode (v 0)‖ := by
    apply norm_pos_iff.mpr
    intro e
    exact hne (by rw [← inv 0, e, map_zero])
  have e (t : Time) : ‖encode (v t)‖ = ‖encode (v 0)‖ * weight σ t := by
    have e₁ (j : J) : ‖encode (v t) j‖ = weight σ t * ‖encode (v 0) j‖ := by
      rw [diag t j, norm_weight, norm_mul, hphase, one_mul]
    rw [mul_comm]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (weight_pos σ t).le henc.le)).mpr ?_
      intro j
      rw [e₁]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (weight_pos σ t).le
    · rw [← le_div_iff₀' (weight_pos σ t)]
      apply (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) (weight_pos σ t).le)).mpr
      intro j
      rw [le_div_iff₀' (weight_pos σ t), ← e₁]
      exact norm_le_pi_norm _ _
  refine ⟨‖encode (v 0)‖ / (‖encode‖ + 1), (‖decode‖ + 1) * ‖encode (v 0)‖,
    by positivity, by positivity, ?_, ?_⟩
  · intro t
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), ← e]
    exact (encode.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right one_pos.le) (norm_nonneg _))
  · intro t
    rw [mul_assoc, ← e]
    calc
      ‖v t‖ = ‖decode (encode (v t))‖ := by rw [inv]
      _ ≤ _ := (decode.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right one_pos.le) (norm_nonneg _))

/-- A uniform polynomial cost for spending a positive amount α of exponential
decay, valid up to and including u = 0. -/
def jordanCost (m : ℕ) (α : ℝ) : ℝ := Real.exp α * (m.factorial : ℝ) / α^m

theorem jordanCost_pos (m : ℕ) {α : ℝ} (hα : 0 < α) : 0 < jordanCost m α := by
  unfold jordanCost
  positivity

theorem polynomial_bound (m : ℕ) {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    (1 + u)^m ≤ jordanCost m α * Real.exp (α * u) := by
  have h := Real.pow_div_factorial_le_exp (α * (1 + u)) (show 0 ≤ α * (1 + u) by positivity) m
  rw [mul_pow, mul_add, mul_one, Real.exp_add, div_le_iff₀ (by positivity)] at h
  unfold jordanCost
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  exact h.trans_eq (by ring)

/-- Absorb even a resonant polynomial on the fast subspace, and a polynomial
on the backward subspace with any strict gap below 2σ. -/
def Split.ofPolynomial {β N : ℝ} (hσ : 0 < σ) (hβ : β < 2 * σ) (hN : 0 ≤ N)
    (m n : ℕ) (U V : ℝ → Z →L[ℝ] X) (cu : Continuous U) (cv : Continuous V)
    (hu : ∀ u, 0 ≤ u → ‖U u‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u))
    (hv : ∀ u, 0 ≤ u → ‖V (-u)‖ ≤ N * (1+u)^n * Real.exp (β * u)) :
    Split σ Z X := by
  let η := min σ ((2*σ - β)/2)
  have hp : 0 < η := lt_min hσ (half_pos (sub_pos.mpr hβ))
  have hgap : β + η ≤ 2*σ - η := by
    have h : η ≤ (2*σ - β)/2 := min_le_right _ _
    linarith
  let M := max (N * jordanCost m σ) (N * jordanCost n η)
  refine ⟨U, V, cu, cv, M, η, le_trans
    (mul_nonneg hN (jordanCost_pos m hσ).le) (le_max_left _ _), hp,
    min_le_left _ _, ?_, ?_⟩
  · intro u h
    calc
      _ ≤ N * (jordanCost m σ * Real.exp (σ*u)) * Real.exp (-2 * σ * u) :=
        (hu u h).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (polynomial_bound m hσ h) hN) (Real.exp_pos _).le)
      _ = N * jordanCost m σ * Real.exp (-σ * u) := by
        rw [show -σ * u = σ*u + -2*σ*u by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · intro u h
    calc
      _ ≤ N * (jordanCost n η * Real.exp (η*u)) * Real.exp (β * u) :=
        (hv u h).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (polynomial_bound n hp h) hN) (Real.exp_pos _).le)
      _ = N * jordanCost n η * Real.exp ((β+η) * u) := by
        rw [add_mul, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul (le_max_right _ _)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hgap h)) (Real.exp_pos _).le
        ((mul_nonneg hN (jordanCost_pos n hp).le).trans (le_max_right _ _))

/-! ## Sharper rates for the correction -/

namespace Split
variable (P : Split σ Z X) {f : Time → Z} {A : ℝ}

/-- The infinite tail has the full doubled rate. -/
theorem backward_bound (hf : SourceBound σ f A) (t : Time) :
    ‖∫ s in Ioi (t : ℝ), P.backward (t - s) (f s.toNNReal)‖ ≤
      P.M / P.η * A * weight σ t ^ 2 := by
  let D := P.M * A * Real.exp (-(2*σ - P.η) * (t : ℝ))
  have hD : IntegrableOn (fun s : ℝ => D * Real.exp (-P.η * s)) (Ioi (t : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos P.η_pos) (t : ℝ)).const_mul D
  refine (norm_integral_le_of_norm_le hD ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change (t : ℝ) < s at hs
    have hq := hf.2 s.toNNReal
    rw [weight, Real.coe_toNNReal _ (t.coe_nonneg.trans hs.le), sq, ← Real.exp_add] at hq
    have hb := P.slow _ (sub_nonneg.mpr hs.le)
    rw [neg_sub] at hb
    refine ((P.backward (t - s)).le_of_opNorm_le_of_le hb hq).trans_eq ?_
    calc
      _ = P.M * A * (Real.exp ((2*σ - P.η) * (s - t)) *
          Real.exp (-σ * s + -σ * s)) := by ring
      _ = P.M * A * (Real.exp (-(2*σ - P.η) * (t : ℝ)) * Real.exp (-P.η * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by unfold D; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos P.η_pos), neg_div_neg_eq]
    unfold D
    rw [← mul_div_assoc, mul_assoc (P.M * A), ← Real.exp_add, weight, sq, ← Real.exp_add,
      show -(2*σ - P.η) * (t : ℝ) + -P.η * t = -σ * t + -σ * t by ring]
    ring

/-- At the resonant fast rate the integral costs at most one extra power of time. -/
theorem forward_bound (hf : SourceBound σ f A) {N : ℝ} (hN : 0 ≤ N) {m : ℕ}
    (hu : ∀ u : ℝ, 0 ≤ u → ‖P.forward u‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u))
    (t : Time) :
    ‖∫ s in Ioc (0 : ℝ) t, P.forward (t - s) (f s.toNNReal)‖ ≤
      N * (1+(t:ℝ))^m * A * weight σ t ^ 2 * t := by
  have hfin : volume (Ioc (0 : ℝ) t) < ⊤ := by simp [Real.volume_Ioc]
  refine (norm_setIntegral_le_of_norm_le_const (C := N * (1+(t:ℝ))^m * A * weight σ t ^ 2)
    hfin ?_).trans_eq (by rw [Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero])
  intro s hs
  have hq := hf.2 s.toNNReal
  rw [weight, Real.coe_toNNReal _ hs.1.le, sq, ← Real.exp_add] at hq
  have hu' : ‖P.forward (t - s)‖ ≤
      N * (1+(t:ℝ))^m * Real.exp (-2 * σ * (t - s)) := by
    apply (hu _ (sub_nonneg.mpr hs.2)).trans
    have hs' := sub_nonneg.mpr hs.2
    have h := hs.1.le
    gcongr
    exact sub_le_self _ h
  refine ((P.forward (t - s)).le_of_opNorm_le_of_le hu' hq).trans_eq ?_
  calc
    _ = N * (1+(t:ℝ))^m * A *
        (Real.exp (-2 * σ * (t - s)) * Real.exp (-σ * s + -σ * s)) := by ring
    _ = _ := by
      rw [← Real.exp_add, weight, sq, ← Real.exp_add]
      congr 2
      ring

/-- In particular the correction decays strictly faster than the free profile.
The polynomial bound is needed only for the forward family. -/
theorem response_faster (hf : SourceBound σ f A) {N : ℝ} (hN : 0 ≤ N) {m : ℕ}
    (hu : ∀ u : ℝ, 0 ≤ u → ‖P.forward u‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u))
    (t : Time) :
    ‖P.response f t‖ ≤ (N * jordanCost (m+1) (σ/2) + P.M / P.η) * A *
      weight (σ/2) t * weight σ t := by
  have ht := t.coe_nonneg
  have hA := source_nonneg hf
  have hM := div_nonneg P.M_nonneg P.η_pos.le
  have hw := (weight_pos σ t).le
  have hp := P.rate_pos
  have eq : Real.exp (σ/2 * t) * weight σ t ^ 2 = weight (σ/2) t * weight σ t := by
    unfold weight
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [P.response_eq hf]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (P.forward_bound hf hN hu t) (P.backward_bound hf t)).trans
  have hpoly : (1+(t:ℝ))^m * t ≤ jordanCost (m+1) (σ/2) * Real.exp (σ/2*t) :=
    le_trans (by rw [pow_succ]; gcongr; linarith)
      (polynomial_bound (m+1) (half_pos hp) ht)
  have h₁ := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ N * A * weight σ t ^ 2 by positivity)
  have h₂ := le_mul_of_one_le_right (mul_nonneg (mul_nonneg hM hA) (sq_nonneg (weight σ t)))
    (Real.one_le_exp (x := σ/2*t) (by positivity))
  rw [mul_assoc _ (weight (σ/2) t), ← eq]
  linarith only [h₁, h₂]

end Split

theorem weight_tendsto_zero (hσ : 0 < σ) : Tendsto (weight σ) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hσ)).mpr
    (NNReal.tendsto_coe_atTop.mpr tendsto_id))

/-- The normalized correction itself tends to zero under the polynomial estimate. -/
theorem Split.relative_tendsto_zero (P : Split σ Z X) {f : Time → Z} {A : ℝ}
    (hf : SourceBound σ f A) {N : ℝ} (hN : 0 ≤ N) {m : ℕ}
    (hu : ∀ u : ℝ, 0 ≤ u → ‖P.forward u‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u)) :
    Tendsto (fun t => (weight σ t)⁻¹ • P.response f t) atTop (𝓝 0) := by
  let C := (N * jordanCost (m+1) (σ/2) + P.M / P.η) * A
  have hz : Tendsto (fun t => C * weight (σ/2) t) atTop (𝓝 0) := by
    simpa using (weight_tendsto_zero (half_pos P.rate_pos)).const_mul C
  refine squeeze_zero_norm (fun t => ?_) hz
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (weight_pos σ t)).le,
    inv_mul_le_iff₀ (weight_pos σ t), mul_comm]
  exact P.response_faster hf hN hu t

/-! ## Agreement with the backward graph path on a finite interval

R is the entire source family on the slow space, e.g. forward + backward.
These identities concern only the slow equation. In particular uniqueness
does not require any differentiability of the graph.
-/

/-- An ordinary mild solution on [0,T]. Values outside the interval are free. -/
structure MildOn (S : ℝ → X →L[ℝ] X) (R : ℝ → Z →L[ℝ] X)
    (T : Time) (x : Time → X) : Prop where
  cont : ContinuousOn x (Icc 0 T)
  inside : ∀ t, t ≤ T → ‖x t‖ < G.radius
  mild : ∀ t, t ≤ T → x t = S t (x 0) +
    ∫ s in Ioc (0 : ℝ) t, R (t - s) (forcing G B (x s.toNNReal))

namespace MildOn

variable {G : LocalGraph X Y} {B : Y →L[ℝ] Y →L[ℝ] Z}
  {S : ℝ → X →L[ℝ] X} {R : ℝ → Z →L[ℝ] X} {T : Time} {x y : Time → X}

theorem integrable (hx : MildOn G B S R T x) (hR : Continuous R) (t : Time) :
    IntegrableOn (fun s : ℝ => R (t - s) (forcing G B (x s.toNNReal)))
      (Ioc (0 : ℝ) T) := by
  have hmap : MapsTo Real.toNNReal (Icc (0 : ℝ) T) (Icc 0 T) := by
    intro s hs
    exact ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  have hc : ContinuousOn (fun s : ℝ => G.lift (x s.toNNReal)) (Icc (0 : ℝ) T) :=
    G.lipschitz.continuousOn.comp
      (hx.cont.comp continuous_real_toNNReal.continuousOn hmap)
      (fun s hs => hx.inside _ (hmap hs).2)
  have hq : ContinuousOn (fun s : ℝ => forcing G B (x s.toNNReal)) (Icc (0 : ℝ) T) :=
    (B.continuous.comp_continuousOn hc).clm_apply hc
  have hr : Continuous (fun s : ℝ => R (t - s)) := hR.comp (by fun_prop)
  exact (hr.continuousOn.clm_apply hq).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Propagate a mild formula backwards, using only the group and covariance laws. -/
theorem backward [CompleteSpace X] (hx : MildOn G B S R T x) (hR : Continuous R)
    (grp : ∀ u v z, S u (S v z) = S (u+v) z)
    (cov : ∀ u v z, S u (R v z) = R (u+v) z) {t : Time} (ht : t ≤ T) :
    x t = S ((t:ℝ) - T) (x T) -
      ∫ s in Ioc (t : ℝ) T, R (t - s) (forcing G B (x s.toNNReal)) := by
  have ht' : (t:ℝ) ≤ T := ht
  have h := hx.integrable hR t
  have h₁ := h.mono_set (Ioc_subset_Ioc_right ht')
  have h₂ := h.mono_set (Ioc_subset_Ioc_left t.coe_nonneg)
  have e := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h₁ h₂
  rw [Ioc_union_Ioc_eq_Ioc t.coe_nonneg ht'] at e
  have he := (S ((t:ℝ) - T)).integral_comp_comm (hx.integrable hR T)
  have ar (s : ℝ) : (t:ℝ) - T + ((T:ℝ) - s) = (t:ℝ) - s := by ring
  simp_rw [cov, ar] at he
  rw [hx.mild T le_rfl, map_add, grp, sub_add_cancel, ← he, e, hx.mild t ht]
  abel

private theorem backward_integral_bound {t u β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    {f : ℝ → X} (hf : ∀ s ∈ Ioc t u, ‖f s‖ ≤ C * Real.exp (-β*s)) :
    ‖∫ s in Ioc t u, f s‖ ≤ C * (Real.exp (-β*t) / β) := by
  have hi : IntegrableOn (fun s => C * Real.exp (-β*s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hβ) t).const_mul C
  have sub : Ioc t u ⊆ Ioi t := fun _ hs => hs.1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi t)] (fun s => C * Real.exp (-β*s)) :=
    Eventually.of_forall fun s => mul_nonneg hC (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le (hi.mono_set sub)
    ((ae_restrict_mem measurableSet_Ioc).mono hf)).trans ?_
  refine (setIntegral_mono_set hi hnn (Eventually.of_forall fun s => @sub s)).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hβ), neg_div_neg_eq]

/-- Backward uniqueness on every finite interval. In the weighted maximum norm
with exponent K + 1 the Volterra estimate costs K / (K + 1), independent of T.
This identifies the constructed solution with any backward path of the chart
having the same terminal point. -/
theorem terminal_unique [CompleteSpace X]
    (hx : MildOn G B S R T x) (hy : MildOn G B S R T y) (hR : Continuous R)
    (grp : ∀ u v z, S u (S v z) = S (u+v) z)
    (cov : ∀ u v z, S u (R v z) = R (u+v) z) (hend : x T = y T) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_nonpos.mpr T.coe_nonneg)) hR.norm.continuousOn
  let K := ‖R u‖ * (quadConst G B * (G.radius + G.radius))
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _)
    (mul_nonneg (quadConst_nonneg G B) (add_nonneg G.radius_pos.le G.radius_pos.le))
  let L := K + 1
  have hL : 0 < L := by unfold L; positivity
  let w := fun s : Time => Real.exp (L*s) * ‖x s - y s‖
  have hw : ContinuousOn w (Icc 0 T) := by
    have h : Continuous (fun s : Time => Real.exp (L*s)) := by fun_prop
    exact h.continuousOn.mul (hx.cont.sub hy.cont).norm
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr bot_le) hw
  have htT : t ≤ T := ht.2
  have htT' : (t:ℝ) ≤ T := htT
  have hw₀ (s : Time) : 0 ≤ w s := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have bound (s : Time) (hs : s ≤ T) : ‖x s - y s‖ ≤ w t * Real.exp (-L*s) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact hm (show s ∈ Icc 0 T from ⟨bot_le, hs⟩)
  have hi := (hx.integrable hR t).mono_set (Ioc_subset_Ioc_left t.coe_nonneg)
  have hj := (hy.integrable hR t).mono_set (Ioc_subset_Ioc_left t.coe_nonneg)
  have e : x t - y t = -∫ s in Ioc (t:ℝ) T,
      (R (t - s) (forcing G B (x s.toNNReal)) -
        R (t - s) (forcing G B (y s.toNNReal))) := by
    rw [integral_sub hi hj, hx.backward hR grp cov htT, hy.backward hR grp cov htT, hend]
    abel
  have he : ‖x t - y t‖ ≤ K * w t * (Real.exp (-L*t) / L) := by
    rw [e, norm_neg]
    apply backward_integral_bound hL (mul_nonneg hK (hw₀ t))
    intro s hs
    have hs₀ := t.coe_nonneg.trans hs.1.le
    have hsT := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hxs := hx.inside _ hsT
    have hys := hy.inside _ hsT
    have hsR : ‖R (t - s)‖ ≤ ‖R u‖ :=
      hu (show (t:ℝ) - s ∈ Icc (-(T:ℝ)) 0 from
        ⟨by linarith [t.coe_nonneg, hs.2], sub_nonpos.mpr hs.1.le⟩)
    have hsource := (forcing_sub_bound G B hxs hys).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hxs.le hys.le) (quadConst_nonneg G B)) (norm_nonneg _))
    have hd := bound s.toNNReal hsT
    rw [Real.coe_toNNReal _ hs₀] at hd
    rw [← map_sub]
    refine ((R (t - s)).le_of_opNorm_le_of_le hsR hsource).trans ?_
    rw [← mul_assoc, mul_assoc K]
    exact mul_le_mul_of_nonneg_left hd hK
  have hm' : w t ≤ K * w t / L := calc
    _ ≤ Real.exp (L*t) * (K * w t * (Real.exp (-L*t) / L)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := by rw [neg_mul, Real.exp_neg]; field_simp
  have hz : w t ≤ 0 := by
    have h := (le_div_iff₀ hL).mp hm'
    unfold L at h
    linarith
  intro s hs
  have hn := (bound s hs.2).trans (mul_nonpos_of_nonpos_of_nonneg hz (Real.exp_pos _).le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

end MildOn

/-- The ordinary Duhamel source family on the nonconserved slow space. -/
def Split.total (P : Split σ Z X) (s : ℝ) : Z →L[ℝ] X := P.forward s + P.backward s

theorem Split.total_continuous (P : Split σ Z X) : Continuous P.total := P.cf.add P.cb

section OrbitLemmas

variable {G B} {P : Split σ Z X} {v : Time → X} {a b r : ℝ} {g : Path X}

theorem SlowOrbit.source (hg : SlowOrbit G B P.green v a b r g) (hc : Continuous v) :
    SourceBound σ (fun s => forcing G B (orbit σ v g s)) (quadConst G B * (b+r)^2) :=
  source_bound G B (orbit_continuous hc g) hg.inside hg.slow_upper

theorem SlowOrbit.mildOn [CompleteSpace X] (hg : SlowOrbit G B P.green v a b r g)
    (hc : Continuous v) (S : ℝ → X →L[ℝ] X) (free : ∀ t : Time, v t = S t (v 0))
    (propagate : ∀ (t : Time) (s : ℝ), 0 < s → ∀ z,
      S t (P.backward (-s) z) = P.backward (t - s) z) (T : Time) :
    MildOn G B S P.total T (orbit σ v g) := by
  refine ⟨(orbit_continuous hc g).continuousOn, fun t _ => hg.inside t, ?_⟩
  intro t _
  let f := fun s => forcing G B (orbit σ v g s)
  have h (u : Time) : orbit σ v g u = v u + P.response f u :=
    congrArg (v u + ·) (hg.fixed u)
  rw [h t, h 0, free t, map_add,
    P.response_duhamel (hg.source hc) (fun u => S u) propagate t, add_assoc]
  rfl

/-- Equality on [0,T] with any chart trajectory through the endpoint.
A concrete backward chart path may be extended arbitrarily beyond T. -/
theorem SlowOrbit.agrees [CompleteSpace X] (hg : SlowOrbit G B P.green v a b r g)
    (hc : Continuous v) (S : ℝ → X →L[ℝ] X) (free : ∀ t : Time, v t = S t (v 0))
    (grp : ∀ u w z, S u (S w z) = S (u+w) z)
    (fast : ∀ u w z, S u (P.forward w z) = P.forward (u+w) z)
    (slow : ∀ u w z, S u (P.backward w z) = P.backward (u+w) z)
    {T : Time} {y : Time → X} (hy : MildOn G B S P.total T y)
    (hend : orbit σ v g T = y T) :
    EqOn (orbit σ v g) y (Icc 0 T) ∧
    ∀ M : Y, EqOn (fun t => M + G.lift (orbit σ v g t)) (fun t => M + G.lift (y t))
      (Icc 0 T) := by
  have propagate (t : Time) (s : ℝ) (_ : 0 < s) (z : Z) :
      S t (P.backward (-s) z) = P.backward (t - s) z := slow t (-s) z
  have cov (u w : ℝ) (z : Z) : S u (P.total w z) = P.total (u+w) z := by
    change S u (P.forward w z + P.backward w z) = P.forward (u+w) z + P.backward (u+w) z
    rw [map_add, fast, slow]
  have h := (hg.mildOn hc S free propagate T).terminal_unique hy P.total_continuous grp cov hend
  exact ⟨h, fun M t ht => congrArg (fun z => M + G.lift z) (h ht)⟩

theorem SlowOrbit.correction_tendsto_zero (hg : SlowOrbit G B P.green v a b r g)
    (hc : Continuous v) {N : ℝ} (hN : 0 ≤ N) {m : ℕ}
    (hu : ∀ u : ℝ, 0 ≤ u → ‖P.forward u‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u)) :
    Tendsto (fun t => g t) atTop (𝓝 0) := by
  have h := P.relative_tendsto_zero (hg.source hc) hN hu
  refine h.congr (fun t => ?_)
  change (weight σ t)⁻¹ • P.green.run _ t = g t
  rw [← hg.fixed, inv_smul_smul₀ (weight_pos σ t).ne']

end OrbitLemmas

/-! ## Inherited symmetries -/

/-- Apply one spatial translation (or any other linear symmetry) to each
of the slow, full, and source spaces. Equivariance of the local graph is
only needed on its chart. -/
structure Symmetry (P : Split σ Z X) where
  slow : X →L[ℝ] X
  full : Y →L[ℝ] Y
  src : Z →L[ℝ] Z
  slow_norm : ∀ x, ‖slow x‖ = ‖x‖
  full_norm : ∀ y, ‖full y‖ = ‖y‖
  lift : ∀ x, ‖x‖ < G.radius → G.lift (slow x) = full (G.lift x)
  bilinear : ∀ y, B (full y) (full y) = src (B y y)
  forward : ∀ u z, P.forward u (src z) = slow (P.forward u z)
  backward : ∀ u z, P.backward u (src z) = slow (P.backward u z)

namespace Symmetry

variable {G B} {P : Split σ Z X} (U : Symmetry G B P)

/-- Commutation with the concrete Green integrals. -/
theorem response [CompleteSpace X] {q : Time → Z} {A : ℝ} (hq : SourceBound σ q A)
    (t : Time) : P.response (fun s => U.src (q s)) t = U.slow (P.response q t) := by
  have e (s : ℝ) : P.density (fun r => U.src (q r)) t s = U.slow (P.density q t s) := by
    unfold Split.density
    split <;> simp only [U.forward, U.backward, map_neg]
  unfold Split.response
  simp_rw [e]
  exact U.slow.integral_comp_comm (P.integrable_density hq t)

/-- Uniqueness in the correction ball passes invariance under every translation
fixing the free orbit and equilibrium to the resulting nonlinear graph path. -/
theorem invariant [CompleteSpace X] {v : Time → X} {a b r : ℝ} {g : Path X}
    (hc : Continuous v) (hv : ∀ t, U.slow (v t) = v t)
    (hg : SlowOrbit G B P.green v a b r g)
    (uniq : ∀ h, SlowOrbit G B P.green v a b r h → h = g)
    {M : Y} (hM : U.full M = M) (t : Time) :
    U.slow (orbit σ v g t) = orbit σ v g t ∧
    U.full (M + G.lift (orbit σ v g t)) = M + G.lift (orbit σ v g t) := by
  have hb (s : Time) : ‖U.slow (g s)‖ ≤ r := by
    rw [U.slow_norm]
    exact (g.norm_coe_le_norm s).trans hg.small
  let h : Path X := ofNormedAddCommGroup (fun s => U.slow (g s))
    (U.slow.continuous.comp g.continuous) r hb
  have e (s : Time) : orbit σ v h s = U.slow (orbit σ v g s) := by
    unfold orbit
    rw [map_add, hv, map_smul]
    rfl
  have es (s : Time) : ‖orbit σ v h s‖ = ‖orbit σ v g s‖ := by rw [e, U.slow_norm]
  have ef (s : Time) : G.lift (orbit σ v h s) = U.full (G.lift (orbit σ v g s)) := by
    rw [e, U.lift _ (hg.inside s)]
  have eq : (fun s => forcing G B (orbit σ v h s)) =
      fun s => U.src (forcing G B (orbit σ v g s)) := by
    funext s
    unfold forcing
    rw [ef, U.bilinear]
  have hfix : SlowOrbit G B P.green v a b r h := by
    refine ⟨BoundedContinuousFunction.norm_le_of_nonempty.mpr hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s
      rw [eq]
      change weight σ s • U.slow (g s) = P.response _ s
      rw [U.response (hg.source hc), ← map_smul, hg.fixed]
      rfl
    · intro s
      change ‖weight σ s • U.slow (g s)‖ ≤ _
      rw [← map_smul, U.slow_norm]
      exact hg.quadratic s
    · intro s; rw [es]; exact hg.inside s
    · intro s; rw [es]; exact hg.slow_lower s
    · intro s; rw [es]; exact hg.slow_upper s
    · intro s; rw [ef, U.full_norm]; exact hg.full_lower s
    · intro s; rw [ef, U.full_norm]; exact hg.full_upper s
  have fixed := (e t).symm.trans (congrArg (fun p => orbit σ v p t) (uniq h hfix))
  exact ⟨fixed, by rw [map_add, hM, ← U.lift _ (hg.inside t), fixed]⟩

end Symmetry

/-! ## Combined nonlinear statement for Proposition 2.9 -/

/-- Any projection removing both spectral families also removes the correction. -/
theorem Split.annihilate [CompleteSpace X] (P : Split σ Z X) {f : Time → Z} {A : ℝ}
    (hf : SourceBound σ f A) (π : X →L[ℝ] X)
    (h₁ : ∀ u z, π (P.forward u z) = 0) (h₂ : ∀ u z, π (P.backward u z) = 0)
    (t : Time) : π (P.response f t) = 0 := by
  unfold Split.response
  rw [← π.integral_comp_comm (P.integrable_density hf t)]
  have h (s : ℝ) : π (P.density f t s) = 0 := by
    unfold Split.density
    split <;> simp [h₁, h₂]
  simp_rw [h]
  exact integral_zero _ _

/-- Conclusions in physical coordinates. Here v is an unscaled free orbit.
For the plane symmetry take U to be each translation in the two transverse
directions. The terminal identity compares with an independently constructed
backward path, and gives equality of the full graph paths on the same interval. -/
structure GraphTrajectory (P : Split σ Z X) (S : ℝ → X →L[ℝ] X) (M : Y)
    (v : Time → X) (a ε : ℝ) (x : Time → X) (F : Time → Y) : Prop where
  slow_cont : Continuous x
  full_cont : Continuous F
  chart : ∀ t, ‖x t‖ < G.radius
  graph : ∀ t, F t = M + G.lift (x t)
  projection : ∀ t, G.proj (F t - M) = x t
  correction : ∀ t, ‖x t - ε • v t‖ ≤ ε * (a/2) * weight σ t
  mixed : ∀ t, x t = ε • v t +
    ((∫ s in Ioc (0 : ℝ) t, P.forward (t - s) (forcing G B (x s.toNNReal))) -
      ∫ s in Ioi (t : ℝ), P.backward (t - s) (forcing G B (x s.toNNReal)))
  mild : ∀ T, MildOn G B S P.total T x
  terminal : ∀ T y, MildOn G B S P.total T y → x T = y T →
    EqOn x y (Icc 0 T) ∧ EqOn F (fun t => M + G.lift (y t)) (Icc 0 T)
  transverse : ∀ U : Symmetry G B P, U.full M = M → (∀ t, U.slow (v t) = v t) →
    ∀ t, U.slow (x t) = x t ∧ U.full (F t) = F t
  conserved : ∀ π : X →L[ℝ] X, (∀ t, π (v t) = 0) →
    (∀ u z, π (P.forward u z) = 0) → (∀ u z, π (P.backward u z) = 0) →
    ∀ t, π (x t) = 0
  decay : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ t, c * weight σ t ≤ ‖F t - M‖ ∧ ‖F t - M‖ ≤ C * weight σ t
  asymptotic : ∀ (N : ℝ) (m : ℕ), 0 ≤ N →
    (∀ u : ℝ, 0 ≤ u → ‖P.forward u‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u)) →
    Tendsto (fun t => (weight σ t)⁻¹ • (x t - ε • v t)) atTop (𝓝 0)

/-- For every sufficiently small positive amplitude, solve the mixed problem
and obtain a graph trajectory. The group and covariance laws are for the linear
propagators alone. No orbit of the nonlinear equation is an input. -/
theorem graph_trajectory [CompleteSpace X] (P : Split σ Z X)
    (S : ℝ → X →L[ℝ] X) (M : Y) (grp : ∀ u w z, S u (S w z) = S (u+w) z)
    (fast : ∀ u w z, S u (P.forward w z) = P.forward (u+w) z)
    (slow : ∀ u w z, S u (P.backward w z) = P.backward (u+w) z)
    {v : Time → X} (free : ∀ t : Time, v t = S t (v 0))
    {a b : ℝ} (hc : Continuous v) (ha : 0 < a)
    (hlo : ∀ t, a * weight σ t ≤ ‖v t‖) (hhi : ∀ t, ‖v t‖ ≤ b * weight σ t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ x F, GraphTrajectory G B P S M v a ε x F := by
  filter_upwards [self_mem_nhdsWithin, small_slowOrbit G B P.green P.rate_pos.le hc ha hlo hhi]
    with ε hε hex
  change 0 < ε at hε
  obtain ⟨g, hg, uniq⟩ := hex
  let vε := fun t => ε • v t
  let x := orbit σ vε g
  have cv : Continuous vε := continuous_const.smul hc
  have cx : Continuous x := orbit_continuous cv g
  have he (t : Time) : x t = ε • v t + P.response (fun s => forcing G B (x s)) t :=
    congrArg (ε • v t + ·) (hg.fixed t)
  have hv (t : Time) : vε t = S t (vε 0) := by
    unfold vε
    rw [map_smul, ← free t]
  have prop (t : Time) (s : ℝ) (_ : 0 < s) (z : Z) :
      S t (P.backward (-s) z) = P.backward (t - s) z := slow t (-s) z
  refine ⟨x, fun t => M + G.lift (x t), cx,
    continuous_const.add (G.lift_continuous cx hg.inside), hg.inside, fun _ => rfl,
    ?_, ?_, ?_, hg.mildOn cv S hv prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [add_sub_cancel_left]
    exact G.recover (hg.inside t)
  · intro t
    dsimp only [x, orbit, vε]
    rw [add_sub_cancel_left, norm_weight, mul_comm]
    exact mul_le_mul_of_nonneg_right ((g.norm_coe_le_norm t).trans hg.small) (weight_pos σ t).le
  · intro t
    exact (he t).trans (congrArg (ε • v t + ·) (P.response_eq (hg.source cv) t))
  · intro T y hy hend
    have eq := hg.agrees cv S hv grp fast slow hy hend
    exact ⟨eq.1, eq.2 M⟩
  · intro U hM hu t
    exact U.invariant cv (fun s => by rw [map_smul, hu]) hg uniq hM t
  · intro π hπ h₁ h₂ t
    rw [he, map_add, map_smul, hπ, smul_zero, zero_add]
    exact P.annihilate (hg.source cv) π h₁ h₂ t
  · have hp : 0 < ε * a - ε * (a / 2) := by nlinarith [mul_pos hε ha]
    let c := (ε * a - ε * (a / 2)) / (‖G.proj‖ + 1)
    let C := (G.lip : ℝ) * (ε * b + ε * (a / 2))
    refine ⟨c, max 1 C, by unfold c; positivity, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    intro t
    rw [add_sub_cancel_left]
    exact ⟨hg.full_lower t, (hg.full_upper t).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (weight_pos σ t).le)⟩
  · intro N m hN hu
    refine (hg.correction_tendsto_zero cv hN hu).congr (fun t => ?_)
    dsimp only [x, orbit, vε]
    rw [add_sub_cancel_left, inv_smul_smul₀ (weight_pos σ t).ne']

/-! ## Specialization to projected group kernels -/

/-- Linear data in the notation of Proposition 2.9. `all` is the nonconserved
projection on the source space and `fast` its part at rates ≥ 2σ. The maps may
include the projection of the original bilinear source. Only the estimates
on their images are needed. -/
structure Projected (σ : ℝ) (Z X : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  S : ℝ → X →L[ℝ] X
  all : Z →L[ℝ] X
  fast : Z →L[ℝ] X
  continuous : Continuous S
  at_zero : ∀ z, S 0 z = z
  group : ∀ u w z, S u (S w z) = S (u+w) z
  pos : 0 < σ
  β : ℝ
  N : ℝ
  m : ℕ
  n : ℕ
  gap : β < 2*σ
  nonneg : 0 ≤ N
  fast_bound : ∀ u : ℝ, 0 ≤ u →
    ‖(S u).comp fast‖ ≤ N * (1+u)^m * Real.exp (-2 * σ * u)
  intermediate_bound : ∀ u : ℝ, 0 ≤ u →
    ‖(S (-u)).comp (all - fast)‖ ≤ N * (1+u)^n * Real.exp (β * u)

namespace Projected

variable (D : Projected σ Z X)

def split : Split σ Z X :=
  Split.ofPolynomial D.pos D.gap D.nonneg D.m D.n
    (fun u => (D.S u).comp D.fast) (fun u => (D.S u).comp (D.all - D.fast))
    (D.continuous.clm_comp continuous_const) (D.continuous.clm_comp continuous_const)
    D.fast_bound D.intermediate_bound

theorem total_apply (u : ℝ) (z : Z) : D.split.total u z = D.S u (D.all z) := by
  change D.S u (D.fast z) + D.S u (D.all z - D.fast z) = _
  rw [map_sub, add_sub_cancel]

/-- Direct version with a vector φ, the group S, and two source projections.
For any requested positive amplitude cap choose a nonzero solution in that
range. The ordinary Duhamel formula involves only the total projection. -/
theorem exists_graph [CompleteSpace X] (M : Y) (φ : X) {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ t : Time, a * weight σ t ≤ ‖D.S t φ‖)
    (hhi : ∀ t : Time, ‖D.S t φ‖ ≤ b * weight σ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo (0 : ℝ) δ, ∃ x F,
      GraphTrajectory G B D.split D.S M (fun t => D.S t φ) a ε x F ∧
      (∀ t : Time, x t = D.S t (x 0) + ∫ s in Ioc (0 : ℝ) t,
        D.S (t - s) (D.all (forcing G B (x s.toNNReal)))) ∧
      Tendsto (fun t : Time => (weight σ t)⁻¹ • (x t - ε • D.S t φ)) atTop (𝓝 0) := by
  have cv : Continuous (fun t : Time => D.S t φ) :=
    (D.continuous.comp (show Continuous (fun t : Time => (t:ℝ)) by fun_prop)).clm_apply
      continuous_const
  have hv (t : Time) : D.S t φ = D.S t (D.S ((0 : Time) : ℝ) φ) := by
    rw [NNReal.coe_zero, D.at_zero]
  have h₁ (u w : ℝ) (z : Z) :
      D.S u (D.split.forward w z) = D.split.forward (u+w) z := D.group _ _ (D.fast z)
  have h₂ (u w : ℝ) (z : Z) :
      D.S u (D.split.backward w z) = D.split.backward (u+w) z :=
    D.group _ _ ((D.all - D.fast) z)
  have ev := graph_trajectory G B D.split D.S M D.group h₁ h₂ hv cv ha hlo hhi
  obtain ⟨ε, ⟨x, F, h⟩, hε⟩ := (ev.and (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨ε, hε, x, F, h, ?_, h.asymptotic D.N D.m D.nonneg D.fast_bound⟩
  intro t
  have e := (h.mild t).mild t le_rfl
  simp_rw [D.total_apply] at e
  exact e

end Projected

/-! ## Comparison of shells

All rates here are positive decay rates, i.e. minus real parts. The normalized
frequency is r = |k|/ρ. First we isolate the scalar consequences of (lower).
-/
namespace Spectral

/-- y represents |λ| + r, p the projected norm and e the dissipative norm.
The normalization inequality follows from the triangle inequality and ν ≥ ν₀. -/
def Coercive (C D d y R : ℝ) : Prop :=
  ∃ p e : ℝ, 0 ≤ p ∧ 0 ≤ e ∧ 1 ≤ p + D * e ∧
    y * p ≤ C * (1 + y) * e ∧ d * e ^ 2 ≤ R

variable {C D d y R x : ℝ}

/-- One estimate works for both large wave numbers and spectral values away
from zero. For small wave numbers use x = r. For the complementary spectrum
take x to be a fixed lower bound on |λ| + r, capped at 1. -/
theorem coercive_gap (hC : 0 < C) (hD : 0 ≤ D) (hd : 0 < d)
    (hc : Coercive C D d y R) (hx : 0 < x) (hx₁ : x ≤ 1) (hxy : x ≤ y) :
    d / (D + 2*C)^2 * x^2 ≤ R := by
  obtain ⟨p, e, _, he, hn, hpe, hR⟩ := hc
  have hy := hx.trans_le hxy
  have hp : x * p ≤ 2 * C * e := by
    apply le_of_mul_le_mul_left _ hy
    calc
      y * (x * p) = x * (y * p) := by ring
      _ ≤ x * (C * (1+y) * e) := mul_le_mul_of_nonneg_left hpe hx.le
      _ = (x * (1+y)) * (C * e) := by ring
      _ ≤ (2 * y) * (C * e) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC.le he)
        nlinarith [mul_le_mul_of_nonneg_right hx₁ hy.le]
      _ = y * (2 * C * e) := by ring
  have he' : x / (D + 2*C) ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    calc
      x ≤ x * (p + D * e) := le_mul_of_one_le_right hx.le hn
      _ = x * p + x * (D * e) := mul_add _ _ _
      _ ≤ 2 * C * e + D * e := add_le_add hp
        (mul_le_of_le_one_left (mul_nonneg hD he) hx₁)
      _ = e * (D + 2*C) := by ring
  calc
    _ = d * (x / (D + 2*C))^2 := by rw [div_pow]; ring
    _ ≤ d * e^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he' 2) hd.le
    _ ≤ R := hR

/-- Strict positivity of the quadratic coefficient follows from the dissipation
estimate and the expansion. No differentiability assumption is needed here. -/
theorem coefficient_lower {a E δ : ℝ} {rate : ℝ → ℝ}
    (hC : 0 < C) (hD : 0 ≤ D) (hd : 0 < d) (hδ : 0 < δ) (hE : 0 ≤ E)
    (expansion : ∀ r, 0 < r → r ≤ δ → |rate r - a * r^2| ≤ E * r^3)
    (lower : ∀ r, 0 < r → r ≤ δ → ∃ z, r ≤ z ∧ Coercive C D d z (rate r)) :
    d / (D + 2*C)^2 ≤ a := by
  by_contra! bad
  obtain ⟨u, hu, he⟩ := exists_pos_mul_lt (sub_pos.mpr bad) E
  let r := min u (min δ 1)
  have hr : 0 < r := lt_min hu (lt_min hδ one_pos)
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have he' : a + E * r < d / (D + 2*C)^2 := by
    have := (mul_le_mul_of_nonneg_left (show r ≤ u from min_le_left _ _) hE).trans_lt he
    linarith
  obtain ⟨z, hz, hc⟩ := lower r hr hrδ
  have hlow := coercive_gap hC hD hd hc hr hr₁ hz
  have hhigh := (abs_le.mp (expansion r hr hrδ)).2
  linarith [mul_lt_mul_of_pos_right he' (sq_pos_of_pos hr)]

/-- Finite radial branches. The error and radius are uniform over the finite
index type. The five analytic branches correspond to J = Fin 5. -/
structure Branches (J : Type*) where
  a : J → ℝ
  rate : J → ℝ → ℝ
  δ : ℝ
  E : ℝ
  δ_pos : 0 < δ
  E_nonneg : 0 ≤ E
  a_pos : ∀ j, 0 < a j
  expansion : ∀ j r, 0 < r → r ≤ δ → |rate j r - a j * r^2| ≤ E * r^3

variable {J : Type*} (L : Branches J) {ρ k κ ε : ℝ}

def Branches.scaled (ρ k : ℝ) (j : J) : ℝ := ρ * L.rate j (k / ρ)

/-- The O(ρ⁻²) error with its constant, for every wave number in range. -/
theorem Branches.scaled_error (j : J) (hρ : 0 < ρ) (hk : 0 < k) (h : k ≤ L.δ * ρ) :
    |L.scaled ρ k j - L.a j * k^2 / ρ| ≤ L.E * k^3 / ρ^2 := by
  have he := L.expansion j (k/ρ) (div_pos hk hρ) ((div_le_iff₀ hρ).mpr h)
  have e₁ : L.scaled ρ k j - L.a j * k^2 / ρ =
      ρ * (L.rate j (k/ρ) - L.a j * (k/ρ)^2) := by
    unfold Branches.scaled
    field_simp
  rw [e₁, abs_mul, abs_of_pos hρ]
  exact (mul_le_mul_of_nonneg_left he hρ.le).trans_eq (by field_simp)

/-- A common cutoff giving relative error at most 1/4 for every branch. -/
theorem Branches.cutoff {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ L.δ ∧ 4 * L.E * ε ≤ a := by
  obtain ⟨u, hu, h⟩ := exists_pos_mul_lt ha (4 * L.E)
  exact ⟨min u L.δ, lt_min hu L.δ_pos, min_le_right _ _,
    (mul_le_mul_of_nonneg_left (min_le_left u L.δ)
      (mul_nonneg (by norm_num) L.E_nonneg)).trans h.le⟩

theorem Branches.scaled_comparison (j : J)
    (hρ : 0 < ρ) (hk : 0 < k) (hkε : k ≤ ε * ρ)
    (hεδ : ε ≤ L.δ) (hE : 4 * L.E * ε ≤ L.a j) :
    3/4 * L.a j * k^2 / ρ ≤ L.scaled ρ k j ∧
    L.scaled ρ k j ≤ 5/4 * L.a j * k^2 / ρ := by
  have h := L.scaled_error j hρ hk (hkε.trans (mul_le_mul_of_nonneg_right hεδ hρ.le))
  have h' : 4 * L.E * k ≤ L.a j * ρ := calc
    _ ≤ 4 * L.E * (ε * ρ) := mul_le_mul_of_nonneg_left hkε
      (mul_nonneg (by norm_num) L.E_nonneg)
    _ = 4 * L.E * ε * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hE hρ.le
  have herr : L.E * k^3 / ρ^2 ≤ 1/4 * L.a j * k^2 / ρ := by
    field_simp
    linarith only [h']
  have hr := abs_le.mp (h.trans herr)
  constructor
  · linear_combination hr.1
  · linear_combination hr.2

/-- A candidate rate is on a radial branch at nonzero frequency, or is
covered by the complementary gap. This includes fast modes at k = 0.
No information about which shell minimizes the rate is built in. -/
def Branches.Candidate (ρ ε c k R : ℝ) : Prop :=
  c * ρ ≤ R ∨ (0 < k ∧ k ≤ ε * ρ ∧ ∃ j, R = L.scaled ρ k j)

/-- The shell alternatives for the modulus of a lattice wave number. -/
def Shell (κ k : ℝ) : Prop := k = 0 ∨ k = κ ∨ 2 * κ^2 ≤ k^2

/-- Wave number length in a cubic periodic box with fundamental frequency κ. -/
def frequency (κ : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  κ * Real.sqrt ((n 0 : ℝ)^2 + (n 1 : ℝ)^2 + (n 2 : ℝ)^2)

theorem frequency_shell (κ : ℝ) (n : Fin 3 → ℤ) : Shell κ (frequency κ n) := by
  let N := (n 0)^2 + (n 1)^2 + (n 2)^2
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have e : frequency κ n = κ * Real.sqrt N := by simp [frequency, N]
  rw [e]
  rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with h | h | h
  · left; simp [h]
  · right; left; simp [h]
  · right; right
    rw [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ N by exact_mod_cast hn), mul_comm (κ^2)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg κ)

theorem planar_frequency (κ : ℝ) : frequency κ ![1,0,0] = κ := by
  simp [frequency]

/-- A sufficient mass threshold. It need not be sharp. -/
def threshold (κ ε a c : ℝ) : ℝ := max 1 (max (κ / ε) (3/2 * a * κ^2 / c))

theorem threshold_pos (κ ε a c : ℝ) : 0 < threshold κ ε a c :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

theorem threshold_spec {a c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hρ : threshold κ ε a c ≤ ρ) :
    0 < ρ ∧ κ ≤ ε * ρ ∧ 3/2 * a * κ^2 / ρ ≤ c * ρ := by
  obtain ⟨hu, h⟩ := max_le_iff.mp hρ
  obtain ⟨hκ, ha⟩ := max_le_iff.mp h
  have hp := one_pos.trans_le hu
  refine ⟨hp, (div_le_iff₀' hε).mp hκ, ?_⟩
  exact (div_le_iff₀ hp).mpr (((div_le_iff₀' hc).mp ha).trans
    (le_mul_of_one_le_right (mul_pos hc hp).le hu))

/-- i minimizes the quadratic coefficients, while j minimizes the actual
rates on the first shell. They can differ. The bounds also apply when
different branches have equal leading coefficients. -/
structure FirstShell (ρ κ ε c : ℝ) (i j : J) : Prop where
  within : κ ≤ ε * ρ
  min_coeff : ∀ l, L.a i ≤ L.a l
  min_rate : ∀ l, L.scaled ρ κ j ≤ L.scaled ρ κ l
  error : |L.scaled ρ κ j - L.a i * κ^2 / ρ| ≤ L.E * κ^3 / ρ^2
  lower : 3/4 * L.a i * κ^2 / ρ ≤ L.scaled ρ κ j
  upper : L.scaled ρ κ j ≤ 5/4 * L.a i * κ^2 / ρ
  strict : L.scaled ρ κ j < 3/2 * L.a i * κ^2 / ρ
  other : ∀ k R, Shell κ k → L.Candidate ρ ε c k R → k ≠ κ →
    3/2 * L.a i * κ^2 / ρ ≤ R
  least : ∀ k R, Shell κ k → L.Candidate ρ ε c k R → L.scaled ρ κ j ≤ R

theorem Branches.firstShell [Finite J] [Nonempty J] {i : J} {c : ℝ}
    (hi : ∀ l, L.a i ≤ L.a l) (hκ : 0 < κ) (hε : 0 < ε) (hc : 0 < c)
    (hδ : ε ≤ L.δ) (hE : 4 * L.E * ε ≤ L.a i)
    (hρ : threshold κ ε (L.a i) c ≤ ρ) : ∃ j, FirstShell L ρ κ ε c i j := by
  obtain ⟨hp, hin, hfast⟩ := threshold_spec hε hc hρ
  obtain ⟨j, _, hj⟩ := Set.exists_min_image univ (L.scaled ρ κ) finite_univ univ_nonempty
  have hmin (l : J) := hj l (mem_univ l)
  have hd := hin.trans (mul_le_mul_of_nonneg_right hδ hp.le)
  have hi' := L.a_pos i
  have h₁ := (L.scaled_comparison i hp hκ hin hδ hE).2
  have h₂ := (L.scaled_comparison j hp hκ hin hδ (hE.trans (hi j))).1
  have hu := (hmin i).trans h₁
  have hlt : 5/4 * L.a i * κ^2 / ρ < 3/2 * L.a i * κ^2 / ρ := by
    exact (div_lt_div_iff_of_pos_right hp).mpr (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num : (5:ℝ)/4 < 3/2) hi') (sq_pos_of_pos hκ))
  have other (k R : ℝ) (hk : Shell κ k) (hR : L.Candidate ρ ε c k R) (hne : k ≠ κ) :
      3/2 * L.a i * κ^2 / ρ ≤ R := by
    rcases hR with h | ⟨hk₀, hkr, l, rfl⟩
    · exact hfast.trans h
    have hk₂ := (hk.resolve_left hk₀.ne').resolve_left hne
    calc
      _ = 3/4 * L.a i * (2 * κ^2) / ρ := by ring
      _ ≤ 3/4 * L.a l * k^2 / ρ := by
        have hl := L.a_pos l
        gcongr
        exact hi l
      _ ≤ _ := (L.scaled_comparison l hp hk₀ hkr hδ (hE.trans (hi l))).1
  refine ⟨j, hin, hi, hmin, ?_, ?_, hu, hu.trans_lt hlt, other, ?_⟩
  · have he₁ := (abs_le.mp (L.scaled_error i hp hκ hd)).2
    have he₂ := (abs_le.mp (L.scaled_error j hp hκ hd)).1
    have e : L.a i * κ^2 / ρ ≤ L.a j * κ^2 / ρ := by gcongr; exact hi j
    exact abs_le.mpr ⟨he₂.trans (sub_le_sub_left e _),
      (sub_le_sub_right (hmin i) _).trans he₁⟩
  · exact le_trans (by gcongr; exact hi j) h₂
  · intro k R hk hR
    rcases eq_or_ne k κ with rfl | hne
    · rcases hR with h | ⟨_, _, l, rfl⟩
      · exact (hu.trans hlt.le).trans (hfast.trans h)
      · exact hmin l
    · exact (hu.trans hlt.le).trans (other k R hk hR hne)

/-- Classical normalized spectral inputs. The relation lists the rates of
nonconserved eigenvalues at radial frequency r. The local classification is
needed only for |λ| + r ≤ δ. No global gap or coefficient signs are assumed. -/
structure Model (J : Type*) where
  spectrum : ℝ → ℝ → Prop
  rate : J → ℝ → ℝ
  a : J → ℝ
  δ : ℝ
  E : ℝ
  C : ℝ
  D : ℝ
  d : ℝ
  δ_pos : 0 < δ
  E_nonneg : 0 ≤ E
  C_pos : 0 < C
  D_nonneg : 0 ≤ D
  d_pos : 0 < d
  expansion : ∀ j r, 0 < r → r ≤ δ → |rate j r - a j * r^2| ≤ E * r^3
  realized : ∀ j r, 0 < r → r ≤ δ → spectrum r (rate j r)
  classified : ∀ r Q, 0 ≤ r → spectrum r Q →
    ∃ y, r ≤ y ∧ Coercive C D d y Q ∧
      (y ≤ δ → 0 < r ∧ ∃ j, Q = rate j r)

namespace Model

variable (H : Model J)

/-- Quantitative positivity of all the coefficients. -/
theorem a_lower (j : J) : H.d / (H.D + 2*H.C)^2 ≤ H.a j := by
  refine coefficient_lower H.C_pos H.D_nonneg H.d_pos H.δ_pos H.E_nonneg
    (H.expansion j) ?_
  intro r hr hδ
  obtain ⟨z, hz, h, _⟩ := H.classified r _ hr.le (H.realized j r hr hδ)
  exact ⟨z, hz, h⟩

theorem a_pos (j : J) : 0 < H.a j := by
  have hD := H.D_nonneg
  have hC := H.C_pos
  have hd := H.d_pos
  exact lt_of_lt_of_le (by positivity) (H.a_lower j)

def branches : Branches J :=
  ⟨H.a, H.rate, H.δ, H.E, H.δ_pos, H.E_nonneg, H.a_pos, H.expansion⟩

def gap (ε : ℝ) : ℝ := H.d / (H.D + 2 * H.C)^2 * (min ε 1)^2

theorem gap_pos (hε : 0 < ε) : 0 < H.gap ε := by
  have hD := H.D_nonneg
  have hC := H.C_pos
  have hd := H.d_pos
  unfold gap
  positivity

/-- The rescaled spectrum, in the original units of mass and frequency. -/
def physical (ρ k R : ℝ) : Prop := H.spectrum (k/ρ) (R/ρ)

theorem candidate (hε : 0 < ε) (hδ : ε ≤ H.δ) (hρ : 0 < ρ)
    (hk : 0 ≤ k) (h : H.physical ρ k R) : H.branches.Candidate ρ ε (H.gap ε) k R := by
  obtain ⟨z, hz, hl, hc⟩ := H.classified _ _ (div_nonneg hk hρ.le) h
  rcases le_total z ε with hs | hs
  · obtain ⟨hu, j, hj⟩ := hc (hs.trans hδ)
    right
    refine ⟨by simpa using (lt_div_iff₀ hρ).mp hu, (div_le_iff₀ hρ).mp (hz.trans hs), j, ?_⟩
    exact (div_eq_iff hρ.ne').mp hj |>.trans (mul_comm _ _)
  · left
    apply (le_div_iff₀ hρ).mp
    exact coercive_gap H.C_pos H.D_nonneg H.d_pos hl
      (lt_min hε one_pos) (min_le_right _ _) ((min_le_left _ _).trans hs)

/-- The planar branch is actually realized. The lower bound is positive and
the strict upper bound puts it below every cutoff γ ≥ Cstar/ρ. Off the first
shell every rate is at least Cstar/ρ. This includes the nonconserved k = 0 modes. -/
theorem slowest [Finite J] [Nonempty J] (hκ : 0 < κ) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ γs : ℝ,
      c₀ / ρ ≤ γs ∧ γs < Cstar / ρ ∧
      H.physical ρ (frequency κ ![1,0,0]) γs ∧
      (∀ n R, H.physical ρ (frequency κ n) R → γs ≤ R) ∧
      (∀ n R, H.physical ρ (frequency κ n) R → frequency κ n ≠ κ → Cstar / ρ ≤ R) := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image univ H.a finite_univ univ_nonempty
  have ha := H.a_pos i
  obtain ⟨ε, hε, hδ, hE⟩ := H.branches.cutoff ha
  refine ⟨threshold κ ε (H.a i) (H.gap ε), 3/4 * H.a i * κ^2, 3/2 * H.a i * κ^2,
    threshold_pos _ _ _ _, by positivity, by positivity, ?_⟩
  intro ρ hρ
  have hp := (threshold_pos _ _ _ _).trans_le hρ
  obtain ⟨j, hj⟩ := H.branches.firstShell (i := i) (fun l => hi l (mem_univ _)) hκ
    hε (H.gap_pos hε) hδ hE hρ
  have cand (n : Fin 3 → ℤ) (r : ℝ) (hr : H.physical ρ (frequency κ n) r) :=
    H.candidate hε hδ hp (show 0 ≤ frequency κ n by unfold frequency; positivity) hr
  refine ⟨H.branches.scaled ρ κ j, hj.lower, hj.strict, ?_,
    fun n r hr => hj.least _ _ (frequency_shell κ n) (cand n r hr),
    fun n r hr => hj.other _ _ (frequency_shell κ n) (cand n r hr)⟩
  rw [planar_frequency]
  unfold physical Branches.scaled
  rw [mul_div_cancel_left₀ _ hp.ne']
  exact H.realized j _ (div_pos hκ hp) (((div_le_iff₀ hp).mpr hj.within).trans hδ)

end Model

open Asymptotics

/-- Uniformize finitely many, possibly different, cubic remainders on the
right of zero. The common interval is closed at its positive endpoint. -/
theorem uniform_expansion [Finite J] [Nonempty J] {a : J → ℝ} {rate : J → ℝ → ℝ}
    (expansion : ∀ j, (fun r : ℝ => rate j r - a j * r^2) =O[𝓝[>] 0] (fun r => r^3))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u E : ℝ, 0 < u ∧ u ≤ δ ∧ 0 < E ∧
      ∀ j r, 0 < r → r ≤ u → |rate j r - a j * r^2| ≤ E * r^3 := by
  choose c hc he using (fun j => isBigO_iff'.mp (expansion j))
  obtain ⟨i, _, hi⟩ := Set.exists_max_image univ c finite_univ univ_nonempty
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, ‖rate j r - a j * r^2‖ ≤ c j * ‖r^3‖ :=
    eventually_all.mpr he
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < v at hv
  refine ⟨min δ (v/2), c i, lt_min hδ (half_pos hv), min_le_left _ _, hc i, ?_⟩
  intro j r hr hu
  have hr' : r ∈ Ioo (0:ℝ) v :=
    ⟨hr, hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hv))⟩
  have he' := hsub hr' j
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ r^3)] at he'
  exact he'.trans (mul_le_mul_of_nonneg_right (hi j (mem_univ _)) (by positivity))

/-- The cubic expansion as stated for the five normalized branches in the
paper, with lattice spacing 2π. The normalized relation is evaluated at
(|k|/ρ, γs/ρ). Local spectral classification and coercivity are inputs,
whereas the uniform mass threshold and the global strict shell comparison
are conclusions. -/
theorem slowest_of_asymptotic [Finite J] [Nonempty J]
    (spectrum : ℝ → ℝ → Prop) (rate : J → ℝ → ℝ) (a : J → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hD : 0 ≤ D) (hd : 0 < d)
    (expansion : ∀ j, (fun r : ℝ => rate j r - a j * r^2) =O[𝓝[>] 0] (fun r => r^3))
    (realized : ∀ j r, 0 < r → r ≤ δ → spectrum r (rate j r))
    (classified : ∀ r Q, 0 ≤ r → spectrum r Q →
      ∃ z, r ≤ z ∧ Coercive C D d z Q ∧ (z ≤ δ → 0 < r ∧ ∃ j, Q = rate j r)) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ γs : ℝ,
      0 < γs ∧ c₀ / ρ ≤ γs ∧ γs < Cstar / ρ ∧
      spectrum (2*Real.pi / ρ) (γs / ρ) ∧
      (∀ n R, spectrum (frequency (2*Real.pi) n / ρ) (R / ρ) → γs ≤ R) ∧
      (∀ n R, spectrum (frequency (2*Real.pi) n / ρ) (R / ρ) →
        frequency (2*Real.pi) n ≠ 2*Real.pi → Cstar / ρ ≤ R) := by
  obtain ⟨u, E, hu, huδ, hE, err⟩ := uniform_expansion expansion hδ
  let H : Model J := {
    spectrum, rate, a, δ := u, E, C, D, d, δ_pos := hu, E_nonneg := hE.le,
    C_pos := hC, D_nonneg := hD, d_pos := hd, expansion := err
    realized := fun j r hr hr' => realized j r hr (hr'.trans huδ)
    classified := by
      intro r Q hr hs
      obtain ⟨z, hz, h, h'⟩ := classified r Q hr hs
      exact ⟨z, hz, h, fun hzu => h' (hzu.trans huδ)⟩ }
  obtain ⟨ρ₀, c₀, Cstar, h₀, hc, hCstar, h⟩ := H.slowest (show 0 < 2*Real.pi by positivity)
  refine ⟨ρ₀, c₀, Cstar, h₀, hc, hCstar, ?_⟩
  intro ρ hρ
  obtain ⟨γs, hlo, hhi, planar, least, other⟩ := h ρ hρ
  rw [planar_frequency] at planar
  exact ⟨γs, (div_pos hc (h₀.trans_le hρ)).trans_le hlo, hlo, hhi, planar, least, other⟩

end Spectral

end

end ExactFluid.Slow
