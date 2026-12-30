-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib

@[expose] public section

namespace ExactFluid.Memory

/-!
# Proposition 3.1, from the linear estimate (memlin) onward
Version 1.00. Abstract fixed point, exponential memory estimates and reconstruction.

Take `I = Set.Ico 0 T` or `I = Set.Ici 0`. The proof only uses nonnegative
times and the presence of time zero. Trajectory norms are pointwise sup norms in
time, with no continuity in time required. `X` is the state space, `Y` the
starred source space, and `H` a space of bounded trajectories in `X`.

For the analytic specialization supply a complete `H` and a `System`, with
`U` the admissible sources (for example bounded measurable ones), `J` the
inclusion into the starred space, and `Q` the continuous bilinear collision
map. The linear solver must preserve initial data and satisfy `memlin`.
No closure under time truncation or time translation is needed.

* `System.existsUnique_small` and `System.G_spec` give the solution.
* `System.stability` controls simultaneous changes. `System.G_forget` and
  `System.G_history` give the two estimates stated in the proposition.
* `MildForm.lin_iff` identifies the linear solver with the damped mild
  equation. Then `MildForm.existsUnique_forced` and `MildForm.reconstruction`
  apply to the corresponding residual equations. `MildForm.reconstruction_through`
  only uses the observed projection through the time in question.
-/

noncomputable section

open Set
open scoped NNReal

variable {I : Set ℝ} {X Y H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem pastSup_le {t : I} {a : I → ℝ} {b : ℝ}
    (h : ∀ r : I, r.val ≤ t.val → a r ≤ b) : pastSup t a ≤ b := by
  refine csSup_le ⟨a t, t, le_refl t.val, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

theorem le_pastSup {t r : I} {a : I → ℝ} {b : ℝ}
    (h : ∀ u : I, u.val ≤ t.val → a u ≤ b) (hr : r.val ≤ t.val) :
    a r ≤ pastSup t a := by
  refine le_csSup ⟨b, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Weight of a source at real time `r` as seen from time `t`. -/
def weight (rate t r : ℝ) : ℝ := Real.exp (-rate * (t - r))

theorem weight_pos (rate t r : ℝ) : 0 < weight rate t r := Real.exp_pos _

theorem weight_le_one {rate t r : ℝ} (hl : 0 ≤ rate) (h : r ≤ t) :
    weight rate t r ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (sub_nonneg.mpr h))

theorem weight_chain (rate t s r : ℝ) :
    weight rate t s * weight rate s r = weight rate t r := by
  unfold weight
  rw [← Real.exp_add]
  congr 1
  ring

@[simp] theorem weight_self (rate t : ℝ) : weight rate t t = 1 := by
  simp [weight]

/-- The linear input, time evaluations and closure of the admissible source
space under pointwise operations. `lin` takes a datum and a source jointly.
The only evolution estimate in this structure is the displayed (memlin). -/
structure System (I : Set ℝ) (X Y H : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  start : (0 : ℝ) ∈ I
  nonneg : ∀ t : I, 0 ≤ t.val
  ev : I → H →ₗ[ℝ] X
  ev_le : ∀ t g, ‖ev t g‖ ≤ ‖g‖
  norm_le : ∀ g : H, ∀ b : ℝ, (∀ t, ‖ev t g‖ ≤ b) → ‖g‖ ≤ b
  J : X →L[ℝ] Y
  Q : X →L[ℝ] X →L[ℝ] Y
  U : Submodule ℝ (I → Y)
  J_mem : ∀ p : H, (fun t => J (ev t p)) ∈ U
  Q_mem : ∀ g h : H, (fun t => Q (ev t g) (ev t h)) ∈ U
  lin : (X × U) →ₗ[ℝ] H
  initial : ∀ x N, ev ⟨0, start⟩ (lin (x, N)) = x
  A : ℝ
  one_le_A : 1 ≤ A
  rate : ℝ
  rate_pos : 0 < rate
  memlin : ∀ (x : X) (N : U) (t : I),
    ‖ev t (lin (x, N))‖ ≤ A * (Real.exp (-rate * t.val) * ‖x‖ +
      pastSup t (fun r => weight rate t.val r.val * ‖N.val r‖))

namespace System

variable (S : System I X Y H)

theorem norm_le_iff {g : H} {b : ℝ} : ‖g‖ ≤ b ↔ ∀ t : I, ‖S.ev t g‖ ≤ b :=
  ⟨fun hg t => (S.ev_le t g).trans hg, S.norm_le g b⟩

def liftJ (p : H) : S.U := ⟨_, S.J_mem p⟩

def liftQ (g h : H) : S.U := ⟨_, S.Q_mem g h⟩

/-- One linear solve with the nonlinearity evaluated on the given path. -/
def step (p : H) (x : X) (g : H) : H :=
  S.lin (x, S.liftJ p + S.liftQ g g)

/-- Mild equation in the solution operator formulation. -/
def Solves (p : H) (x : X) (g : H) : Prop := S.step p x g = g

theorem initial_of_solves {p g : H} {x : X} (hg : S.Solves p x g) :
    S.ev ⟨0, S.start⟩ g = x := by
  rw [← show S.step p x g = g from hg]
  exact S.initial _ _

theorem A_pos : 0 < S.A := lt_of_lt_of_le zero_lt_one S.one_le_A

/-- Apply (memlin) with any upper bound on the weighted source. -/
theorem linear_bound (x : X) (N : S.U) (t : I) {b : ℝ}
    (hb : ∀ r : I, r.val ≤ t.val → weight S.rate t.val r.val * ‖N.val r‖ ≤ b) :
    ‖S.ev t (S.lin (x, N))‖ ≤ S.A * (weight S.rate t.val 0 * ‖x‖ + b) := by
  refine (S.memlin x N t).trans (mul_le_mul_of_nonneg_left ?_ S.A_pos.le)
  rw [show weight S.rate t.val 0 = Real.exp (-S.rate * t.val) by simp [weight]]
  exact add_le_add le_rfl (pastSup_le hb)

theorem linear_uniform (x : X) (N : S.U) {b : ℝ} (hb : ∀ r : I, ‖N.val r‖ ≤ b) :
    ‖S.lin (x, N)‖ ≤ S.A * (‖x‖ + b) := by
  apply S.norm_le
  intro t
  refine (S.linear_bound x N t (b := b) ?_).trans ?_
  · intro r hr
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one S.rate_pos.le hr)).trans (hb r)
  · exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one S.rate_pos.le (S.nonneg t)))
      le_rfl) S.A_pos.le

/-- Linear estimate at each intermediate time, with weights referred to
one common endpoint. The identity for products of weights preserves the rate. -/
theorem linear_weighted (x : X) (N : S.U) {t : I} {b : ℝ}
    (hb : ∀ u : I, u.val ≤ t.val → weight S.rate t.val u.val * ‖N.val u‖ ≤ b)
    (r : I) (hr : r.val ≤ t.val) :
    weight S.rate t.val r.val * ‖S.ev r (S.lin (x, N))‖ ≤
      S.A * (weight S.rate t.val 0 * ‖x‖ + b) := by
  have hw := weight_pos S.rate t.val r.val
  have hN : ∀ u : I, u.val ≤ r.val →
      weight S.rate r.val u.val * ‖N.val u‖ ≤ b / weight S.rate t.val r.val := by
    intro u hu
    apply (le_div_iff₀' hw).mpr
    rw [← mul_assoc, weight_chain]
    exact hb u (hu.trans hr)
  refine (mul_le_mul_of_nonneg_left (S.linear_bound x N r hN) hw.le).trans ?_
  rw [mul_left_comm, mul_add, ← mul_assoc, weight_chain, mul_div_cancel₀ _ hw.ne']

/-- Local Lipschitz bound for the quadratic source on the radius-`R` ball. -/
def lip (R : ℝ) : ℝ := 2 * ‖S.Q‖ * R

theorem lip_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ S.lip R := by
  unfold lip
  positivity

theorem quadratic_sub {g h : X} {R : ℝ} (hg : ‖g‖ ≤ R) (hh : ‖h‖ ≤ R) :
    ‖S.Q g g - S.Q h h‖ ≤ S.lip R * ‖g - h‖ := by
  have e : S.Q g g - S.Q h h = S.Q (g - h) g + S.Q h (g - h) := by
    rw [map_sub, map_sub]
    change _ = S.Q g g - S.Q h g + (S.Q h g - S.Q h h)
    abel_nf
  rw [e]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ ‖S.Q‖ * ‖g - h‖ * R + ‖S.Q‖ * R * ‖g - h‖ :=
      add_le_add (S.Q.le_of_opNorm₂_le_of_le le_rfl le_rfl hg)
        (S.Q.le_of_opNorm₂_le_of_le le_rfl hh le_rfl)
    _ = _ := by unfold lip; ring

theorem step_sub (p q : H) (x y : X) (g h : H) :
    S.step p x g - S.step q y h =
      S.lin (x - y, (S.liftJ p - S.liftJ q) + (S.liftQ g g - S.liftQ h h)) := by
  unfold step
  rw [← map_sub]
  congr 1
  apply Prod.ext
  · rfl
  · change S.liftJ p + S.liftQ g g - (S.liftJ q + S.liftQ h h) = _
    abel_nf

theorem step_lipschitz (p : H) (x : X) {R : ℝ} {g h : H}
    (hg : ‖g‖ ≤ R) (hh : ‖h‖ ≤ R) :
    ‖S.step p x g - S.step p x h‖ ≤ S.A * S.lip R * ‖g - h‖ := by
  rw [S.step_sub, sub_self, sub_self, zero_add, mul_assoc]
  have hd : ∀ r : I, ‖(S.liftQ g g - S.liftQ h h).val r‖ ≤ S.lip R * ‖g - h‖ := by
    intro r
    refine (S.quadratic_sub ((S.ev_le r g).trans hg) ((S.ev_le r h).trans hh)).trans ?_
    rw [← map_sub]
    exact mul_le_mul_of_nonneg_left (S.ev_le r _) (S.lip_nonneg ((norm_nonneg _).trans hg))
  simpa only [norm_zero, zero_add] using S.linear_uniform (0 : X) _ hd

/-- The same constant works for the solution ball and the memory bounds. -/
def C : ℝ := 2 * S.A * (1 + ‖S.J‖)

theorem one_le_C : 1 ≤ S.C := by
  have hA := S.one_le_A
  have ha := S.A_pos
  unfold C
  nlinarith [mul_nonneg ha.le (norm_nonneg S.J)]

theorem C_pos : 0 < S.C := lt_of_lt_of_le zero_lt_one S.one_le_C

/-- A positive threshold depending only on the linear constant and the
two operator norms, independent of the time domain. -/
def epsilon : ℝ := 1 / (4 * S.A * (‖S.Q‖ + 1) * S.C)

theorem epsilon_pos : 0 < S.epsilon := by
  have ha := S.A_pos
  have hc := S.C_pos
  unfold epsilon
  positivity

theorem small : S.A * S.lip (S.C * S.epsilon) ≤ 1 / 2 := by
  have ha := S.A_pos
  have hc := S.C_pos
  have h : 4 * S.A * (‖S.Q‖ + 1) * S.C * S.epsilon = 1 := by
    unfold epsilon
    exact mul_one_div_cancel (by positivity)
  have h0 := mul_nonneg (mul_nonneg ha.le hc.le) S.epsilon_pos.le
  unfold lip
  linarith only [h, h0]

theorem step_zero {p : H} {x : X} (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    ‖S.step p x 0‖ ≤ S.C * S.epsilon / 2 := by
  have hN : ∀ r : I, ‖(S.liftJ p + S.liftQ 0 0).val r‖ ≤ ‖S.J‖ * S.epsilon := by
    intro r
    change ‖S.J (S.ev r p) + S.Q (S.ev r 0) (S.ev r 0)‖ ≤ _
    simp only [map_zero, add_zero]
    exact S.J.le_of_opNorm_le_of_le le_rfl ((S.ev_le r _).trans hp)
  refine (S.linear_uniform x _ hN).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add hx le_rfl) S.A_pos.le).trans ?_
  unfold C
  exact le_of_eq (by ring)

theorem step_half (p : H) (x : X) {g h : H}
    (hg : ‖g‖ ≤ S.C * S.epsilon) (hh : ‖h‖ ≤ S.C * S.epsilon) :
    ‖S.step p x g - S.step p x h‖ ≤ 1 / 2 * ‖g - h‖ :=
  (S.step_lipschitz p x hg hh).trans (mul_le_mul_of_nonneg_right S.small (norm_nonneg _))

theorem step_ball {p : H} {x : X} (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon)
    {g : H} (hg : ‖g‖ ≤ S.C * S.epsilon) : ‖S.step p x g‖ ≤ S.C * S.epsilon := by
  have hz : ‖(0 : H)‖ ≤ S.C * S.epsilon := by
    rw [norm_zero]
    exact mul_nonneg S.C_pos.le S.epsilon_pos.le
  have hl := S.step_half p x hg hz
  rw [sub_zero] at hl
  linarith only [hg, hl, S.step_zero hp hx, norm_sub_norm_le (S.step p x g) (S.step p x 0)]

/-- Uniqueness in the full small ball, with no smallness assumption on the
prescribed input needed for this implication. -/
theorem unique {p g h : H} {x : X} (eg : S.Solves p x g) (eh : S.Solves p x h)
    (hg : ‖g‖ ≤ S.C * S.epsilon) (hh : ‖h‖ ≤ S.C * S.epsilon) : g = h := by
  have hd := S.step_half p x hg hh
  rw [show S.step p x g = g from eg, show S.step p x h = h from eh] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hd]))

/-- Banach's theorem on the closed trajectory ball gives a genuine solution. -/
theorem existsUnique_small [CompleteSpace H] {p : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    ∃! g : H, S.Solves p x g ∧ ‖g‖ ≤ S.C * S.epsilon := by
  let B := Metric.closedBall (0 : H) (S.C * S.epsilon)
  have hB : IsComplete B := Metric.isClosed_closedBall.isComplete
  have mem : ∀ g : H, g ∈ B ↔ ‖g‖ ≤ S.C * S.epsilon := by
    intro g
    simp only [B, Metric.mem_closedBall, dist_zero_right]
  have hzero : (0 : H) ∈ B := (mem _).2 (by
    rw [norm_zero]
    exact mul_nonneg S.C_pos.le S.epsilon_pos.le)
  have hmap : MapsTo (S.step p x) B B :=
    fun g hg => (mem _).2 (S.step_ball hp hx ((mem g).1 hg))
  let k : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hc : ContractingWith k (hmap.restrict (S.step p x) B B) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1 : ℝ) / 2 < 1
      norm_num
    · intro g h
      change dist (S.step p x g.val) (S.step p x h.val) ≤ (1 : ℝ) / 2 * dist g.val h.val
      rw [dist_eq_norm, dist_eq_norm]
      exact S.step_half p x ((mem _).1 g.property) ((mem _).1 h.property)
  obtain ⟨g, hg, eg, _⟩ :=
    ContractingWith.exists_fixedPoint' hB hmap hc hzero (edist_ne_top _ _)
  exact ⟨g, ⟨eg, (mem g).1 hg⟩, fun h hh => S.unique hh.1 eg hh.2 ((mem g).1 hg)⟩

/-- The functional of the given small history and datum. -/
def G [CompleteSpace H] (p : H) (x : X)
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) : H :=
  (S.existsUnique_small hp hx).exists.choose

theorem G_spec [CompleteSpace H] {p : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    S.Solves p x (S.G p x hp hx) ∧ ‖S.G p x hp hx‖ ≤ S.C * S.epsilon :=
  (S.existsUnique_small hp hx).exists.choose_spec

theorem G_initial [CompleteSpace H] {p : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    S.ev ⟨0, S.start⟩ (S.G p x hp hx) = x :=
  S.initial_of_solves (S.G_spec hp hx).1

/-! ## Weighted estimates for arbitrary pairs of small solutions -/

/-- Exponentially weighted size on a finite past interval. -/
def pastNorm (t : I) (g : H) : ℝ :=
  pastSup t (fun r => weight S.rate t.val r.val * ‖S.ev r g‖)

theorem weighted_ev_le (g : H) {t r : I} (hr : r.val ≤ t.val) :
    weight S.rate t.val r.val * ‖S.ev r g‖ ≤ ‖g‖ :=
  (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one S.rate_pos.le hr)).trans (S.ev_le r g)

theorem le_pastNorm (g : H) {t r : I} (hr : r.val ≤ t.val) :
    weight S.rate t.val r.val * ‖S.ev r g‖ ≤ S.pastNorm t g :=
  le_pastSup (t := t) (r := r) (a := fun u => weight S.rate t.val u.val * ‖S.ev u g‖)
    (fun _ hu => S.weighted_ev_le g hu) hr

theorem ev_le_pastNorm (t : I) (g : H) : ‖S.ev t g‖ ≤ S.pastNorm t g := by
  simpa only [weight_self, one_mul] using S.le_pastNorm g (t := t) (r := t) le_rfl

theorem pastNorm_nonneg (t : I) (g : H) : 0 ≤ S.pastNorm t g :=
  (norm_nonneg _).trans (S.ev_le_pastNorm t g)

theorem pastNorm_le (t : I) (g : H) : S.pastNorm t g ≤ ‖g‖ :=
  pastSup_le (fun _ hr => S.weighted_ev_le g hr)

theorem weighted_J_sub (p q : H) {t r : I} (hr : r.val ≤ t.val) :
    weight S.rate t.val r.val * ‖(S.liftJ p - S.liftJ q).val r‖ ≤
      ‖S.J‖ * S.pastNorm t (p - q) := by
  change weight S.rate t.val r.val * ‖S.J (S.ev r p) - S.J (S.ev r q)‖ ≤ _
  rw [← map_sub, ← map_sub]
  refine (mul_le_mul_of_nonneg_left (S.J.le_opNorm _) (weight_pos _ _ _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (S.le_pastNorm (p - q) hr) (norm_nonneg _)

theorem weighted_Q_sub {g h : H} {R : ℝ} (hg : ‖g‖ ≤ R) (hh : ‖h‖ ≤ R)
    {t r : I} (hr : r.val ≤ t.val) :
    weight S.rate t.val r.val * ‖(S.liftQ g g - S.liftQ h h).val r‖ ≤
      S.lip R * S.pastNorm t (g - h) := by
  have hd := S.quadratic_sub ((S.ev_le r g).trans hg) ((S.ev_le r h).trans hh)
  refine (mul_le_mul_of_nonneg_left hd (weight_pos _ _ _).le).trans ?_
  rw [← map_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (S.le_pastNorm (g - h) hr)
    (S.lip_nonneg ((norm_nonneg _).trans hg))

theorem pastNorm_step_sub (p q : H) (x y : X) {g h : H} {R : ℝ}
    (hg : ‖g‖ ≤ R) (hh : ‖h‖ ≤ R) (t : I) :
    S.pastNorm t (S.step p x g - S.step q y h) ≤
      S.A * (weight S.rate t.val 0 * ‖x - y‖ +
        (‖S.J‖ * S.pastNorm t (p - q) + S.lip R * S.pastNorm t (g - h))) := by
  rw [S.step_sub]
  apply pastSup_le
  apply S.linear_weighted
  intro r hr
  change weight S.rate t.val r.val *
    ‖(S.liftJ p - S.liftJ q).val r + (S.liftQ g g - S.liftQ h h).val r‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _ _).le).trans ?_
  rw [mul_add]
  exact add_le_add (S.weighted_J_sub p q hr) (S.weighted_Q_sub hg hh hr)

/-- Absorb the quadratic term without losing any of the exponential rate.
This also permits simultaneous changes to both the history and the datum. -/
theorem stability {p q g h : H} {x y : X}
    (eg : S.Solves p x g) (eh : S.Solves q y h)
    (hg : ‖g‖ ≤ S.C * S.epsilon) (hh : ‖h‖ ≤ S.C * S.epsilon) (t : I) :
    S.pastNorm t (g - h) ≤
      2 * S.A * (weight S.rate t.val 0 * ‖x - y‖ + ‖S.J‖ * S.pastNorm t (p - q)) := by
  have hstep := S.pastNorm_step_sub p q x y hg hh t
  rw [show S.step p x g = g from eg, show S.step q y h = h from eh] at hstep
  have hsmall := mul_le_mul_of_nonneg_right S.small (S.pastNorm_nonneg t (g - h))
  linarith only [hstep, hsmall]

theorem stability_C {p q g h : H} {x y : X}
    (eg : S.Solves p x g) (eh : S.Solves q y h)
    (hg : ‖g‖ ≤ S.C * S.epsilon) (hh : ‖h‖ ≤ S.C * S.epsilon) (t : I) :
    ‖S.ev t g - S.ev t h‖ ≤
      S.C * (weight S.rate t.val 0 * ‖x - y‖ + S.pastNorm t (p - q)) := by
  rw [← map_sub]
  refine (S.ev_le_pastNorm t _).trans ((S.stability eg eh hg hh t).trans ?_)
  unfold C
  rw [mul_assoc (2 * S.A)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) S.A_pos.le)
  have h0 := mul_nonneg (norm_nonneg S.J)
    (mul_nonneg (weight_pos S.rate t.val 0).le (norm_nonneg (x - y)))
  linarith only [h0, S.pastNorm_nonneg t (p - q)]

@[simp] theorem pastNorm_zero (t : I) : S.pastNorm t 0 = 0 :=
  le_antisymm ((S.pastNorm_le t 0).trans (norm_zero.le)) (S.pastNorm_nonneg t _)

/-- Estimate (forget) for any pair satisfying the same forced equation. -/
theorem forget {p g h : H} {x y : X}
    (eg : S.Solves p x g) (eh : S.Solves p y h)
    (hg : ‖g‖ ≤ S.C * S.epsilon) (hh : ‖h‖ ≤ S.C * S.epsilon) (t : I) :
    ‖S.ev t g - S.ev t h‖ ≤ S.C * Real.exp (-S.rate * t.val) * ‖x - y‖ := by
  simpa only [sub_self, pastNorm_zero, add_zero, weight, sub_zero, mul_assoc] using
    S.stability_C eg eh hg hh t

theorem G_forget [CompleteSpace H] {p : H} {x y : X}
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) (hy : ‖y‖ ≤ S.epsilon) (t : I) :
    ‖S.ev t (S.G p x hp hx) - S.ev t (S.G p y hp hy)‖ ≤
      S.C * Real.exp (-S.rate * t.val) * ‖x - y‖ :=
  S.forget (S.G_spec hp hx).1 (S.G_spec hp hy).1 (S.G_spec hp hx).2 (S.G_spec hp hy).2 t

/-- A history which vanishes on `(s,t]` contributes only its exponentially
discounted size through `s`. No condition is imposed beyond `t`. -/
theorem pastNorm_of_vanish {s t : I} (hst : s.val ≤ t.val) (d : H)
    (hd : ∀ r : I, s.val < r.val → r.val ≤ t.val → S.ev r d = 0) :
    S.pastNorm t d = weight S.rate t.val s.val * S.pastNorm s d := by
  apply le_antisymm
  · apply pastSup_le
    intro r hr
    rcases le_or_gt r.val s.val with hrs | hrs
    · have h := mul_le_mul_of_nonneg_left (S.le_pastNorm d hrs) (weight_pos S.rate t.val s.val).le
      rwa [← mul_assoc, weight_chain] at h
    · rw [hd r hrs hr, norm_zero, mul_zero]
      exact mul_nonneg (weight_pos _ _ _).le (S.pastNorm_nonneg s d)
  · apply (le_div_iff₀' (weight_pos _ _ _)).mp
    apply pastSup_le
    intro r hr
    apply (le_div_iff₀' (weight_pos _ _ _)).mpr
    rw [← mul_assoc, weight_chain]
    exact S.le_pastNorm d (hr.trans hst)

theorem pastNorm_le_sup (t : I) (g : H) :
    S.pastNorm t g ≤ pastSup t (fun r => ‖S.ev r g‖) := by
  apply pastSup_le
  intro r hr
  refine (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one S.rate_pos.le hr)).trans ?_
  exact le_pastSup (r := r) (a := fun u => ‖S.ev u g‖) (fun u _ => S.ev_le u g) hr

/-- Changes confined to `[0,s]` among the times visible at `t`. The endpoint
`s` may change as well. The supremum is on the changed interval only. -/
theorem history {p q g h : H} {x : X}
    (eg : S.Solves p x g) (eh : S.Solves q x h)
    (hg : ‖g‖ ≤ S.C * S.epsilon) (hh : ‖h‖ ≤ S.C * S.epsilon)
    {s t : I} (hst : s.val ≤ t.val)
    (agree : ∀ r : I, s.val < r.val → r.val ≤ t.val → S.ev r p = S.ev r q) :
    ‖S.ev t g - S.ev t h‖ ≤ S.C * Real.exp (-S.rate * (t.val - s.val)) *
      pastSup s (fun r => ‖S.ev r p - S.ev r q‖) := by
  have hd := S.stability_C eg eh hg hh t
  rw [sub_self, norm_zero, mul_zero, zero_add] at hd
  refine hd.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ S.C_pos.le
  have hzero : ∀ r : I, s.val < r.val → r.val ≤ t.val → S.ev r (p - q) = 0 := by
    intro r hrs hrt
    rw [map_sub, agree r hrs hrt, sub_self]
  rw [S.pastNorm_of_vanish hst _ hzero]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
  simpa only [map_sub] using S.pastNorm_le_sup s (p - q)

theorem G_history [CompleteSpace H] {p q : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hq : ‖q‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon)
    {s t : I} (hst : s.val ≤ t.val)
    (agree : ∀ r : I, s.val < r.val → r.val ≤ t.val → S.ev r p = S.ev r q) :
    ‖S.ev t (S.G p x hp hx) - S.ev t (S.G q x hq hx)‖ ≤
      S.C * Real.exp (-S.rate * (t.val - s.val)) *
        pastSup s (fun r => ‖S.ev r p - S.ev r q‖) :=
  S.history (S.G_spec hp hx).1 (S.G_spec hq hx).1
    (S.G_spec hp hx).2 (S.G_spec hq hx).2 hst agree

theorem G_causal [CompleteSpace H] {p q : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hq : ‖q‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) (t : I)
    (agree : ∀ r : I, r.val ≤ t.val → S.ev r p = S.ev r q) :
    S.ev t (S.G p x hp hx) = S.ev t (S.G q x hq hx) := by
  have h := S.G_history hp hq hx (s := t) (t := t) le_rfl (fun r _ hr => agree r hr)
  have hz : pastSup t (fun r => ‖S.ev r p - S.ev r q‖) ≤ 0 := by
    apply pastSup_le
    intro r hr
    rw [agree r hr, sub_self, norm_zero]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact h.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg S.C_pos.le (Real.exp_pos _).le) hz)

/-! ## Reconstruction from the undamped mild equation -/

theorem zero_small : ‖(0 : X)‖ ≤ S.epsilon := by
  rw [norm_zero]
  exact S.epsilon_pos.le

theorem small_of_div {f : H} (hf : ‖f‖ ≤ S.epsilon / S.C) : ‖f‖ ≤ S.epsilon := by
  have hc := (le_div_iff₀ S.C_pos).mp hf
  exact (le_mul_of_one_le_right (norm_nonneg f) S.one_le_C).trans hc

theorem datum_small {f : H} (hf : ‖f‖ ≤ S.epsilon / S.C) :
    ‖S.ev ⟨0, S.start⟩ f‖ ≤ S.epsilon :=
  (S.ev_le _ _).trans (S.small_of_div hf)

/-- If the trajectory satisfies the forced identity, uniqueness recovers it,
and suppressing the datum has the claimed error. -/
theorem recover [CompleteSpace H] {p f : H} (hp : ‖p‖ ≤ S.epsilon)
    (hf : ‖f‖ ≤ S.epsilon / S.C) (he : S.Solves p (S.ev ⟨0, S.start⟩ f) f) :
    f = S.G p (S.ev ⟨0, S.start⟩ f) hp (S.datum_small hf) ∧
    ∀ t : I, ‖S.ev t f - S.ev t (S.G p 0 hp S.zero_small)‖ ≤
      S.C * Real.exp (-S.rate * t.val) * ‖S.ev ⟨0, S.start⟩ f‖ := by
  have hb : ‖f‖ ≤ S.C * S.epsilon := (S.small_of_div hf).trans
    (le_mul_of_one_le_left S.epsilon_pos.le S.one_le_C)
  obtain ⟨eg, hg⟩ := S.G_spec hp (S.datum_small hf)
  obtain ⟨ez, hz⟩ := S.G_spec hp S.zero_small
  refine ⟨S.unique he eg hb hg, fun t => ?_⟩
  simpa only [sub_zero] using S.forget he ez hb hz t

end System

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A linear mild formulation, needed only to pass from an independently
given undamped equation to the memory equation. For example `residual (g,x)`
can be the path minus free propagation of `x` minus the linear gain integral,
and `duhamel` the free source integral. The target `E` can be a space of
functions. The equivalence is entirely linear, for arbitrary sources `N`.
The projection need only act pointwise. Idempotence plays no role. -/
structure MildForm (S : System I X Y H) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  P : X →ₗ[ℝ] X
  project : H →ₗ[ℝ] H
  project_eval : ∀ t g, S.ev t (project g) = P (S.ev t g)
  residual : (H × X) →ₗ[ℝ] E
  duhamel : S.U →ₗ[ℝ] E
  lin_iff : ∀ (x : X) (N : S.U) (g : H), S.lin (x, N) = g ↔
    residual (g, x) + duhamel (S.liftJ (project g)) = duhamel N

namespace MildForm

variable {S : System I X Y H} (M : MildForm S E)

/-- Mild equation with the original, undamped linear part. -/
def Undamped (x : X) (f : H) : Prop :=
  M.residual (f, x) = M.duhamel (S.liftQ f f)

/-- Mild equation with the term `-P g` on the right-hand side and the
independently specified history `p`. -/
def Forced (p : H) (x : X) (g : H) : Prop :=
  M.residual (g, x) + M.duhamel (S.liftJ (M.project g)) =
    M.duhamel (S.liftJ p) + M.duhamel (S.liftQ g g)

theorem forced_iff {p g : H} {x : X} :
    M.Forced p x g ↔ S.Solves p x g := by
  unfold Forced System.Solves System.step
  rw [M.lin_iff, map_add]

theorem existsUnique_forced [CompleteSpace H] {p : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    ∃! g : H, M.Forced p x g ∧ ‖g‖ ≤ S.C * S.epsilon := by
  simpa only [M.forced_iff] using S.existsUnique_small hp hx

theorem G_forced [CompleteSpace H] {p : H} {x : X}
    (hp : ‖p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    M.Forced p x (S.G p x hp hx) :=
  M.forced_iff.mpr (S.G_spec hp hx).1

theorem existsUnique_forced_pointwise [CompleteSpace H] {p : H} {x : X}
    (hp : ∀ t : I, ‖S.ev t p‖ ≤ S.epsilon) (hx : ‖x‖ ≤ S.epsilon) :
    ∃! g : H, M.Forced p x g ∧ ∀ t : I, ‖S.ev t g‖ ≤ S.C * S.epsilon := by
  simpa only [S.norm_le_iff] using M.existsUnique_forced (S.norm_le p _ hp) hx

/-- Adding the projected source exactly cancels the damping. -/
theorem undamped_iff_forced {x : X} {f : H} :
    M.Undamped x f ↔ M.Forced (M.project f) x f := by
  unfold Undamped Forced
  rw [add_comm (M.residual _), add_right_inj]

theorem undamped_iff_solves {x : X} {f : H} :
    M.Undamped x f ↔ S.Solves (M.project f) x f :=
  M.undamped_iff_forced.trans M.forced_iff

theorem undamped_initial {x : X} {f : H} (he : M.Undamped x f) :
    S.ev ⟨0, S.start⟩ f = x :=
  S.initial_of_solves (M.undamped_iff_solves.mp he)

/-- Reconstruction in Proposition 3.1. The hypothesis on `f` is the
undamped equation, containing no evaluation of the solution functional. -/
theorem reconstruction [CompleteSpace H] {f : H} {x : X}
    (he : M.Undamped x f) (hf : ‖f‖ ≤ S.epsilon / S.C)
    (hp : ‖M.project f‖ ≤ S.epsilon) :
    f = S.G (M.project f) (S.ev ⟨0, S.start⟩ f) hp (S.datum_small hf) ∧
    ∀ t : I, ‖S.ev t f - S.ev t (S.G (M.project f) 0 hp S.zero_small)‖ ≤
      S.C * Real.exp (-S.rate * t.val) * ‖S.ev ⟨0, S.start⟩ f‖ := by
  apply S.recover hp hf
  rw [M.undamped_initial he]
  exact M.undamped_iff_solves.mp he

/-- A pointwise bound on the observed fields is enough for reconstruction. -/
theorem project_le {f : H} {b : ℝ} (hp : ∀ r : I, ‖M.P (S.ev r f)‖ ≤ b) :
    ‖M.project f‖ ≤ b := by
  apply S.norm_le
  intro r
  rw [M.project_eval]
  exact hp r

/-- Reconstruction at a single time accepts any small continuation of the
observed history. The proof also covers the endpoint of a finite history. -/
theorem reconstruction_through [CompleteSpace H] {f p : H} {x : X}
    (he : M.Undamped x f) (hf : ∀ r : I, ‖S.ev r f‖ ≤ S.epsilon / S.C)
    (hP : ∀ r : I, ‖M.P (S.ev r f)‖ ≤ S.epsilon) (hp : ‖p‖ ≤ S.epsilon)
    (t : I) (hobs : ∀ r : I, r.val ≤ t.val → S.ev r p = M.P (S.ev r f)) :
    S.ev t f = S.ev t (S.G p (S.ev ⟨0, S.start⟩ f) hp
      (S.datum_small (S.norm_le f _ hf))) ∧
    ‖S.ev t f - S.ev t (S.G p 0 hp S.zero_small)‖ ≤
      S.C * Real.exp (-S.rate * t.val) * ‖S.ev ⟨0, S.start⟩ f‖ := by
  have agree : ∀ r : I, r.val ≤ t.val → S.ev r (M.project f) = S.ev r p := by
    intro r hr
    rw [M.project_eval, hobs r hr]
  have hb := S.norm_le f _ hf
  have hproj := M.project_le hP
  obtain ⟨hrec, herr⟩ := M.reconstruction he hb hproj
  constructor
  · exact (congrArg (S.ev t) hrec).trans (S.G_causal hproj hp (S.datum_small hb) t agree)
  · rw [← S.G_causal hproj hp S.zero_small t agree]
    exact herr t

end MildForm
end
end ExactFluid.Memory
