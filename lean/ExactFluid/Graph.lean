-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

namespace ExactFluid.Graph

/-! # Bounded pasts and the invariant graph

Time here is age, so that 0 denotes the endpoint and T denotes physical time -T.
The slow space E may be the closed ball of radius 3δ with its induced metric.
This avoids the need to extend a trial graph outside its domain. F is the fast
space and S is the space of sources. No time continuity of the fast variable
is used. The comparison argument uses ordinary suprema of bounded functions.

The main result is System.invariant_graph_of_finite. It gives a unique map
satisfying System.Properties from finite prescribed-source solvers. The
alternative System.existsUnique_graph starts directly at the backward
path and bounded linear past inputs. System.comparison proves Lemma 2.5
independently of either existence theorem. System.Solvable.contraction
is the contraction of the graph transform itself.
-/

noncomputable section
open Set Filter Real
open scoped Topology NNReal BoundedContinuousFunction

/-- Common upper bound C for the linear estimates, slow, intermediate and fast
rates γ, μ, ν, nonlinear bound ε and damping Lipschitz bound K.
In the notation of the paper these rates can be γ₁, the chosen comparison
rate and γ' respectively. The function θ in System includes the factor κ. -/
structure Rates where
  δ : ℝ
  C : ℝ
  ε : ℝ
  K : ℝ
  γ : ℝ
  μ : ℝ
  ν : ℝ
  δpos : 0 < δ
  Cpos : 0 < C
  εnn : 0 ≤ ε
  Knn : 0 ≤ K
  μpos : 0 < μ
  gap : γ < μ
  fast : μ ≤ ν

namespace Rates
variable (r : Rates)

def radius : ℝ := r.C * r.ε * r.δ
def slowGain : ℝ := r.C * r.ε * (r.μ - r.γ)⁻¹
def fastGain : ℝ := r.C * (r.ε + r.K * r.radius)
def Small : Prop := 4 * (r.slowGain + r.fastGain) < 1

theorem radius_nn : 0 ≤ r.radius :=
  mul_nonneg (mul_nonneg r.Cpos.le r.εnn) r.δpos.le

theorem slowGain_nn : 0 ≤ r.slowGain :=
  mul_nonneg (mul_nonneg r.Cpos.le r.εnn) (inv_nonneg.mpr (sub_nonneg.mpr r.gap.le))

theorem fastGain_nn : 0 ≤ r.fastGain :=
  mul_nonneg r.Cpos.le (add_nonneg r.εnn (mul_nonneg r.Knn r.radius_nn))

theorem fastGain_eq : r.fastGain = r.C * r.ε * (1 + r.C * (r.K * r.δ)) := by
  unfold fastGain radius
  ring

/-- The damping Lipschitz constant may grow like 1/δ. Only its product
with δ enters the threshold for ε. -/
theorem small_of_bound {M : ℝ} (hK : r.K * r.δ ≤ M)
    (hε : 4 * r.C * r.ε * ((r.μ - r.γ)⁻¹ + 1 + r.C * M) < 1) : r.Small := by
  unfold Small slowGain
  rw [r.fastGain_eq]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK r.Cpos.le)
    (mul_nonneg r.Cpos.le r.εnn)
  linarith only [h, hε]

theorem factor_lt_one (hs : r.Small) : 4 * r.fastGain < 1 := by
  unfold Small at hs
  linarith [r.slowGain_nn]

theorem radius_le (hs : r.Small) : r.radius ≤ r.δ := by
  have h : r.C * r.ε ≤ r.fastGain :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg r.Knn r.radius_nn)) r.Cpos.le
  exact mul_le_of_le_one_left r.δpos.le (by linarith [r.factor_lt_one hs])

/-- The backward Gronwall kernel applied to an exponential majorant. -/
theorem kernel_le (t : ℝ) :
    (∫ s in (0 : ℝ)..t, exp (r.γ * (t - s)) * exp (r.μ * s)) ≤
      (r.μ - r.γ)⁻¹ * exp (r.μ * t) := by
  have hd := sub_pos.mpr r.gap
  have eq : (fun s => exp (r.γ * (t - s)) * exp (r.μ * s)) =
      fun s => exp (r.γ * t) * exp ((r.μ - r.γ) * s) := by
    funext s
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left exp hd.ne', smul_eq_mul, integral_exp,
    mul_zero, exp_zero]
  calc
    _ ≤ exp (r.γ * t) * ((r.μ - r.γ)⁻¹ * exp ((r.μ - r.γ) * t)) := by
      gcongr
      exact sub_le_self _ zero_le_one
    _ = _ := by
      rw [mul_left_comm, ← exp_add]
      congr 2
      ring

/-- The finite fast kernel transports the same exponential majorant. -/
theorem decay_le {t s : ℝ} (hts : t ≤ s) :
    exp (-r.ν * (s - t)) ≤ exp (-r.μ * s) * exp (r.μ * t) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr r.fast) (sub_nonneg.mpr hts)]

theorem decay_mul_le {t s : ℝ} (hts : t ≤ s) :
    exp (-r.ν * (s - t)) * exp (r.μ * s) ≤ exp (r.μ * t) := by
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr r.fast) (sub_nonneg.mpr hts)]

theorem decay_tendsto : Tendsto (fun T => exp (-r.μ * T)) atTop (𝓝 0) := by
  simp only [neg_mul]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop r.μpos)

end Rates

/-- Absorb estimates for arbitrary exponential majorants by taking the least
one. The function need only be bounded above, even for a noncompact domain. -/
theorem absorb {I : Set ℝ} {w : ℝ → ℝ} {B d b q : ℝ}
    (hi : I.Nonempty) (hw : ∀ t ∈ I, 0 ≤ w t) (hb : ∀ t ∈ I, w t ≤ B)
    (hsmall : 4 * q < 1)
    (step : ∀ A : ℝ, 0 ≤ A → (∀ t ∈ I, w t ≤ A) →
      ∀ t ∈ I, w t ≤ b + q * (2 * A + d)) :
    ∀ t ∈ I, w t ≤ 2 * b + 2 * q * d := by
  let A := sSup (w '' I)
  have bd : BddAbove (w '' I) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hb t ht⟩
  have hA : ∀ t ∈ I, w t ≤ A := fun t ht => le_csSup bd ⟨t, ht, rfl⟩
  obtain ⟨u, hu⟩ := hi
  have ha := (hw u hu).trans (hA u hu)
  have h : A ≤ b + q * (2 * A + d) := by
    apply csSup_le (show (w '' I).Nonempty from ⟨w u, u, hu, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact step A ha hA t ht
  intro t ht
  apply (hA t ht).trans
  linarith only [h, mul_nonneg (sub_nonneg.mpr hsmall.le) ha]

variable {E F S : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedAddCommGroup S]

/-- A slow and a fast component, parametrized by age. Values outside the
interval under consideration play no role. -/
structure Path (E F : Type*) where
  x : ℝ → E
  z : ℝ → F

def Path.shift (p : Path E F) (u : ℝ) : Path E F :=
  ⟨fun t => p.x (t + u), fun t => p.z (t + u)⟩

/-- The two forced equations on [0,T] in age coordinates. The slow estimate
is backward Gronwall with a prescribed upper bound on the source difference.
The fast estimate is the linear source estimate with any upper bound B on the
discounted source, including the difference of the two damping coefficients.
Neither estimate refers to a graph or assumes a nonlinear comparison. -/
structure System (r : Rates) (E F S : Type*) [MetricSpace E] [NormedAddCommGroup F]
    [NormedAddCommGroup S] where
  diam : ∀ x x' : E, dist x x' ≤ 6 * r.δ
  N : E → F → S
  θ : E → ℝ
  θnn : ∀ x, 0 ≤ θ x
  source : ∀ x z, ‖z‖ ≤ r.δ → ‖N x z‖ ≤ r.ε * r.δ
  sourceLip : ∀ x x' z z', ‖z‖ ≤ r.δ → ‖z'‖ ≤ r.δ →
    dist (N x z) (N x' z') ≤ r.ε * (dist x x' + dist z z')
  dampLip : ∀ x x', dist (θ x) (θ x') ≤ r.K * dist x x'
  Slow : ℝ → (ℝ → E) → (ℝ → S) → Prop
  Fast : ℝ → (ℝ → ℝ) → (ℝ → S) → (ℝ → F) → Prop
  slowEstimate : ∀ {T x x' n n'}, Slow T x n → Slow T x' n' → ∀ t ∈ Icc 0 T,
    ∀ D : ℝ, 0 ≤ D → (∀ s ∈ Icc 0 t, dist (n s) (n' s) ≤ D * exp (r.μ * s)) →
    dist (x t) (x' t) ≤ exp (r.γ * t) * dist (x 0) (x' 0) +
      r.C * D * ∫ s in (0 : ℝ)..t, exp (r.γ * (t - s)) * exp (r.μ * s)
  /-- Only required for coefficients already occurring in a solution. -/
  fastZero : ∀ {T a n z}, Fast T a n z → (∀ t ∈ Icc 0 T, 0 ≤ a t) → Fast T a 0 0
  fastEstimate : ∀ {T a a' n n' z z'}, Fast T a n z → Fast T a' n' z' →
    ∀ t ∈ Icc 0 T, ∀ B : ℝ, 0 ≤ B →
    (∀ s ∈ Icc t T, exp (-r.ν * (s - t)) *
      (dist (n s) (n' s) + dist (a s) (a' s) * ‖z' s‖) ≤ B) →
    dist (z t) (z' t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (z' T) + B)

variable {r : Rates}

/-! ## Helpers for supplying the estimates in System -/

/-- Use the usual integral version of the backward Gronwall bound to fill
the slowEstimate field. Only the scalar integrand needs to be integrable. -/
theorem slowEstimate_of_gronwall
    {Slow : ℝ → (ℝ → E) → (ℝ → S) → Prop}
    (gronwall : ∀ {T x x' n n'}, Slow T x n → Slow T x' n' → ∀ t ∈ Icc 0 T,
      IntervalIntegrable (fun s => exp (r.γ * (t - s)) * dist (n s) (n' s))
        MeasureTheory.volume 0 t ∧
      dist (x t) (x' t) ≤ exp (r.γ * t) * dist (x 0) (x' 0) +
        r.C * ∫ s in (0 : ℝ)..t, exp (r.γ * (t - s)) * dist (n s) (n' s))
    {T x x' n n'} (hx : Slow T x n) (hx' : Slow T x' n') (t : ℝ) (ht : t ∈ Icc 0 T)
    (D : ℝ) (_hD : 0 ≤ D) (hd : ∀ s ∈ Icc 0 t, dist (n s) (n' s) ≤ D * exp (r.μ * s)) :
    dist (x t) (x' t) ≤ exp (r.γ * t) * dist (x 0) (x' 0) +
      r.C * D * ∫ s in (0 : ℝ)..t, exp (r.γ * (t - s)) * exp (r.μ * s) := by
  obtain ⟨hi, h⟩ := gronwall hx hx' t ht
  apply h.trans
  rw [mul_assoc r.C D, ← intervalIntegral.integral_const_mul D]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ r.Cpos.le
  have hc : Continuous (fun s => D * (exp (r.γ * (t - s)) * exp (r.μ * s))) := by fun_prop
  apply intervalIntegral.integral_mono_on ht.1 hi (hc.intervalIntegrable _ _)
  intro s hs
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left (hd s hs) (exp_pos _).le

/-- Use the single-source fast estimate and the linear difference equation
to fill the fastEstimate field. The map j includes fast states into the
source space, with its norm absorbed in the choice of the source norm. -/
theorem fastEstimate_of_source [NormedSpace ℝ S]
    {Fast : ℝ → (ℝ → ℝ) → (ℝ → S) → (ℝ → F) → Prop}
    (j : F → S) (hj : ∀ b, ‖j b‖ ≤ ‖b‖)
    (subtract : ∀ {T a a' n n' z z'}, Fast T a n z → Fast T a' n' z' →
      Fast T a (fun s => n s - n' s - (a s - a' s) • j (z' s)) (z - z'))
    (source : ∀ {T a n z}, Fast T a n z → ∀ t ∈ Icc 0 T, ∀ B : ℝ, 0 ≤ B →
      (∀ s ∈ Icc t T, exp (-r.ν * (s - t)) * ‖n s‖ ≤ B) →
      ‖z t‖ ≤ r.C * (exp (-r.ν * (T - t)) * ‖z T‖ + B))
    {T a a' n n' z z'} (hz : Fast T a n z) (hz' : Fast T a' n' z')
    (t : ℝ) (ht : t ∈ Icc 0 T) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ s ∈ Icc t T, exp (-r.ν * (s - t)) *
      (dist (n s) (n' s) + dist (a s) (a' s) * ‖z' s‖) ≤ B) :
    dist (z t) (z' t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (z' T) + B) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply source (subtract hz hz') t ht B hB
  intro s hs
  apply le_trans _ (h s hs)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (norm_sub_le _ _).trans
  rw [norm_smul, dist_eq_norm, dist_eq_norm]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hj _) (norm_nonneg _)) _

/-- The diameter hypothesis in System when the slow domain is the closed
3δ ball of an arbitrary normed additive group. -/
theorem ball_diam {X : Type*} [NormedAddCommGroup X]
    (a b : {v : X // ‖v‖ ≤ 3 * r.δ}) : dist a b ≤ 6 * r.δ := by
  change dist a.val b.val ≤ _
  apply (dist_le_norm_add_norm _ _).trans
  linarith only [a.property, b.property]

namespace System
variable (L : System r E F S)

/-- Input y drives the source, while z is the output of the fast equation. -/
def forcing (x : ℝ → E) (y : ℝ → F) : ℝ → S := fun t => L.N (x t) (y t)

structure Driven (T : ℝ) (p : Path E F) (y : ℝ → F) : Prop where
  bound : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ r.δ
  slow : L.Slow T p.x (L.forcing p.x y)
  fast : L.Fast T (L.θ ∘ p.x) (L.forcing p.x y) p.z

/-- Solutions staying in the box. -/
def Segment (T : ℝ) (p : Path E F) : Prop := L.Driven T p p.z
def Past (p : Path E F) : Prop := ∀ T : ℝ, 0 ≤ T → L.Segment T p

variable {L} {T : ℝ} {p p' : Path E F} {y y' : ℝ → F}

/-- The finite fast estimate compared with the zero solution at the same
damping. This also gives the small bound on the entire output along a past. -/
theorem Driven.norm_le (hp : L.Driven T p y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖p.z t‖ ≤ r.C * (exp (-r.μ * T) * exp (r.μ * t) * ‖p.z T‖ + r.ε * r.δ) := by
  have hz := L.fastZero hp.fast (fun s _ => L.θnn _)
  have h := L.fastEstimate hp.fast hz t ht (r.ε * r.δ) (mul_nonneg r.εnn r.δpos.le)
  simp only [Pi.zero_apply, dist_zero_right, dist_self, zero_mul, add_zero] at h
  have hν := r.μpos.le.trans r.fast
  apply le_trans (h ?_)
  · gcongr
    · exact r.Cpos.le
    · exact r.decay_le ht.2
  · intro s hs
    have h1 : exp (-r.ν * (s - t)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν)
        (sub_nonneg.mpr hs.1))
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (L.source _ _ (hp.bound s ⟨ht.1.trans hs.1, hs.2⟩))

theorem past_bound (hp : ∀ T : ℝ, 0 ≤ T → L.Driven T p y)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖p.z t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖p.z t‖ ≤ r.radius := by
  obtain ⟨M, hM⟩ := hbd
  have hlim := (((r.decay_tendsto.mul_const (exp (r.μ * t))).mul_const M).add_const
    (r.ε * r.δ)).const_mul r.C
  have h : ‖p.z t‖ ≤ r.C * (0 * exp (r.μ * t) * M + r.ε * r.δ) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with T hT
    have h0 := ht.trans hT
    apply ((hp T h0).norm_le (t := t) ⟨ht, hT⟩).trans
    have := r.Cpos
    gcongr
    exact hM T h0
  simpa [Rates.radius, mul_assoc] using h

end System

/-- Total error in the two components. -/
def Path.error (p p' : Path E F) (t : ℝ) :=
  dist (p.x t) (p'.x t) + dist (p.z t) (p'.z t)

theorem Path.error_nn (p p' : Path E F) (t : ℝ) : 0 ≤ p.error p' t :=
  add_nonneg dist_nonneg dist_nonneg

theorem discounted_le_iff {t a b : ℝ} :
    exp (-r.μ * t) * a ≤ b ↔ a ≤ b * exp (r.μ * t) := by
  rw [neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm]

namespace System
variable {L : System r E F S} {T d : ℝ} {p p' : Path E F} {y y' : ℝ → F}

/-- The slow response to a prescribed source difference. -/
theorem slow_response {x x' : ℝ → E} {n n' : ℝ → S} {t D : ℝ}
    (hx : L.Slow T x n) (hx' : L.Slow T x' n') (ht : t ∈ Icc 0 T) (hD : 0 ≤ D)
    (hn : ∀ s ∈ Icc 0 t, dist (n s) (n' s) ≤ D * exp (r.μ * s)) :
    exp (-r.μ * t) * dist (x t) (x' t) ≤
      dist (x 0) (x' 0) + r.C * D * (r.μ - r.γ)⁻¹ := by
  rw [discounted_le_iff]
  apply (L.slowEstimate hx hx' t ht D hD hn).trans
  calc
    _ ≤ exp (r.μ * t) * dist (x 0) (x' 0) +
        r.C * D * ((r.μ - r.γ)⁻¹ * exp (r.μ * t)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right r.gap.le ht.1)) dist_nonneg)
        (mul_le_mul_of_nonneg_left (r.kernel_le t) (mul_nonneg r.Cpos.le hD))
    _ = _ := by ring

/-- This one input inequality covers both trial graphs (d = sup distance)
and actual solutions (d = 0). Only the reference fast output must be small. -/
structure Pair (L : System r E F S) (T d : ℝ) (p p' : Path E F) (y y' : ℝ → F) : Prop where
  left : L.Driven T p y
  right : L.Driven T p' y'
  output : ∀ t ∈ Icc 0 T, ‖p.z t‖ ≤ r.δ
  refSmall : ∀ t ∈ Icc 0 T, ‖p'.z t‖ ≤ r.radius
  dnn : 0 ≤ d
  inputs : ∀ t ∈ Icc 0 T, dist (y t) (y' t) ≤ p.error p' t + d

namespace Pair

/-- The common source majorant used by both equations. -/
theorem source_le (h : L.Pair T d p p' y y') {A : ℝ}
    (ha : ∀ t ∈ Icc 0 T, exp (-r.μ * t) * p.error p' t ≤ A)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    dist (L.forcing p.x y s) (L.forcing p'.x y' s) ≤
      r.ε * (2 * A + d) * exp (r.μ * s) := by
  have herr := discounted_le_iff.mp (ha s hs)
  have hx : dist (p.x s) (p'.x s) ≤ p.error p' s := le_add_of_nonneg_right dist_nonneg
  have hd : d ≤ d * exp (r.μ * s) :=
    le_mul_of_one_le_right h.dnn (one_le_exp_iff.mpr (mul_nonneg r.μpos.le hs.1))
  apply (L.sourceLip _ _ _ _ (h.left.bound s hs) (h.right.bound s hs)).trans
  rw [mul_assoc r.ε]
  apply mul_le_mul_of_nonneg_left _ r.εnn
  linarith only [hx, h.inputs s hs, herr, hd]

theorem slow_le (h : L.Pair T d p p' y y') {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ t ∈ Icc 0 T, exp (-r.μ * t) * p.error p' t ≤ A)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    exp (-r.μ * t) * dist (p.x t) (p'.x t) ≤
      dist (p.x 0) (p'.x 0) + r.slowGain * (2 * A + d) := by
  have hB : 0 ≤ 2 * A + d := add_nonneg (by positivity) h.dnn
  have hD := mul_nonneg r.εnn hB
  apply (slow_response h.left.slow h.right.slow ht hD
    (fun s hs => h.source_le ha ⟨hs.1, hs.2.trans ht.2⟩)).trans
  unfold Rates.slowGain
  exact le_of_eq (by ring)

theorem fast_le (h : L.Pair T d p p' y y') {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ t ∈ Icc 0 T, exp (-r.μ * t) * p.error p' t ≤ A)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    exp (-r.μ * t) * dist (p.z t) (p'.z t) ≤
      r.C * exp (-r.μ * T) * dist (p.z T) (p'.z T) + r.fastGain * (2 * A + d) := by
  let B := (r.ε + r.K * r.radius) * (2 * A + d)
  have hB : 0 ≤ B := mul_nonneg (add_nonneg r.εnn (mul_nonneg r.Knn r.radius_nn))
    (add_nonneg (by positivity) h.dnn)
  rw [discounted_le_iff]
  apply (L.fastEstimate h.left.fast h.right.fast t ht _
    (mul_nonneg hB (exp_pos (r.μ * t)).le) ?_).trans
  · calc
      _ ≤ r.C * (exp (-r.μ * T) * exp (r.μ * t) * dist (p.z T) (p'.z T) +
          B * exp (r.μ * t)) := by
        have := r.Cpos
        gcongr
        exact r.decay_le ht.2
      _ = _ := by unfold Rates.fastGain B; ring
  · intro s hs
    have hs' : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    have hx : dist (p.x s) (p'.x s) ≤ (2 * A + d) * exp (r.μ * s) := by
      apply le_trans (show dist (p.x s) (p'.x s) ≤ p.error p' s from
        le_add_of_nonneg_right dist_nonneg)
      apply (discounted_le_iff.mp (ha s hs')).trans
      exact mul_le_mul_of_nonneg_right (by linarith [h.dnn]) (exp_pos _).le
    have hd := mul_le_mul (L.dampLip (p.x s) (p'.x s)) (h.refSmall s hs')
      (norm_nonneg _) (mul_nonneg r.Knn dist_nonneg)
    have hd' := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx r.Knn)
      r.radius_nn)
    calc
      _ ≤ exp (-r.ν * (s - t)) * (B * exp (r.μ * s)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        apply (add_le_add (h.source_le ha hs') hd').trans
        unfold B
        exact le_of_eq (by ring)
      _ = B * (exp (-r.ν * (s - t)) * exp (r.μ * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (r.decay_mul_le hs.1) hB

end Pair
end System

namespace Rates
variable (r : Rates)

/-- Contribution from the initial fast error at age T, using the box bound. -/
def tail (T : ℝ) := r.C * exp (-r.μ * T) * (2 * r.δ)

theorem tail_nn (T : ℝ) : 0 ≤ r.tail T :=
  mul_nonneg (mul_nonneg r.Cpos.le (exp_pos _).le) (by have := r.δpos; positivity)

theorem tail_tendsto : Tendsto r.tail atTop (𝓝 0) := by
  unfold tail
  simpa only [mul_zero, zero_mul] using (r.decay_tendsto.const_mul r.C).mul_const (2 * r.δ)

end Rates

namespace System
variable {L : System r E F S} {T d : ℝ} {p p' : Path E F} {y y' : ℝ → F}

namespace Pair

theorem dist_le (h : L.Pair T d p p' y y') (hs : r.Small) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (p.z t) (p'.z t) ≤ 2 * r.δ := by
  calc
    _ ≤ ‖p.z t‖ + ‖p'.z t‖ := dist_le_norm_add_norm _ _
    _ ≤ r.δ + r.δ := add_le_add (h.output _ ht) ((h.refSmall _ ht).trans (r.radius_le hs))
    _ = _ := (two_mul _).symm

theorem initial_le (h : L.Pair T d p p' y y') (hs : r.Small) (hT : 0 ≤ T) :
    r.C * exp (-r.μ * T) * dist (p.z T) (p'.z T) ≤ r.tail T :=
  mul_le_mul_of_nonneg_left (h.dist_le hs ⟨hT, le_rfl⟩)
    (mul_nonneg r.Cpos.le (exp_pos _).le)

/-- Comparison for the entire slow-fast pair on a finite interval. -/
theorem error_le (h : L.Pair T d p p' y y') (hs : r.Small) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, exp (-r.μ * t) * p.error p' t ≤
      2 * (dist (p.x 0) (p'.x 0) + r.tail T) + 2 * (r.slowGain + r.fastGain) * d := by
  refine absorb (B := 6 * r.δ + 2 * r.δ) ⟨0, le_rfl, hT⟩
    (fun t _ => mul_nonneg (exp_pos _).le (p.error_nn p' t)) ?_ hs ?_
  · intro t ht
    have hexp : exp (-r.μ * t) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.μpos.le) ht.1)
    exact (mul_le_of_le_one_left (p.error_nn p' t) hexp).trans
      (add_le_add (L.diam _ _) (h.dist_le hs ht))
  · intro A hA ha t ht
    rw [Path.error, mul_add]
    have hsum := add_le_add (h.slow_le hA ha ht) (h.fast_le hA ha ht)
    linarith only [hsum, h.initial_le hs hT]

/-- Recover a small Lipschitz constant for the fast component after absorption. -/
theorem fast_error_le (h : L.Pair T d p p' y y') (hs : r.Small) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    exp (-r.μ * t) * dist (p.z t) (p'.z t) ≤
      2 * r.tail T + 4 * r.fastGain * (dist (p.x 0) (p'.x 0) + d) := by
  have hT := ht.1.trans ht.2
  have hA : 0 ≤ 2 * (dist (p.x 0) (p'.x 0) + r.tail T) + d :=
    add_nonneg (mul_nonneg (by norm_num) (add_nonneg dist_nonneg (r.tail_nn _))) h.dnn
  have hq : 2 * (r.slowGain + r.fastGain) ≤ 1 := by unfold Rates.Small at hs; linarith
  have hz := h.fast_le hA (fun s hs' => (h.error_le hs hT s hs').trans
    (add_le_add_right (mul_le_of_le_one_left h.dnn hq) _)) ht
  have htail := mul_le_of_le_one_left (r.tail_nn T) (r.factor_lt_one hs).le
  linarith only [hz, h.initial_le hs hT, htail, mul_nonneg r.fastGain_nn h.dnn]

end Pair

/-- Sending the initial time to the infinite past eliminates the transient.
This works at every fixed age t and also yields uniqueness of the driven pair
when the endpoint and inputs agree in the sense of Pair with d = 0. -/
theorem past_comparison (hs : r.Small)
    (h : ∀ T : ℝ, 0 ≤ T → L.Pair T d p p' y y') {t : ℝ} (ht : 0 ≤ t) :
    exp (-r.μ * t) * p.error p' t ≤ 2 * dist (p.x 0) (p'.x 0) + 2 * (r.slowGain + r.fastGain) * d ∧
    exp (-r.μ * t) * dist (p.z t) (p'.z t) ≤
      4 * r.fastGain * (dist (p.x 0) (p'.x 0) + d) := by
  constructor
  · have hlim := ((r.tail_tendsto.const_add (dist (p.x 0) (p'.x 0))).const_mul 2).add_const
      (2 * (r.slowGain + r.fastGain) * d)
    simp only [add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with T htT
    have hT := ht.trans htT
    exact (h T hT).error_le hs hT t ⟨ht, htT⟩
  · have hlim := (r.tail_tendsto.const_mul 2).add_const
      (4 * r.fastGain * (dist (p.x 0) (p'.x 0) + d))
    simp only [mul_zero, zero_add] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with T htT
    exact (h T (ht.trans htT)).fast_error_le hs ⟨ht, htT⟩

theorem Segment.pair_past (hp : L.Segment T p) (hq : L.Past p') (hT : 0 ≤ T) :
    L.Pair T 0 p p' p.z p'.z := by
  have href : ∀ t : ℝ, 0 ≤ t → ‖p'.z t‖ ≤ r.δ :=
    fun t ht => (hq t ht).bound t ⟨ht, le_rfl⟩
  exact ⟨hp, hq T hT, hp.bound, fun _ ht => past_bound hq ⟨r.δ, href⟩ ht.1, le_rfl,
    fun t _ => by rw [add_zero]; exact le_add_of_nonneg_left dist_nonneg⟩

/-- Quantitative backward dependence of entire trajectories in the box. -/
theorem Past.error_le (hp : L.Past p) (hq : L.Past p') (hs : r.Small)
    {t : ℝ} (ht : 0 ≤ t) :
    p.error p' t ≤ 2 * dist (p.x 0) (p'.x 0) * exp (r.μ * t) := by
  have h := past_comparison hs (fun T hT => (hp T hT).pair_past hq hT) ht
  simpa only [mul_zero, add_zero] using discounted_le_iff.mp h.1

theorem Past.unique (hp : L.Past p) (hq : L.Past p') (hs : r.Small)
    (he : p.x 0 = p'.x 0) {t : ℝ} (ht : 0 ≤ t) : p.x t = p'.x t ∧ p.z t = p'.z t := by
  have h := hp.error_le hq hs ht
  rw [he, dist_self, mul_zero, zero_mul, Path.error] at h
  exact ⟨dist_le_zero.mp ((le_add_of_nonneg_right dist_nonneg).trans h),
    dist_le_zero.mp ((le_add_of_nonneg_left dist_nonneg).trans h)⟩

variable (L) in
/-- Lemma 2.5. The constant 4C is independent of the duration. At equal
slow endpoints the full error is exactly the fast error. -/
theorem comparison (hs : r.Small) (hT : 0 ≤ T) (hp : L.Segment T p)
    (hq : L.Past p') (he : p.x 0 = p'.x 0) :
    dist (p.z 0) (p'.z 0) ≤ 4 * r.C * r.δ * exp (-r.μ * T) := by
  have hb := (hp.pair_past hq hT).error_le hs hT 0 ⟨le_rfl, hT⟩
  simp only [Path.error, he, dist_self, mul_zero, exp_zero, one_mul, zero_add, add_zero] at hb
  apply hb.trans
  unfold Rates.tail
  exact le_of_eq (by ring)

end System

/-! ## Complete space for the graph transform -/

def trialSet (r : Rates) (E F : Type*) [MetricSpace E] [NormedAddCommGroup F] :
    Set (E →ᵇ F) :=
  {h | (∀ x, ‖h x‖ ≤ r.radius) ∧ ∀ x x', dist (h x) (h x') ≤ dist x x'}

abbrev Trial (r : Rates) (E F : Type*) [MetricSpace E] [NormedAddCommGroup F] :=
  ↥(trialSet r E F)

namespace Trial
variable (r E F)

theorem closed : IsClosed (trialSet r E F) := by
  unfold trialSet
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_le ?_ continuous_const)
    (isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_le ?_ continuous_const)
  · fun_prop
  · fun_prop

instance [CompleteSpace F] : CompleteSpace (Trial r E F) :=
  (closed E F r).isComplete.completeSpace_coe

instance : Nonempty (Trial r E F) :=
  ⟨⟨0, fun _ => by change ‖(0 : F)‖ ≤ r.radius; rw [norm_zero]; exact r.radius_nn,
    fun x x' => by simp⟩⟩

variable {r E F}

theorem norm_le (h : Trial r E F) (x : E) : ‖h.val x‖ ≤ r.radius := h.property.1 x

theorem lip (h : Trial r E F) (x x' : E) : dist (h.val x) (h.val x') ≤ dist x x' :=
  h.property.2 x x'

theorem eval_dist (h h' : Trial r E F) (x x' : E) :
    dist (h.val x) (h'.val x') ≤ dist x x' + dist h h' :=
  (dist_triangle _ (h.val x') _).trans
    (add_le_add (h.lip x x') (BoundedContinuousFunction.dist_coe_le_dist x'))

end Trial

namespace System
variable (L : System r E F S)

/-- A slow orbit obtained by inserting the trial function, without solving
the nonlinear fast equation. -/
def Backward (h : Trial r E F) (x : ℝ → E) : Prop :=
  Continuous x ∧ ∀ T : ℝ, 0 ≤ T → L.Slow T x (L.forcing x (h.val ∘ x))

/-- The two existence inputs. The second problem has prescribed damping
and prescribed source independent of the unknown z. -/
structure Solvable : Prop where
  backward : ∀ (h : Trial r E F) (a : E), ∃ x : ℝ → E, x 0 = a ∧ L.Backward h x
  linearPast : ∀ (h : Trial r E F) (x : ℝ → E), L.Backward h x →
    ∃ z : ℝ → F, (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ M) ∧
      ∀ T : ℝ, 0 ≤ T → L.Fast T (L.θ ∘ x) (L.forcing x (h.val ∘ x)) z

/-- Time translation and locality of the two forced equations. -/
structure Autonomous : Prop where
  slowRestrict : ∀ {T u : ℝ} {x : ℝ → E} {n m : ℝ → S}, 0 ≤ T → 0 ≤ u →
    L.Slow (T + u) x n → (∀ t ∈ Icc 0 T, m t = n (t + u)) →
    L.Slow T (fun t => x (t + u)) m
  fastRestrict : ∀ {T u : ℝ} {a : ℝ → ℝ} {n m : ℝ → S} {z : ℝ → F}, 0 ≤ T → 0 ≤ u →
    L.Fast (T + u) a n z → (∀ t ∈ Icc 0 T, m t = n (t + u)) →
    L.Fast T (fun t => a (t + u)) m (fun t => z (t + u))

/-- A driven history with an independent bounded fast output. -/
structure Response (h : Trial r E F) (a : E) (p : Path E F) : Prop where
  endpoint : p.x 0 = a
  run : ∀ T : ℝ, 0 ≤ T → L.Driven T p (h.val ∘ p.x)
  bounded : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖p.z t‖ ≤ M

variable {L} {p p' : Path E F} {a a' : E} {h h' : Trial r E F}

theorem Solvable.exists_response (sol : L.Solvable) (hs : r.Small) (h : Trial r E F) (a : E) :
    ∃ p, L.Response h a p := by
  obtain ⟨x, hx, hb⟩ := sol.backward h a
  obtain ⟨z, hz, hf⟩ := sol.linearPast h x hb
  exact ⟨⟨x, z⟩, hx, fun T hT =>
    ⟨fun t _ => (h.norm_le (x t)).trans (r.radius_le hs), hb.2 T hT, hf T hT⟩, hz⟩

namespace Response

theorem norm_le (hp : L.Response h a p) {t : ℝ} (ht : 0 ≤ t) :
    ‖p.z t‖ ≤ r.radius := past_bound hp.run hp.bounded ht

theorem shift (hp : L.Response h a p) (aut : L.Autonomous) {u : ℝ} (hu : 0 ≤ u) :
    L.Response h (p.x u) (p.shift u) := by
  obtain ⟨M, hm⟩ := hp.bounded
  refine ⟨by simp [Path.shift], ?_, M, fun t ht => hm _ (add_nonneg ht hu)⟩
  intro T hT
  have hr := hp.run (T + u) (add_nonneg hT hu)
  exact ⟨fun t ht => hr.bound (t + u) ⟨add_nonneg ht.1 hu, add_le_add_left ht.2 u⟩,
    aut.slowRestrict hT hu hr.slow (fun _ _ => rfl),
    aut.fastRestrict hT hu hr.fast (fun _ _ => rfl)⟩

theorem pair (hp : L.Response h a p) (hq : L.Response h' a' p') (hs : r.Small)
    (T : ℝ) (hT : 0 ≤ T) :
    L.Pair T (dist h h') p p' (h.val ∘ p.x) (h'.val ∘ p'.x) := by
  refine ⟨hp.run T hT, hq.run T hT, fun _ ht => (hp.norm_le ht.1).trans (r.radius_le hs),
    fun _ ht => hq.norm_le ht.1, dist_nonneg, ?_⟩
  intro t _
  exact (h.eval_dist h' _ _).trans (add_le_add_left (le_add_of_nonneg_right dist_nonneg) _)

theorem output_dist (hp : L.Response h a p) (hq : L.Response h' a' p') (hs : r.Small) :
    dist (p.z 0) (p'.z 0) ≤ 4 * r.fastGain * (dist a a' + dist h h') := by
  simpa only [hp.endpoint, hq.endpoint, mul_zero, exp_zero, one_mul] using
    (past_comparison hs (hp.pair hq hs) (t := 0) le_rfl).2

theorem error_le (hp : L.Response h a p) (hq : L.Response h' a' p') (hs : r.Small)
    {t : ℝ} (ht : 0 ≤ t) :
    p.error p' t ≤ (2 * dist a a' + 2 * (r.slowGain + r.fastGain) * dist h h') * exp (r.μ * t) := by
  simpa only [hp.endpoint, hq.endpoint] using
    discounted_le_iff.mp (past_comparison hs (hp.pair hq hs) ht).1

end Response
end System

/-! ## Construction of the fixed point -/

def Rates.factor (r : Rates) : ℝ≥0 :=
  ⟨4 * r.fastGain, mul_nonneg (by norm_num) r.fastGain_nn⟩

namespace System.Solvable
variable {L : System r E F S} (sol : L.Solvable) (hs : r.Small)

def orbit (h : Trial r E F) (a : E) : Path E F :=
  Classical.choose (sol.exists_response hs h a)

theorem response (h : Trial r E F) (a : E) : L.Response h a (sol.orbit hs h a) :=
  Classical.choose_spec (sol.exists_response hs h a)

def value (h : Trial r E F) (a : E) : F := (sol.orbit hs h a).z 0

theorem value_bound (h : Trial r E F) (a : E) : ‖sol.value hs h a‖ ≤ r.radius :=
  (sol.response hs h a).norm_le le_rfl

theorem value_dist (h h' : Trial r E F) (a a' : E) :
    dist (sol.value hs h a) (sol.value hs h' a') ≤
      4 * r.fastGain * (dist a a' + dist h h') :=
  (sol.response hs h a).output_dist (sol.response hs h' a') hs

theorem value_lipschitz (h : Trial r E F) : LipschitzWith r.factor (sol.value hs h) := by
  apply LipschitzWith.of_dist_le_mul
  intro a a'
  change dist (sol.value hs h a) (sol.value hs h a') ≤ 4 * r.fastGain * dist a a'
  simpa only [dist_self, add_zero] using sol.value_dist hs h h a a'

/-- The graph transform sends a trial to the endpoint of the independent
linear fast solution fed by the trial along the backward slow path. -/
def transform (h : Trial r E F) : Trial r E F := by
  have hlip := sol.value_lipschitz hs h
  have hbound : ∀ x x', dist (sol.value hs h x) (sol.value hs h x') ≤ 2 * r.radius := by
    intro x x'
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans
      (add_le_add (sol.value_bound hs h x) (sol.value_bound hs h x'))
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨sol.value hs h, hlip.continuous⟩ _ hbound,
    sol.value_bound hs h, fun x x' => (hlip.dist_le_mul x x').trans
      (mul_le_of_le_one_left dist_nonneg (r.factor_lt_one hs).le)⟩

/-- The output is independent of the choice of driven solution. -/
theorem transform_eq {h : Trial r E F} {a : E} {p : Path E F} (hp : L.Response h a p) :
    (sol.transform hs h).val a = p.z 0 := by
  change (sol.orbit hs h a).z 0 = p.z 0
  have hle := (sol.response hs h a).output_dist hp hs
  rw [dist_self, dist_self, add_zero, mul_zero] at hle
  exact dist_le_zero.mp hle

theorem contraction : ContractingWith r.factor (sol.transform hs) := by
  refine ⟨show 4 * r.fastGain < 1 from r.factor_lt_one hs, LipschitzWith.of_dist_le_mul ?_⟩
  intro h h'
  change dist (sol.transform hs h).val (sol.transform hs h').val ≤ (r.factor : ℝ) * dist h h'
  apply (BoundedContinuousFunction.dist_le (mul_nonneg r.factor.coe_nonneg dist_nonneg)).2
  intro a
  change dist (sol.value hs h a) (sol.value hs h' a) ≤ 4 * r.fastGain * dist h h'
  simpa only [dist_self, zero_add] using sol.value_dist hs h h' a a

variable [CompleteSpace F]

def graph : Trial r E F := (sol.contraction hs).fixedPoint (sol.transform hs)

theorem fixed : sol.transform hs (sol.graph hs) = sol.graph hs :=
  (sol.contraction hs).fixedPoint_isFixedPt

theorem unique {h : Trial r E F} (hfix : sol.transform hs h = h) : h = sol.graph hs :=
  (sol.contraction hs).fixedPoint_unique hfix

theorem graph_lipschitz : LipschitzWith r.factor (sol.graph hs).val := by
  rw [← sol.fixed hs]
  exact sol.value_lipschitz hs _

theorem graph_norm (a : E) : ‖(sol.graph hs).val a‖ ≤ r.C * r.ε * r.δ :=
  (sol.graph hs).norm_le a

/-- Uniqueness of the response at the shifted endpoint converts the fixed
point equality into equality all along the selected path. -/
theorem on_graph (aut : L.Autonomous) (a : E) {t : ℝ} (ht : 0 ≤ t) :
    (sol.orbit hs (sol.graph hs) a).z t =
      (sol.graph hs).val ((sol.orbit hs (sol.graph hs) a).x t) := by
  have he := sol.transform_eq hs ((sol.response hs (sol.graph hs) a).shift aut ht)
  rw [sol.fixed hs] at he
  simpa only [Path.shift, zero_add] using he.symm

/-- A genuine solution, with its own fast component in the source. -/
theorem graph_past (aut : L.Autonomous) (a : E) :
    L.Past (sol.orbit hs (sol.graph hs) a) := by
  let p := sol.orbit hs (sol.graph hs) a
  have hp := sol.response hs (sol.graph hs) a
  intro T hT
  have hrun := hp.run (T + 0) (add_nonneg hT le_rfl)
  have hsrc : ∀ t ∈ Icc 0 T, L.forcing p.x p.z t =
      L.forcing p.x ((sol.graph hs).val ∘ p.x) (t + 0) := by
    intro t ht
    simp only [forcing, Function.comp_apply, add_zero]
    exact congrArg (L.N (p.x t)) (sol.on_graph hs aut a ht.1)
  refine ⟨fun _ ht => (hp.norm_le ht.1).trans (r.radius_le hs), ?_, ?_⟩
  · simpa only [add_zero] using aut.slowRestrict hT le_rfl hrun.slow hsrc
  · simpa only [add_zero, Function.comp_def] using aut.fastRestrict hT le_rfl hrun.fast hsrc

end System.Solvable

/-! ## Endpoint characterization and invariance -/

/-- Concatenation in the age variable. -/
def splice {X : Type*} (T : ℝ) (x y : ℝ → X) (t : ℝ) : X :=
  if t ≤ T then x t else y (t - T)

/-- Join consecutive paths at age T. -/
def Path.append (p q : Path E F) (T : ℝ) : Path E F :=
  ⟨splice T p.x q.x, splice T p.z q.z⟩

namespace System
variable {L : System r E F S} {p : Path E F} {T : ℝ}

/-- Locality applied to the actual coupled equation. -/
theorem Segment.shift (hp : L.Segment T p) (aut : L.Autonomous) {u : ℝ} (hu : u ∈ Icc 0 T) :
    L.Segment (T - u) (p.shift u) := by
  have h := sub_nonneg.mpr hu.2
  have hrun : L.Driven (T - u + u) p p.z := by rw [sub_add_cancel]; exact hp
  refine ⟨?_, aut.slowRestrict h hu.1 hrun.slow (fun _ _ => rfl),
    aut.fastRestrict h hu.1 hrun.fast (fun _ _ => rfl)⟩
  intro t ht
  exact hp.bound (t + u) ⟨add_nonneg ht.1 hu.1, (le_sub_iff_add_le.mp ht.2)⟩

theorem Past.shift (hp : L.Past p) (aut : L.Autonomous) {u : ℝ} (hu : 0 ≤ u) :
    L.Past (p.shift u) := by
  intro T hT
  have h := Segment.shift (hp (T + u) (add_nonneg hT hu)) aut
    (u := u) ⟨hu, le_add_of_nonneg_left hT⟩
  rwa [add_sub_cancel_right] at h

/-- Only the usual gluing law for two finite solutions with matching data. -/
def Joins (L : System r E F S) : Prop :=
  ∀ {T U : ℝ} {p q : Path E F}, 0 ≤ T → 0 ≤ U → L.Segment T p → L.Segment U q →
    p.x T = q.x 0 → p.z T = q.z 0 → L.Segment (T + U) (p.append q T)

/-- Equivariance of the equation on finite intervals. -/
def Symmetry (L : System r E F S) (A : E → E) (B : F → F) : Prop :=
  ∀ {T : ℝ} {p : Path E F}, 0 ≤ T → L.Segment T p → L.Segment T ⟨A ∘ p.x, B ∘ p.z⟩

/-- It suffices to glue the two forced problems separately. Even matching
of their source and damping values at the interface is available. -/
theorem joins_of_forced
    (slow : ∀ {T U x x' n n'}, 0 ≤ T → 0 ≤ U → L.Slow T x n → L.Slow U x' n' →
      x T = x' 0 → n T = n' 0 → L.Slow (T + U) (splice T x x') (splice T n n'))
    (fast : ∀ {T U a a' n n' z z'}, 0 ≤ T → 0 ≤ U → L.Fast T a n z → L.Fast U a' n' z' →
      z T = z' 0 → n T = n' 0 → a T = a' 0 →
      L.Fast (T + U) (splice T a a') (splice T n n') (splice T z z')) : L.Joins := by
  intro T U p q hT hU hp hq hx hz
  have hn : L.forcing p.x p.z T = L.forcing q.x q.z 0 := by simp only [forcing, hx, hz]
  have hs : L.forcing (p.append q T).x (p.append q T).z =
      splice T (L.forcing p.x p.z) (L.forcing q.x q.z) := by
    funext t
    by_cases h : t ≤ T <;> simp [forcing, Path.append, splice, h]
  have ha : L.θ ∘ (p.append q T).x = splice T (L.θ ∘ p.x) (L.θ ∘ q.x) := by
    funext t
    by_cases h : t ≤ T <;> simp [Path.append, splice, h]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change ‖splice T p.z q.z t‖ ≤ _
    unfold splice
    split
    · exact hp.bound t ⟨ht.1, by assumption⟩
    · exact hq.bound _ ⟨by linarith, by linarith [ht.2]⟩
  · rw [hs]
    exact slow hT hU hp.slow hq.slow hx hn
  · rw [hs, ha]
    exact fast hT hU hp.fast hq.fast hz hn (congrArg L.θ hx)

/-- Commutation of the operators and invariance of the box suffice for the
symmetry hypothesis. P acts on sources, A and B on the two state components. -/
theorem symmetry_of_forced {A : E → E} {B : F → F} (P : S → S)
    (box : ∀ z, ‖z‖ ≤ r.δ → ‖B z‖ ≤ r.δ)
    (damping : ∀ x, L.θ (A x) = L.θ x)
    (source : ∀ x z, L.N (A x) (B z) = P (L.N x z))
    (slow : ∀ {T x n}, 0 ≤ T → L.Slow T x n → L.Slow T (A ∘ x) (P ∘ n))
    (fast : ∀ {T a n z}, 0 ≤ T → L.Fast T a n z → L.Fast T a (P ∘ n) (B ∘ z)) :
    L.Symmetry A B := by
  intro T p hT hp
  have hn : L.forcing (A ∘ p.x) (B ∘ p.z) = P ∘ L.forcing p.x p.z :=
    funext fun t => source _ _
  have ha : L.θ ∘ (A ∘ p.x) = L.θ ∘ p.x := funext fun t => damping _
  refine ⟨fun t ht => box _ (hp.bound t ht), ?_, ?_⟩
  · change L.Slow T (A ∘ p.x) (L.forcing (A ∘ p.x) (B ∘ p.z))
    rw [hn]
    exact slow hT hp.slow
  · change L.Fast T (L.θ ∘ (A ∘ p.x)) (L.forcing (A ∘ p.x) (B ∘ p.z)) (B ∘ p.z)
    rw [ha, hn]
    exact fast hT hp.fast

namespace Solvable
variable [CompleteSpace F] (sol : L.Solvable) (hs : r.Small) (aut : L.Autonomous)

include aut

theorem realizes (a : E) :
    ∃ p : Path E F, L.Past p ∧ p.x 0 = a ∧ p.z 0 = (sol.graph hs).val a ∧
      ∀ t : ℝ, 0 ≤ t → p.z t = (sol.graph hs).val (p.x t) := by
  have he := (sol.response hs (sol.graph hs) a).endpoint
  refine ⟨_, sol.graph_past hs aut a, he, ?_, fun _ ht => sol.on_graph hs aut a ht⟩
  rw [sol.on_graph hs aut a le_rfl, he]

/-- Lemma 2.5 for the constructed graph. -/
theorem comparison_graph (hT : 0 ≤ T) (hp : L.Segment T p) :
    dist (p.z 0) ((sol.graph hs).val (p.x 0)) ≤ 4 * r.C * r.δ * exp (-r.μ * T) := by
  obtain ⟨q, hq, hx, hz, _⟩ := sol.realizes hs aut (p.x 0)
  rw [← hz]
  exact L.comparison hs hT hp hq hx.symm

/-- Even arbitrarily long finite histories with the given endpoint suffice.
They need not be restrictions of one path. -/
theorem of_long_segments {a : E} {b : F}
    (h : ∀ R : ℝ, 0 ≤ R → ∃ T ≥ R, ∃ p, L.Segment T p ∧ p.x 0 = a ∧ p.z 0 = b) :
    b = (sol.graph hs).val a := by
  apply dist_le_zero.mp
  by_contra! hd
  have hlim : Tendsto (fun T => 4 * r.C * r.δ * exp (-r.μ * T)) atTop (𝓝 0) := by
    simpa only [mul_zero] using r.decay_tendsto.const_mul (4 * r.C * r.δ)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hd))
  obtain ⟨T, hT, p, hp, hx, hz⟩ := h (max R 0) (le_max_right _ _)
  have hl := sol.comparison_graph hs aut ((le_max_right R 0).trans hT) hp
  rw [hx, hz] at hl
  exact (not_lt_of_ge hl) (hR T ((le_max_left _ _).trans hT))

theorem past_eq (hp : L.Past p) : p.z 0 = (sol.graph hs).val (p.x 0) :=
  sol.of_long_segments hs aut fun R hR => ⟨R, le_rfl, p, hp R hR, rfl, rfl⟩

theorem past_eq_at (hp : L.Past p) {t : ℝ} (ht : 0 ≤ t) :
    p.z t = (sol.graph hs).val (p.x t) := by
  simpa only [Path.shift, zero_add] using sol.past_eq hs aut (hp.shift aut ht)

/-- Both directions of (char), over the entire chosen slow domain. -/
theorem characterization (a : E) (b : F) :
    b = (sol.graph hs).val a ↔ ∃ p : Path E F, L.Past p ∧ p.x 0 = a ∧ p.z 0 = b := by
  constructor
  · rintro rfl
    obtain ⟨p, hp, hx, hz, _⟩ := sol.realizes hs aut a
    exact ⟨p, hp, hx, hz⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact sol.past_eq hs aut hp

/-- Invariance from the old endpoint at age T to the new endpoint at age 0. -/
theorem forward_endpoint (join : L.Joins) (hT : 0 ≤ T) (hp : L.Segment T p)
    (hold : p.z T = (sol.graph hs).val (p.x T)) : p.z 0 = (sol.graph hs).val (p.x 0) := by
  obtain ⟨q, hq, hx, hz⟩ := (sol.characterization hs aut _ _).mp hold
  apply sol.of_long_segments hs aut
  intro R hR
  exact ⟨T + R, le_add_of_nonneg_left hT, p.append q T,
    join hT hR hp (hq R hR) hx.symm hz.symm, by simp [Path.append, splice, hT],
    by simp [Path.append, splice, hT]⟩

/-- Every intermediate state of a solution that stays in the box is on the
graph if it was there at the initial time. -/
theorem forward (join : L.Joins) (hp : L.Segment T p)
    (hold : p.z T = (sol.graph hs).val (p.x T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    p.z t = (sol.graph hs).val (p.x t) := by
  have hp' := Segment.shift hp aut ht
  have he : (p.shift t).z (T - t) = (sol.graph hs).val ((p.shift t).x (T - t)) := by
    simpa only [Path.shift, sub_add_cancel] using hold
  simpa only [Path.shift, zero_add] using
    sol.forward_endpoint hs aut join (sub_nonneg.mpr ht.2) hp' he

/-- Applies in particular to spatial translations. -/
theorem equivariant {A : E → E} {B : F → F} (sym : L.Symmetry A B) (a : E) :
    (sol.graph hs).val (A a) = B ((sol.graph hs).val a) := by
  obtain ⟨p, hp, hx, hz, _⟩ := sol.realizes hs aut a
  apply Eq.symm
  exact (sol.characterization hs aut _ _).mpr
    ⟨⟨A ∘ p.x, B ∘ p.z⟩, fun T hT => sym hT (hp T hT), congrArg A hx, congrArg B hz⟩

theorem equilibrium (a : E) (b : F) (he : L.Past ⟨fun _ => a, fun _ => b⟩) :
    (sol.graph hs).val a = b := (sol.past_eq hs aut he).symm

theorem graph_zero [Zero E] (he : L.Past ⟨fun _ => 0, fun _ => 0⟩) :
    (sol.graph hs).val 0 = 0 := sol.equilibrium hs aut _ _ he

end Solvable
end System

/-! ## Deriving the linear past from finite initial value problems

This part is optional when the bounded linear past theorem is already available.
We start at age R with zero data. The fast estimate makes the solutions Cauchy
at each fixed age. Solving again from the limiting value at T identifies the
limit on [0,T], without a topological closedness assumption on the equation.
-/

namespace System

variable (L : System r E F S)

/-- Ordinary finite linear solvability, restriction to a shorter time span
and independence from how a solution is represented outside its interval. -/
structure FiniteFast (a : ℝ → ℝ) (n : ℝ → S) : Prop where
  solve : ∀ T : ℝ, 0 ≤ T → ∀ b : F, ∃ z, L.Fast T a n z ∧ z T = b
  restrict : ∀ {T R : ℝ} {z}, 0 ≤ T → T ≤ R → L.Fast R a n z → L.Fast T a n z
  congr : ∀ {T : ℝ} {z w}, 0 ≤ T → L.Fast T a n z → EqOn z w (Icc 0 T) → L.Fast T a n w

variable {L} {a : ℝ → ℝ} {n : ℝ → S} {T : ℝ} {z w : ℝ → F}

theorem homogeneous_estimate (hz : L.Fast T a n z) (hw : L.Fast T a n w)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (z t) (w t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (w T)) := by
  simpa only [add_zero] using
    L.fastEstimate hz hw t ht 0 le_rfl (fun s _ => by simp)

namespace FiniteFast
variable (fin : L.FiniteFast a n)

/-- Zero initial data in physical time, at age R. -/
def truncation (R : ℝ) : ℝ → F :=
  Classical.choose (fin.solve (max R 0) (le_max_right _ _) 0)

theorem truncation_spec {R : ℝ} (hR : 0 ≤ R) :
    L.Fast R a n (fin.truncation R) ∧ fin.truncation R R = 0 := by
  have h : L.Fast (max R 0) a n (fin.truncation R) ∧ fin.truncation R (max R 0) = 0 :=
    Classical.choose_spec (fin.solve (max R 0) (le_max_right _ _) 0)
  rwa [max_eq_left hR] at h

variable (ha : ∀ t : ℝ, 0 ≤ t → 0 ≤ a t) (hn : ∀ t : ℝ, 0 ≤ t → ‖n t‖ ≤ r.ε * r.δ)
include ha hn

theorem truncation_bound {R t : ℝ} (ht : t ∈ Icc 0 R) :
    ‖fin.truncation R t‖ ≤ r.radius := by
  have hR := ht.1.trans ht.2
  obtain ⟨hz, he⟩ := fin.truncation_spec hR
  have hw := L.fastZero hz (fun s hs => ha s hs.1)
  have h := L.fastEstimate hz hw t ht (r.ε * r.δ) (mul_nonneg r.εnn r.δpos.le)
  simp only [Pi.zero_apply, dist_zero_right, he, norm_zero, dist_self, mul_zero,
    add_zero, zero_add] at h
  rw [Rates.radius, mul_assoc]
  apply h
  intro s hs
  have h1 : exp (-r.ν * (s - t)) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r.μpos.le.trans r.fast))
      (sub_nonneg.mpr hs.1))
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hn s (ht.1.trans hs.1))

theorem truncation_dist {R U t : ℝ} (ht : t ∈ Icc 0 R) (hu : R ≤ U) :
    dist (fin.truncation U t) (fin.truncation R t) ≤
      r.C * (exp (-r.μ * R) * exp (r.μ * t) * r.radius) := by
  have hR := ht.1.trans ht.2
  obtain ⟨hz, he⟩ := fin.truncation_spec hR
  have hw := fin.restrict hR hu (fin.truncation_spec (hR.trans hu)).1
  apply (homogeneous_estimate hw hz ht).trans
  rw [he, dist_zero_right]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (r.decay_le ht.2) (fin.truncation_bound ha hn ⟨hR, hu⟩)
      (norm_nonneg _) (by positivity)) r.Cpos.le

theorem truncation_cauchy {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq (fun R => fin.truncation R t) := by
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  have hlim : Tendsto (fun R => r.C * (exp (-r.μ * R) * exp (r.μ * t) * r.radius))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using
      ((r.decay_tendsto.mul_const (exp (r.μ * t))).mul_const r.radius).const_mul r.C
  obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop t).and (hlim.eventually (gt_mem_nhds hε))).exists
  exact ⟨R, fun U hU => (fin.truncation_dist ha hn ⟨ht, hR⟩ hU).trans_lt hsmall⟩

variable [CompleteSpace F]
include fin

theorem exists_past :
    ∃ z : ℝ → F, (∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ r.radius) ∧ ∀ T : ℝ, 0 ≤ T → L.Fast T a n z := by
  let v := fun t => limUnder atTop (fun R => fin.truncation R t)
  have hlim (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun R => fin.truncation R t) atTop (𝓝 (v t)) :=
    (fin.truncation_cauchy ha hn ht).tendsto_limUnder
  refine ⟨v, ?_, ?_⟩
  · intro t ht
    refine le_of_tendsto (hlim t ht).norm ?_
    filter_upwards [eventually_ge_atTop t] with R hR
    exact fin.truncation_bound ha hn ⟨ht, hR⟩
  · intro T hT
    obtain ⟨w, hw, hwT⟩ := fin.solve T hT (v T)
    apply fin.congr hT hw
    intro t ht
    have left := (hlim t ht.1).dist (tendsto_const_nhds (x := w t))
    have right := (((hlim T hT).dist (tendsto_const_nhds (x := w T))).const_mul
      (exp (-r.ν * (T - t)))).const_mul r.C
    have hle : dist (v t) (w t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (v T) (w T)) := by
      refine le_of_tendsto_of_tendsto left right ?_
      filter_upwards [eventually_ge_atTop T] with R hR
      exact homogeneous_estimate (fin.restrict hT hR (fin.truncation_spec (hT.trans hR)).1) hw ht
    rw [hwT, dist_self, mul_zero, mul_zero] at hle
    exact (dist_le_zero.mp hle).symm

end FiniteFast

/-- Reduction of all infinite-history existence inputs to the backward slow
path problem and ordinary finite fast initial value problems along that path. -/
theorem solvable_of_finite [CompleteSpace F] (hs : r.Small)
    (back : ∀ (h : Trial r E F) (b : E), ∃ x : ℝ → E, x 0 = b ∧ L.Backward h x)
    (finite : ∀ (h : Trial r E F) (x : ℝ → E), L.Backward h x →
      L.FiniteFast (L.θ ∘ x) (L.forcing x (h.val ∘ x))) :
    L.Solvable := by
  refine ⟨back, ?_⟩
  intro h x hx
  obtain ⟨z, hz, hr⟩ := (finite h x hx).exists_past (fun t _ => L.θnn (x t))
    (fun t _ => L.source (x t) _ ((h.norm_le _).trans (r.radius_le hs)))
  exact ⟨z, ⟨r.radius, hz⟩, hr⟩

end System

/-! ## Solving the slow equation with the trial graph inserted

Alternatively to assuming existence for the trial-dependent slow equation,
it suffices to solve the slow equation with a prescribed small continuous
source. Use the discounted source as the variable of a second contraction.
Clipping the age to zero continuously extends data to negative ages.
-/

def sourceSet (r : Rates) (S : Type*) [NormedAddCommGroup S] : Set (ℝ →ᵇ S) :=
  {f | ∀ t, ‖f t‖ ≤ exp (-r.μ * max t 0) * (r.ε * r.δ)}

abbrev Weighted (r : Rates) (S : Type*) [NormedAddCommGroup S] := ↥(sourceSet r S)

namespace Weighted

theorem closed (r : Rates) (S : Type*) [NormedAddCommGroup S] :
    IsClosed (sourceSet r S) := by
  unfold sourceSet
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const

instance [CompleteSpace S] : CompleteSpace (Weighted r S) :=
  (closed r S).isComplete.completeSpace_coe

instance : Nonempty (Weighted r S) := by
  refine ⟨⟨0, ?_⟩⟩
  intro t
  change ‖(0 : S)‖ ≤ _
  rw [norm_zero]
  exact mul_nonneg (exp_pos _).le (mul_nonneg r.εnn r.δpos.le)

variable [NormedSpace ℝ S]

def decode (f : Weighted r S) (t : ℝ) : S := exp (r.μ * max t 0) • f.val t

theorem continuous_decode (f : Weighted r S) : Continuous f.decode := by
  unfold decode
  fun_prop

theorem decode_bound (f : Weighted r S) (t : ℝ) : ‖f.decode t‖ ≤ r.ε * r.δ := by
  rw [decode, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (f.property t) (exp_pos _).le).trans
  rw [← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]

theorem decode_dist (f g : Weighted r S) {t : ℝ} (ht : 0 ≤ t) :
    dist (f.decode t) (g.decode t) ≤ dist f g * exp (r.μ * t) := by
  rw [decode, decode, max_eq_left ht, dist_smul₀, Real.norm_of_nonneg (exp_pos _).le,
    mul_comm]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist t) (exp_pos _).le

def encode (n : ℝ → S) (hc : Continuous n) (hb : ∀ t, ‖n t‖ ≤ r.ε * r.δ) :
    Weighted r S := by
  let f := fun t : ℝ => exp (-r.μ * max t 0) • n (max t 0)
  have hf : Continuous f := by unfold f; fun_prop
  have hw (t : ℝ) : ‖f t‖ ≤ exp (-r.μ * max t 0) * (r.ε * r.δ) := by
    unfold f
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le
  have hh (t : ℝ) : ‖f t‖ ≤ r.ε * r.δ :=
    (hw t).trans (mul_le_of_le_one_left (mul_nonneg r.εnn r.δpos.le)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.μpos.le)
        (le_max_right _ _))))
  exact ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (r.ε * r.δ + r.ε * r.δ)
    (fun s t => (dist_le_norm_add_norm _ _).trans (add_le_add (hh s) (hh t))), hw⟩

theorem decode_encode (n : ℝ → S) (hc : Continuous n) (hb : ∀ t, ‖n t‖ ≤ r.ε * r.δ)
    {t : ℝ} (ht : 0 ≤ t) : (encode n hc hb).decode t = n t := by
  change exp (r.μ * max t 0) • exp (-r.μ * max t 0) • n (max t 0) = n t
  rw [max_eq_left ht, smul_smul, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_smul]

end Weighted

namespace System
variable (L : System r E F S)

/-- Prescribed source, with no trial function in the existence hypothesis. -/
def ForcedSlow : Prop :=
  ∀ (a : E) (n : ℝ → S), Continuous n → (∀ t, ‖n t‖ ≤ r.ε * r.δ) →
    ∃ x : ℝ → E, Continuous x ∧ x 0 = a ∧ ∀ T : ℝ, 0 ≤ T → L.Slow T x n

theorem trial_source_lip (hs : r.Small) (h : Trial r E F) :
    LipschitzWith ⟨2 * r.ε, mul_nonneg (by norm_num) r.εnn⟩ (fun a => L.N a (h.val a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  apply (L.sourceLip a b _ _ ((h.norm_le a).trans (r.radius_le hs))
    ((h.norm_le b).trans (r.radius_le hs))).trans
  change _ ≤ 2 * r.ε * dist a b
  linarith only [mul_le_mul_of_nonneg_left (h.lip a b) r.εnn]

theorem trial_source_continuous (hs : r.Small) (h : Trial r E F) {x : ℝ → E}
    (hx : Continuous x) : Continuous (L.forcing x (h.val ∘ x)) :=
  (L.trial_source_lip hs h).continuous.comp hx

theorem trial_source_bound (hs : r.Small) (h : Trial r E F) (x : ℝ → E) (t : ℝ) :
    ‖L.forcing x (h.val ∘ x) t‖ ≤ r.ε * r.δ :=
  L.source _ _ ((h.norm_le _).trans (r.radius_le hs))

namespace ForcedSlow

variable {L} [NormedSpace ℝ S] (sol : L.ForcedSlow) (a : E)

def trajectory (f : Weighted r S) : ℝ → E :=
  Classical.choose (sol a f.decode f.continuous_decode f.decode_bound)

theorem trajectory_spec (f : Weighted r S) :
    Continuous (sol.trajectory a f) ∧ sol.trajectory a f 0 = a ∧
      ∀ T : ℝ, 0 ≤ T → L.Slow T (sol.trajectory a f) f.decode :=
  Classical.choose_spec (sol a f.decode f.continuous_decode f.decode_bound)

theorem trajectory_dist (f g : Weighted r S) {t : ℝ} (ht : 0 ≤ t) :
    exp (-r.μ * t) * dist (sol.trajectory a f t) (sol.trajectory a g t) ≤
      r.C * dist f g * (r.μ - r.γ)⁻¹ := by
  obtain ⟨_, hf, hf'⟩ := sol.trajectory_spec a f
  obtain ⟨_, hg, hg'⟩ := sol.trajectory_spec a g
  have h := slow_response (hf' t ht) (hg' t ht) (t := t) ⟨ht, le_rfl⟩
    (dist_nonneg (x := f) (y := g)) (fun _ hs => f.decode_dist g hs.1)
  rwa [hf, hg, dist_self, zero_add] at h

variable (hs : r.Small) (h : Trial r E F)

def update (f : Weighted r S) : Weighted r S :=
  Weighted.encode (L.forcing (sol.trajectory a f) (h.val ∘ sol.trajectory a f))
    (L.trial_source_continuous hs h (sol.trajectory_spec a f).1)
    (L.trial_source_bound hs h _)

theorem contraction :
    ContractingWith ⟨2 * r.slowGain, mul_nonneg (by norm_num) r.slowGain_nn⟩
      (sol.update a hs h) := by
  have hs' := hs
  unfold Rates.Small at hs'
  refine ⟨show 2 * r.slowGain < 1 by linarith [r.fastGain_nn], LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  change dist (sol.update a hs h f).val (sol.update a hs h g).val ≤ 2 * r.slowGain * dist f g
  apply (BoundedContinuousFunction.dist_le
    (mul_nonneg (mul_nonneg (by norm_num) r.slowGain_nn) dist_nonneg)).2
  intro t
  let u := max t 0
  let x := sol.trajectory a f u
  let y := sol.trajectory a g u
  change dist (exp (-r.μ * u) • L.N x (h.val x)) (exp (-r.μ * u) • L.N y (h.val y)) ≤ _
  rw [dist_smul₀, Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp (-r.μ * u) * (2 * r.ε * dist x y) :=
      mul_le_mul_of_nonneg_left ((L.trial_source_lip hs h).dist_le_mul x y) (exp_pos _).le
    _ = 2 * r.ε * (exp (-r.μ * u) * dist x y) := by ring
    _ ≤ 2 * r.ε * (r.C * dist f g * (r.μ - r.γ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sol.trajectory_dist a f g (le_max_right t 0))
        (mul_nonneg (by norm_num) r.εnn)
    _ = _ := by unfold Rates.slowGain; ring

include sol hs in
theorem backward [CompleteSpace S] (aut : L.Autonomous) :
    ∃ x : ℝ → E, x 0 = a ∧ L.Backward h x := by
  let f := (sol.contraction a hs h).fixedPoint (sol.update a hs h)
  have hfix : sol.update a hs h f = f := (sol.contraction a hs h).fixedPoint_isFixedPt
  obtain ⟨hc, he, hx⟩ := sol.trajectory_spec a f
  refine ⟨sol.trajectory a f, he, hc, ?_⟩
  intro T hT
  have hn : ∀ t ∈ Icc 0 T, L.forcing (sol.trajectory a f) (h.val ∘ sol.trajectory a f) t =
      f.decode (t + 0) := by
    intro t ht
    rw [add_zero]
    have hd : (sol.update a hs h f).decode t =
        L.forcing (sol.trajectory a f) (h.val ∘ sol.trajectory a f) t :=
      Weighted.decode_encode _ (L.trial_source_continuous hs h hc) (L.trial_source_bound hs h _) ht.1
    rwa [hfix, eq_comm] at hd
  simpa only [add_zero] using aut.slowRestrict hT le_rfl (hx (T + 0) (by simpa)) hn

end ForcedSlow
end System

/-! ## The abstract invariant graph theorem -/

namespace System
variable (L : System r E F S)

/-- The finite fast initial value problem for independently prescribed
continuous slow path and small source. -/
def ForcedFast : Prop :=
  ∀ (x : ℝ → E) (n : ℝ → S), Continuous x → Continuous n →
    (∀ t, ‖n t‖ ≤ r.ε * r.δ) → L.FiniteFast (L.θ ∘ x) n

theorem solvable_of_forced [CompleteSpace F] [NormedSpace ℝ S] [CompleteSpace S]
    (hs : r.Small) (aut : L.Autonomous) (slow : L.ForcedSlow) (fast : L.ForcedFast) :
    L.Solvable := by
  apply solvable_of_finite hs (fun h a => slow.backward a hs h aut)
  intro h x hx
  exact fast x _ hx.1 (L.trial_source_continuous hs h hx.1) (L.trial_source_bound hs h x)

/-- Conclusions about the constructed map. The forward statement requires the
finite gluing property and equivariance applies to any symmetry of the flow. -/
structure Properties (g : E → F) : Prop where
  small : ∀ a, ‖g a‖ ≤ r.C * r.ε * r.δ
  lip : LipschitzWith r.factor g
  backward : ∀ a, ∃ p : Path E F, L.Past p ∧ p.x 0 = a ∧ p.z 0 = g a ∧
    ∀ t : ℝ, 0 ≤ t → p.z t = g (p.x t)
  comparison : ∀ {T : ℝ} {p : Path E F}, 0 ≤ T → L.Segment T p →
    dist (p.z 0) (g (p.x 0)) ≤ 4 * r.C * r.δ * exp (-r.μ * T)
  characterization : ∀ a b, b = g a ↔ ∃ p : Path E F, L.Past p ∧ p.x 0 = a ∧ p.z 0 = b
  forward : L.Joins → ∀ {T : ℝ} {p : Path E F}, L.Segment T p → p.z T = g (p.x T) →
    ∀ {t : ℝ}, t ∈ Icc 0 T → p.z t = g (p.x t)
  equivariant : ∀ {A : E → E} {B : F → F}, L.Symmetry A B → ∀ a, g (A a) = B (g a)
  equilibrium : ∀ a b, L.Past ⟨fun _ => a, fun _ => b⟩ → g a = b

variable {L} {g : E → F}

theorem Solvable.properties [CompleteSpace F] (sol : L.Solvable) (hs : r.Small)
    (aut : L.Autonomous) : L.Properties (sol.graph hs).val where
  small := sol.graph_norm hs
  lip := sol.graph_lipschitz hs
  backward := sol.realizes hs aut
  comparison := sol.comparison_graph hs aut
  characterization := sol.characterization hs aut
  forward join := sol.forward hs aut join
  equivariant := sol.equivariant hs aut
  equilibrium := sol.equilibrium hs aut

/-- No regularity of a competing function is needed if all of its values
are endpoints of past solutions in the box. -/
theorem Properties.unique (hg : L.Properties g) {g' : E → F}
    (h : ∀ a, ∃ p : Path E F, L.Past p ∧ p.x 0 = a ∧ p.z 0 = g' a) : g' = g :=
  funext fun a => (hg.characterization a _).mpr (h a)

/-- Lipschitz bound expressed using a δ-independent bound on Kδ. -/
theorem Properties.dist_le (hg : L.Properties g) {M : ℝ} (hK : r.K * r.δ ≤ M) (a b : E) :
    dist (g a) (g b) ≤ 4 * r.C * (1 + r.C * M) * r.ε * dist a b := by
  apply (hg.lip.dist_le_mul a b).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  change 4 * r.fastGain ≤ _
  rw [r.fastGain_eq]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK r.Cpos.le)
    (mul_nonneg r.Cpos.le r.εnn)
  linarith only [h]

/-- For the ambient norm, take base x = M + x and j the inclusion of the
fast subspace. No bound on the projection onto the slow space is needed. -/
theorem Properties.comparison_norm (hg : L.Properties g)
    {X : Type*} [NormedAddCommGroup X] (base : E → X) {j : F → X} (hj : Isometry j)
    {T : ℝ} {p : Path E F} (hT : 0 ≤ T) (hp : L.Segment T p) :
    ‖(base (p.x 0) + j (p.z 0)) - (base (p.x 0) + j (g (p.x 0)))‖ ≤
      4 * r.C * r.δ * exp (-r.μ * T) := by
  rw [← dist_eq_norm, dist_add_left, hj.dist_eq]
  exact hg.comparison hT hp

/-- The formulation using a backward solver for trial maps and linear fast
pasts. No completeness of the source space is needed here. -/
theorem existsUnique_graph [CompleteSpace F] (hs : r.Small) (aut : L.Autonomous)
    (sol : L.Solvable) : ∃! g : E → F, L.Properties g := by
  have hg := sol.properties hs aut
  refine ⟨_, hg, ?_⟩
  intro g' hg'
  exact hg.unique fun a => (hg'.characterization a (g' a)).mp rfl

/-- Construction using only prescribed sources in both existence inputs.
The smallness inequality is explicit in Rates.Small. -/
theorem invariant_graph [CompleteSpace F] [NormedSpace ℝ S] [CompleteSpace S]
    (hs : r.Small) (aut : L.Autonomous) (slow : L.ForcedSlow) (fast : L.ForcedFast) :
    ∃! g : E → F, L.Properties g :=
  existsUnique_graph hs aut (L.solvable_of_forced hs aut slow fast)

end System

/-! ## Reduction to finite forced problems on both sides -/

namespace System
variable (L : System r E F S)

/-- Finite backward existence in the slow ball for prescribed continuous
forcing, and locality on shorter intervals. -/
structure FiniteSlow : Prop where
  solve : ∀ (a : E) (n : ℝ → S), Continuous n → (∀ t, ‖n t‖ ≤ r.ε * r.δ) →
    ∀ T : ℝ, 0 ≤ T → ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧ x 0 = a ∧ L.Slow T x n
  restrict : ∀ {T R : ℝ} {x n}, 0 ≤ T → T ≤ R → L.Slow R x n → L.Slow T x n
  congr : ∀ {T : ℝ} {x w n}, 0 ≤ T → L.Slow T x n → EqOn x w (Icc 0 T) → L.Slow T w n

variable {L}

theorem slow_unique {x x' : ℝ → E} {n : ℝ → S} {T : ℝ}
    (hx : L.Slow T x n) (hx' : L.Slow T x' n) (he : x 0 = x' 0) :
    EqOn x x' (Icc 0 T) := by
  intro t ht
  have h := slow_response hx hx' ht (D := 0) le_rfl (fun _ _ => by simp)
  rw [he, dist_self, mul_zero, zero_mul, add_zero, discounted_le_iff, zero_mul] at h
  exact dist_le_zero.mp h

theorem FiniteSlow.forced (fin : L.FiniteSlow) : L.ForcedSlow := by
  intro a n hc hn
  choose x hx using fun T => fin.solve a n hc hn (max T 0) (le_max_right _ _)
  have spec (T : ℝ) (hT : 0 ≤ T) :
      ContinuousOn (x T) (Icc 0 T) ∧ x T 0 = a ∧ L.Slow T (x T) n := by
    simpa only [max_eq_left hT] using hx T
  let u := fun t : ℝ => max t 0
  let y := fun t => x (u t) (u t)
  have hu (t : ℝ) : 0 ≤ u t := le_max_right _ _
  have agree (T t : ℝ) (ht : u t ≤ T) : x T (u t) = y t := by
    have h1 := spec T ((hu t).trans ht)
    have h2 := spec (u t) (hu t)
    exact slow_unique (fin.restrict (hu t) ht h1.2.2) h2.2.2
      (h1.2.1.trans h2.2.1.symm) ⟨hu t, le_rfl⟩
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    let T := u t + 1
    have ht : u t < T := lt_add_one _
    have hT := (hu t).trans ht.le
    have hcu : Continuous u := continuous_id.max continuous_const
    have hf : Continuous (x T ∘ fun s => min (u s) T) :=
      (spec T hT).1.comp_continuous (hcu.min continuous_const)
        (fun s => ⟨le_min (hu s) hT, min_le_right _ _⟩)
    apply hf.continuousAt.congr
    filter_upwards [hcu.continuousAt.eventually (gt_mem_nhds ht)] with s hs
    change x T (min (u s) T) = y s
    rw [min_eq_left hs.le]
    exact agree T s hs.le
  · change x (max (0 : ℝ) 0) (max (0 : ℝ) 0) = a
    rw [max_self]
    exact (spec 0 le_rfl).2.1
  · intro T hT
    apply fin.congr hT (spec T hT).2.2
    intro t ht
    have he : u t = t := max_eq_left ht.1
    have ha := agree T t (he.le.trans ht.2)
    rwa [he] at ha

/-- Both existence inputs here concern finite intervals and prescribed
sources. In particular, neither solver takes an unknown graph as input. -/
theorem invariant_graph_of_finite [CompleteSpace F] [NormedSpace ℝ S] [CompleteSpace S]
    (hs : r.Small) (aut : L.Autonomous) (slow : L.FiniteSlow) (fast : L.ForcedFast) :
    ∃! g : E → F, L.Properties g :=
  invariant_graph hs aut slow.forced fast

end System

end
end ExactFluid.Graph
