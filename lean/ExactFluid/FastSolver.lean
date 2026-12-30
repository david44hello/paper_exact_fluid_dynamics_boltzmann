-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverWZ
public import ExactFluid.FastSolverProject
public import ExactFluid.FastSolverShift

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver

open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph ExactFluid.Manifold SplitProjection
open PositiveFlow.Model (reverse)
open Real (exp)
open scoped RealInnerProductSpace NNReal

variable {q T U R t : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : SplitProjection.Flow E} {D : SplitProjection.Split q m F} {r : Rates}
variable {A : Model q m M D.i D.data r}
variable {a a' k : ℝ → ℝ} {n n' : ℝ → Gas} {z w : ℝ → Fast D.data}

/-!
The physical equation is in FastSolverLinear. FastSolverWindow transports
it to age coordinates. FastSolverEstimate uses the actual finite solver of
Lemma 2.2, and the projection and one-solution estimate of Lemma 2.3.
FastSolverShift proves translation covariance for the starred sources.
FastSolverProject recovers the slow integral identity before the coordinate
change. The propagation hypothesis is the statement of SplitAssembly,
unfolded in FastSolverEstimate. FastSolverCutoff and FastSolverWZ also give
an independent derivation of the fast estimates from the cutoff Y formula.

The slow predicate can be supplied independently. The fast predicate used
by `system` is definitionally `Solves`. In particular, `spectral` needs no
fast hypotheses beyond the linear inputs to the construction of `system`.
-/

/-- The common graph constant is chosen large enough for both pieces of
the physical forcing difference. The other fields in GraphBounds and the
slow estimate use this same choice of rates. -/
structure Inputs (A : Model q m M D.i D.data r) where
  V : ℝ
  η : ℝ
  setup : LinearSource.Setup q m V η
  C : ℝ
  nonneg : 0 ≤ C
  fit : C * factor D ≤ r.C
  propagation : PhysicalPropagation D r.ν C
  bounds : OuterCutoff.GraphBounds r M D.i D.data A.Q A.J A.θ
  slow : ℝ → (ℝ → Disk E r) → (ℝ → Gas) → Prop
  comparison : ∀ {T x y n n'}, slow T x n → slow T y n' → ∀ t ∈ Icc 0 T,
    ∀ B : ℝ, 0 ≤ B → (∀ s ∈ Icc 0 t, dist (n s) (n' s) ≤ B * exp (r.μ * s)) →
    dist (x t) (y t) ≤ exp (r.γ * t) * dist (x 0) (y 0) +
      r.C * B * ∫ s in (0 : ℝ)..t, exp (r.γ * (t - s)) * exp (r.μ * s)

namespace Inputs
variable (I : Inputs A)

theorem linear : Estimates D r.ν I.C := ofPropagation I.propagation

def system : Dynamics r D.data Gas :=
  I.bounds.toSystem I.slow (Solves A) I.comparison
    (fun h => h.fastZero)
    (fun h h' => fastEstimate I.setup I.linear I.nonneg I.fit h h')

/-- This is the fast equivalence required by PositiveFlow.Model.Spectral.
A joint representative for the original n is unnecessary. -/
theorem fast_eq (hT : 0 ≤ T) (hk : ∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ)
    (hc : ContinuousOn k (Icc 0 T)) (ha : ∀ t ∈ Icc 0 T, a (T-t) = k t)
    (hb : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖(z (T-t)).val‖ ≤ C ∧ ‖n t‖ ≤ C) :
    I.system.Fast T a (reverse T n) z ↔
      Transport q m 0 T (fun t => M + (z (T-t)).val)
        (fun t => A.fastForce D.src (z (T-t)).val (n t) (k t)) :=
  FastSolver.fast_eq A hT hk hc ha hb

theorem finiteFast (ha : ∀ t, a t ∈ Icc 0 A.κ) (hc : Continuous a)
    (hn : Continuous n) (hb : ∀ t, ‖n t‖ ≤ r.ε * r.δ) : I.system.FiniteFast a n where
  solve _ ht := solveContinuous A I.setup I.linear ht ha hc hn hb
  restrict := fun hT hR h => Solves.restrict h hT hR
  congr := fun _ h hz => Solves.congrOn h hz

/-- Regularity criterion for all finite windows. Joint measurability
is needed only after applying the fast projection. -/
theorem finiteFast_iff : I.system.FiniteFast a n ↔
    ∀ T : ℝ, 0 ≤ T → (∀ t ∈ Icc 0 T, a t ∈ Icc 0 A.κ) ∧
      ContinuousOn a (Icc 0 T) ∧ Joint 0 T (projected D T n) ∧
      ∃ B : ℝ, ∀ t ∈ Icc 0 T, ‖n t‖ ≤ B := by
  constructor
  · intro h T ht
    obtain ⟨z,hz,_⟩ := h.solve T ht 0
    change Solves A T a n z at hz
    obtain ⟨B,hB⟩ := hz.bound
    exact ⟨hz.damping,hz.continuous,hz.joint I.setup.R,B,fun t ht => (hB t ht).2⟩
  · intro h
    refine ⟨?_,fun ht hr hz => Solves.restrict hz ht hr,fun _ hz he => Solves.congrOn hz he⟩
    intro T ht x
    obtain ⟨ha,hc,hj,hb⟩ := h T ht
    exact solveProjected A I.setup I.linear ht ha hc hj hb x

theorem forcedFast : I.system.ForcedFast := by
  intro x n hx hn hb
  have hθ : Continuous A.θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K,r.Knn⟩) A.lip).continuous
  exact I.finiteFast (fun t => A.range (x t).val)
    (hθ.comp (continuous_subtypeVal.comp hx)) hn hb

theorem autonomous
    (slow : ∀ {T u : ℝ} {x : ℝ → Disk E r} {n n' : ℝ → Gas}, 0 ≤ T → 0 ≤ u →
      I.slow (T+u) x n → (∀ t ∈ Icc 0 T, n' t = n (t+u)) →
      I.slow T (fun t => x (t+u)) n') : I.system.Autonomous :=
  ⟨slow,fun hT hu h hn => Solves.fastRestrict hT hu h hn⟩

theorem joins
    (slow : ∀ {T U x x' n n'}, 0 ≤ T → 0 ≤ U → I.slow T x n → I.slow U x' n' →
      x T = x' 0 → n T = n' 0 → I.slow (T+U) (splice T x x') (splice T n n')) :
    I.system.Joins :=
  System.joins_of_forced slow (fun hT hU h h' => Solves.glue hT hU h h')

theorem translations (B : Box → E →ₗᵢ[ℝ] E)
    (hi : ∀ c x, shift c (D.i x) = D.i (B c x))
    (hp : ∀ c f, D.data (shift c f) = B c (D.data f))
    (hd : ∀ c (x : Disk E r), A.θ (B c x.val) = A.θ x.val)
    (hs : ∀ c {T x n}, 0 ≤ T → I.slow T x n →
      I.slow T (diskAction (B c) ∘ x) (SlowGas.shiftL c ∘ n)) :
    Translations D.i I.system B := by
  refine ⟨hi,hp,fun c => ?_⟩
  refine System.symmetry_of_forced (SlowGas.shiftL c) ?_ (hd c)
    (N_shift A (hi c) (hp c) (hd c)) (hs c) ?_
  · intro u hu
    exact (SlowGas.shiftL_norm c u.val).trans_le hu
  · exact fun _ h => Solves.translate h (hi c) (hp c)

theorem N_eq (x : Disk E r) (v : Fast D.data) :
    I.system.N x v = A.source (D.i x.val + v.val) :=
  (OuterCutoff.source_add (Q := A.Q) (J := A.J) (θ := A.θ) (M := M)
    A.retract x.val v).symm

open PositiveFlow.Model (IntegralCurve BoundedPair)

include I in
theorem project [CompleteSpace E] {u : ℝ → Gas} (ht : 0 ≤ T) (hb : BoundedPair M T u n)
    (he : Transport q m 0 T u (fun t => A.linear (u t-M) + n t)) :
    IntegralCurve T (PositiveFlow.slow M D.data u)
      (fun t => F.A (PositiveFlow.slow M D.data u t) + D.src (n t)) :=
  FastSolver.project I.propagation I.setup.R A ht hb he

/-- Fill every fast and cutoff field of the actual Spectral record.
The slow generator is the one from the given SplitProjection.Flow. -/
def spectral [CompleteSpace E] (hmeas : A.Projectable D.src)
    (adapted : ∀ x, -(A.κ - 2) * ‖x‖ ^ 2 ≤ ⟪F.A x, x⟫)
    (lift : ∀ {T : ℝ} {x w : ℝ → E}, 0 ≤ T →
      IntegralCurve T x (fun t => F.A (x t) + w t) →
      StronglyMeasurable ((Icc 0 T).indicator w) →
        Transport q m 0 T (fun t => D.i (x t))
          (fun t => A.linear (D.i (x t)) + A.J (D.i (w t))))
    (slow_eq : ∀ {T : ℝ} {x : ℝ → Disk E r} {n : ℝ → Gas}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, ‖n t‖ ≤ r.ε*r.δ) →
      let y := fun t => (x (T-t)).val
      I.slow T x (reverse T n) ↔
        IntegralCurve T y (fun t => F.A (y t) + A.θ (x (T-t)).val • y t + D.src (n t))) :
    A.Spectral I.system where
  B := F.A
  πs := D.src
  measurable := hmeas
  compatible := by intro f; rw [inclusion_eq A]; rfl
  adapted := adapted
  θ_eq := fun _ => rfl
  N_eq := fun x v _ => I.N_eq x v
  project := fun hT hb he => I.project hT hb he
  lift := lift
  slow_eq := slow_eq
  fast_eq := fun hT hk hc ha hb => I.fast_eq hT hk hc ha hb

/-! ## Bounded past for the physical fast equation

Only the projected forcing needs joint representatives. No smallness is
used. The solution is unique on nonnegative ages, independently of its
arbitrary extension to negative ages.
-/
open scoped Topology

def BoundedPast (a : ℝ → ℝ) (n : ℝ → Gas) (z : ℝ → Fast D.data) : Prop :=
  (∃ B : ℝ, ∀ t ≥ 0, ‖z t‖ ≤ B) ∧ ∀ T ≥ 0, I.system.Fast T a n z

theorem past_compare (hz : I.BoundedPast a n z) (hw : I.BoundedPast a' n' w)
    (ht : 0 ≤ t) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ s > t, exp (-r.ν * (s-t)) *
      (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) :
    dist (z t) (w t) ≤ r.C * b := by
  obtain ⟨⟨B,hB⟩,hz⟩ := hz
  obtain ⟨⟨C,hC⟩,hw⟩ := hw
  have hlim : Tendsto (fun T => r.C * (exp (-r.μ*T) * exp (r.μ*t) * (B+C) + b))
      atTop (𝓝 (r.C*b)) := by
    simpa only [zero_mul,zero_add] using
      (((r.decay_tendsto.mul_const (exp (r.μ*t))).mul_const (B+C)).add_const b).const_mul r.C
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  have hn := ht.trans hT
  apply (fastEstimate_open I.setup I.linear I.nonneg I.fit (hz T hn) (hw T hn)
    t ⟨ht,hT⟩ b hb (fun s hs => he s hs.1)).trans
  have hdist := (dist_le_norm_add_norm (z T) (w T)).trans (add_le_add (hB T hn) (hC T hn))
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul (r.decay_le hT) hdist dist_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)) _) r.Cpos.le

theorem past_bound (hz : I.BoundedPast a n z) (ht : 0 ≤ t)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ s > t, exp (-r.ν * (s-t)) * ‖n s‖ ≤ b) :
    ‖z t‖ ≤ r.C * b := by
  have hzero : I.BoundedPast a 0 0 := by
    refine ⟨⟨0,by simp⟩,fun T hT => ?_⟩
    have h : Solves A T a n z := hz.2 T hT
    exact h.fastZero (fun s hs => (h.damping s hs).1)
  simpa only [Pi.zero_apply,dist_zero_right] using
    I.past_compare hz hzero ht hb (by simpa using he)

theorem past_unique (hz : I.BoundedPast a n z) (hw : I.BoundedPast a n w) :
    EqOn z w (Ici 0) := by
  intro t ht
  exact dist_le_zero.mp (by simpa using I.past_compare hz hw ht (le_refl 0) (by simp))

/-- The finite zero-datum truncations converge for every bounded source,
even above the graph radius. The limit is identified on each closed
window by comparing it to the solution with the limiting datum. -/
theorem boundedPast (fin : I.system.FiniteFast a n)
    {B : ℝ} (hn : ∀ t ≥ 0, ‖n t‖ ≤ B) :
    ∃ z, I.BoundedPast a n z ∧ ∀ t ≥ 0,
      Tendsto (fun R => fin.truncation R t) atTop (𝓝 (z t)) := by
  let : CompleteSpace (Fast D.data) := D.data.isClosed_ker.isComplete.completeSpace_coe
  have hB := (norm_nonneg _).trans (hn 0 le_rfl)
  have bound {R s : ℝ} (hs : s ∈ Icc 0 R) : ‖fin.truncation R s‖ ≤ r.C * B := by
    obtain ⟨hz,he⟩ := fin.truncation_spec (hs.1.trans hs.2)
    have h : Solves A R a n (fin.truncation R) := hz
    have hh := I.system.fastEstimate hz (I.system.fastZero hz
      (fun s hs => (h.damping s hs).1)) s hs B hB
    simp only [Pi.zero_apply,dist_zero_right,he,norm_zero,dist_self,mul_zero,
      add_zero,zero_add] at hh
    apply hh
    intro u hu
    have hle : exp (-r.ν * (u-s)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r.μpos.le.trans r.fast))
        (sub_nonneg.mpr hu.1))
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hn u (hs.1.trans hu.1))
  have cauchy (s : ℝ) (hs : 0 ≤ s) : CauchySeq (fun R => fin.truncation R s) := by
    refine Metric.cauchySeq_iff'.mpr ?_
    intro ε hε
    have hl : Tendsto (fun R => r.C * (exp (-r.μ*R)*exp (r.μ*s)*(r.C*B))) atTop (𝓝 0) := by
      simpa only [zero_mul,mul_zero] using
        ((r.decay_tendsto.mul_const (exp (r.μ*s))).mul_const (r.C*B)).const_mul r.C
    obtain ⟨R,hR,he⟩ := ((eventually_ge_atTop s).and (hl.eventually (gt_mem_nhds hε))).exists
    refine ⟨R,fun U hu => ?_⟩
    have hr := hs.trans hR
    obtain ⟨hz,hzero⟩ := fin.truncation_spec hr
    have hw := fin.restrict hr hu (fin.truncation_spec (hr.trans hu)).1
    apply lt_of_le_of_lt (System.homogeneous_estimate hw hz ⟨hs,hR⟩)
    rw [hzero,dist_zero_right]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (r.decay_le hR)
      (bound ⟨hr,hu⟩) (norm_nonneg _) (by positivity)) r.Cpos.le).trans_lt he
  let v := fun t => limUnder atTop (fun R => fin.truncation R t)
  have hl (s) (hs : 0 ≤ s) :
      Tendsto (fun R => fin.truncation R s) atTop (𝓝 (v s)) :=
    (cauchy s hs).tendsto_limUnder
  refine ⟨v,⟨⟨r.C * B,fun s hs => le_of_tendsto (hl s hs).norm ?_⟩,?_⟩,hl⟩
  · filter_upwards [eventually_ge_atTop s] with R hR using bound ⟨hs,hR⟩
  · intro T ht
    obtain ⟨w,hw,hwT⟩ := fin.solve T ht (v T)
    apply fin.congr ht hw
    intro s hs
    have left := (hl s hs.1).dist (tendsto_const_nhds (x := w s))
    have right := (((hl T ht).dist (tendsto_const_nhds (x := w T))).const_mul
      (exp (-r.ν*(T-s)))).const_mul r.C
    have hle := le_of_tendsto_of_tendsto left right (by
      filter_upwards [eventually_ge_atTop T] with R hR
      exact System.homogeneous_estimate
        (fin.restrict ht hR (fin.truncation_spec (ht.trans hR)).1) hw hs)
    rw [hwT,dist_self,mul_zero,mul_zero] at hle
    exact (dist_le_zero.mp hle).symm

end Inputs
end ExactFluid.FastSolver
end
