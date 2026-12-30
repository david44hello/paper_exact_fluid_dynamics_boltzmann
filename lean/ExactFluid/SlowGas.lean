-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib
public import ExactFluid.Slow
public import ExactFluid.Graph
public import ExactFluid.Fourier
public import ExactFluid.MemoryPDE

@[expose] public section

noncomputable section
namespace ExactFluid.SlowGas

/-!
# Proposition 2.9 in the weighted gas space
Starred sources throughout the kinetic chart.
The nonlinear construction uses the slow group,
the two source projections and the graph of the modified problem.

## How to apply the results

* `content_of_chart` chooses positive constants before the gas mass and gives
  the first-shell spectral minimum, an admissible cutoff, and
  the result for each admissible cutoff and compatible graph. Use β such
  that the upper cutoff is β times the mass. For the paper q > 6.
* `Modes.large_mass` gives the spectral conclusion alone. The Fourier
  generator on each mode is the complex linearization of ExactFluid.collision.
  `Modes.Eigenvalue` uses its Fourier direct sum. Identifying this model
  with the spatial Gaussian generator uses the classical Fourier transform
  and domain identification, external to this file.
* `solution_on_graph` only needs the splitting at the minimizing rate.
  `Chart.Inputs.from_mode` accepts a single free profile with norm bounds.
  `Chart.graphSet_eq` allows any extension of the same graph outside the
  open chart. `Decays.excludes_faster` rules out any strictly faster rate.

## Intermediate results used for the concrete Boltzmann operators

1. `Modes.LocalSpectrum` is the unit, centered problem at the chosen
   temperature. Supply the projected and dissipative estimates (lower),
   the five local branches, cubic errors, realization and local isolation
   (Propositions 2.7 and 2.9, including analytic perturbation).
   No global spectral minimum, gap away from the first shell, mass scaling,
   rotation, or velocity-shift law is assumed.
2. `Modes.Selects` expresses slow spectral inclusion and the linear action
   on the first Fourier block above the cutoff. `Blocks.atCutoff` reduces
   the varying projections to exponential-polynomial bounds on finitely
   many generalized eigenspaces and their commutation with translations.
3. `CollisionLaw` uses the same starred source as `PositiveFlow.Model`.
   `StarChart` supplies the law for the collision map constructed from R1.
   `Chart.Linear` requires the two finite prescribed-source transport
   identities, the slow Duhamel identification and collision conservation.
   The slow and fast equations in these inputs are linear with given source.
4. `Chart.ofFinite` builds the chart from the modified system estimates and
   finite solvers of Graph. Supply the cutoff identities in `Chart.Inner`,
   translation laws in `Chart.Action` and `Chart.Action.Commutes`, and
   positive endpoint coverage `Chart.Covers`. The latter follows from
   `Chart.Shooting` (positive finite data, continuous stopping map, and
   boundary identity) and the classical closed-ball theorem `Chart.Brouwer`.
   These are inputs from the preceding manifold construction.

The resulting `solution q` uses the original collision integral, and the
proof includes gluing of measurable representatives and all restarts and
translations. None of the hypotheses asks for the desired nonlinear orbit.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The actual action on the weighted L∞ space. -/
def shiftL (a : Box) : Gas →L[ℝ] Gas :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (origin_preserves a)).toContinuousLinearMap

theorem shiftL_apply (a : Box) (g : Gas) : shiftL a g = shift a g := rfl

theorem shiftL_norm (a : Box) (g : Gas) : ‖shiftL a g‖ = ‖g‖ :=
  Lp.norm_compMeasurePreserving g (origin_preserves a)

theorem equilibrium_shift {q : ℝ} {m : Maxwell} {M : Gas} (hM : equilibrium q m M)
    (a : Box) : shiftL a M = M := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving M (origin_preserves a),
    (origin_preserves a).quasiMeasurePreserving.ae hM, hM] with z he hz hz'
  change M (origin a z) / bracket z.2 ^ q = m.value z.2 at hz
  change M z / bracket z.2 ^ q = m.value z.2 at hz'
  exact he.trans ((div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp
    (hz.trans hz'.symm))

/-- Change from initial to current phase point. -/
def flow (t : ℝ) (z : Phase) : Phase := (travel z.1 z.2 t, z.2)

theorem flow_preserves (t : ℝ) : MeasurePreserving (flow t) volume volume := by
  let g (v : Velocity) (x : Box) := travel x v t
  have hc : Continuous (Function.uncurry g) := by
    apply continuous_pi
    intro j
    exact (show Continuous (fun p : Velocity × Box => p.2 j) by fun_prop).add
      ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (show Continuous (fun p : Velocity × Box => t * p.1 j) by fun_prop))
  have hm (v : Velocity) : MeasurePreserving (g v) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
      (f := fun j x => x + ((t * v j : ℝ) : AddCircle (1 : ℝ)))
      (fun j => measurePreserving_add_right volume _)
  have h := (MeasurePreserving.id (volume : Measure Velocity)).skew_product
    (g := g) hc.measurable (Eventually.of_forall fun v => (hm v).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

theorem travel_shift (a x : Box) (v : Velocity) (t : ℝ) :
    a + travel x v t = travel (a + x) v t := by
  ext j
  simp [travel, add_assoc]

theorem travel_time (x : Box) (v : Velocity) (s t : ℝ) :
    travel (travel x v s) v t = travel x v (s + t) := by
  ext j
  simp [travel, add_mul, add_assoc]

theorem travel_zero (x : Box) (v : Velocity) : travel x v 0 = x := by
  ext j
  simp [travel]

/-! ## Finite representatives and changes of origin -/

abbrev Rep := ℝ → Phase → ℝ

def rhs (f : Rep) (z : Phase) (t : ℝ) : ℝ :=
  let fv := fun w => f t (travel z.1 z.2 t, w)
  collision fv fv z.2

def Step (f : Rep) (z : Phase) (s t : ℝ) : Prop :=
  IntervalIntegrable (rhs f z) volume s t ∧
    f t (flow t z) = f s (flow s z) + ∫ u in s..t, rhs f z u

/-- The integrated equation only on a finite time interval, with no choice
of representative required beyond the endpoint. -/
def SegmentRep (q : ℝ) (F : Orbit) (T : ℝ≥0) (f : Rep) : Prop :=
  Measurable (Function.uncurry f) ∧
  (∀ t : ℝ≥0, t ≤ T → ∀ᵐ z : Phase, f t z = density q (F t) z) ∧
  ∀ᵐ z : Phase, ∀ t ∈ Icc (0:ℝ) T, Step f z 0 t

variable {q : ℝ} {F : Orbit} {f g : Rep} {z : Phase} {s u t : ℝ}

theorem Step.trans (h : Step f z s u) (k : Step f z u t) : Step f z s t := by
  refine ⟨h.1.trans k.1, ?_⟩
  rw [k.2, h.2, ← intervalIntegral.integral_add_adjacent_intervals h.1 k.1, add_assoc]

theorem Step.between (h : Step f z s u) (k : Step f z s t) : Step f z u t := by
  refine ⟨h.1.symm.trans k.1, ?_⟩
  rw [k.2, h.2, ← intervalIntegral.integral_interval_sub_left k.1 h.1]
  abel

theorem Step.refl (f : Rep) (z : Phase) (s : ℝ) : Step f z s s := by
  simp [Step]

/-- The collision integrand on (s,t] uses only values on that half-open
interval. At s only the value on the single characteristic must match. -/
theorem Step.replace (h : Step f z s t) (hst : s < t)
    (hs : g s (flow s z) = f s (flow s z)) (he : ∀ r ∈ Ioc s t, g r = f r) :
    Step g z s t := by
  have hl : rhs f z =ᵐ[volume.restrict (uIoc s t)] rhs g z := by
    rw [uIoc_of_le hst.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold rhs
    rw [he r hr]
  refine ⟨h.1.congr_ae hl, ?_⟩
  rw [he t ⟨hst, le_rfl⟩, hs, ← intervalIntegral.integral_congr_ae_restrict hl]
  exact h.2

theorem of_steps (hm : Measurable (Function.uncurry f))
    (hd : ∀ t : ℝ≥0, ∀ᵐ z : Phase, f t z = density q (F t) z)
    (he : ∀ᵐ z : Phase, ∀ t : ℝ, 0 ≤ t → Step f z 0 t) : characteristic q F := by
  refine ⟨f, hm, hd, ?_⟩
  filter_upwards [he] with z hz
  intro T
  have h := hz T T.coe_nonneg
  have e : flow 0 z = z := by simp [flow, travel_zero]
  have h' := h.2
  rw [e] at h'
  exact ⟨h.1,h'⟩

/-- Select one representative on each (n,n+1]. Only countably many
agreements at the joints have to hold almost everywhere. -/
def patch (w : ℕ → Rep) (t : ℝ) : Phase → ℝ := w ⌈t⌉₊ t

theorem patch_measurable (w : ℕ → Rep) (hm : ∀ n, Measurable (Function.uncurry (w n))) :
    Measurable (Function.uncurry (patch w)) := by
  have h : Measurable (fun p : (ℝ × Phase) × ℕ => w p.2 p.1.1 p.1.2) :=
    measurable_from_prod_countable_left hm
  exact h.comp (measurable_id.prodMk measurable_fst.nat_ceil)

theorem patch_step (w : ℕ → Rep) (z : Phase)
    (he : ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) n, Step (w n) z 0 t)
    (hj : ∀ n : ℕ, patch w n (flow n z) = w (n+1) n (flow n z))
    (t : ℝ) (ht : 0 ≤ t) : Step (patch w) z 0 t := by
  suffices ∀ n : ℕ, ∀ r ∈ Icc (0:ℝ) n, Step (patch w) z 0 r from
    this ⌈t⌉₊ t ⟨ht, Nat.le_ceil t⟩
  intro n
  induction n with
  | zero =>
    intro r hr
    have hr' : r = 0 := le_antisymm (by simpa using hr.2) hr.1
    rw [hr']
    exact Step.refl _ _ _
  | succ n ih =>
    intro r hr
    rcases le_or_gt r (n:ℝ) with hh | hh
    · exact ih r ⟨hr.1, hh⟩
    have e := (he (n+1) n ⟨by positivity, hh.le.trans hr.2⟩).between (he _ _ hr)
    refine (ih n ⟨by positivity, le_rfl⟩).trans (e.replace hh (hj n) ?_)
    intro b hb
    have hceil : ⌈b⌉₊ = n+1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero n)).mpr
      ⟨by simpa using hb.1, hb.2.trans hr.2⟩
    rw [patch, hceil]

theorem characteristic_of_segments (localRep : ∀ n : ℕ, ∃ f, SegmentRep q F n f) :
    characteristic q F := by
  choose w hw using localRep
  have hd (t : ℝ≥0) : ∀ᵐ z : Phase, patch w t z = density q (F t) z :=
    (hw ⌈(t:ℝ)⌉₊).2.1 _ (by exact_mod_cast Nat.le_ceil (t:ℝ))
  refine of_steps (patch_measurable w (fun n => (hw n).1)) hd ?_
  have hj (n : ℕ) : ∀ᵐ z : Phase, patch w n (flow n z) = w (n+1) n (flow n z) := by
    apply (flow_preserves n).quasiMeasurePreserving.ae
      (p := fun z => patch w n z = w (n+1) n z)
    filter_upwards [hd n, (hw (n+1)).2.1 n (by exact_mod_cast Nat.le_succ n)] with z h k
    simpa using h.trans k.symm
  filter_upwards [ae_all_iff.mpr hj, ae_all_iff.mpr (fun n => (hw n).2.2)] with z hz he
  exact patch_step w z (by simpa using he) hz

def move (s : ℝ) (a : Box) (f : Rep) (u : ℝ) (z : Phase) :=
  f (s + u) (origin a z)

def base (s : ℝ) (a : Box) (z : Phase) := flow (-s) (origin a z)

theorem base_preserves (s : ℝ) (a : Box) : MeasurePreserving (base s a) volume volume :=
  (flow_preserves (-s)).comp (origin_preserves a)

theorem travel_base (s : ℝ) (a : Box) (z : Phase) (t : ℝ) :
    travel (base s a z).1 (base s a z).2 (s + t) = a + travel z.1 z.2 t := by
  change travel (travel (a + z.1) z.2 (-s)) z.2 (s+t) = _
  rw [travel_time, neg_add_cancel_left, travel_shift]

theorem move_eval (s : ℝ) (a : Box) (f : Rep) (t : ℝ) (z : Phase) :
    move s a f t (flow t z) = f (s+t) (flow (s+t) (base s a z)) := by
  unfold move
  have e : flow (s+t) (base s a z) = origin a (flow t z) :=
    Prod.ext (travel_base s a z t) rfl
  rw [e]

theorem rhs_move (s : ℝ) (a : Box) (f : Rep) (z : Phase) :
    rhs (move s a f) z = fun u => rhs f (base s a z) (s+u) := by
  funext u
  unfold rhs
  rw [travel_base]
  rfl

theorem Step.move_origin (a : Box) (h : Step f (base s a z) s (s+t)) :
    Step (move s a f) z 0 t := by
  unfold Step
  rw [rhs_move, move_eval, move_eval, intervalIntegral.integral_comp_add_left, add_zero]
  exact ⟨by simpa only [sub_self, add_sub_cancel_left] using h.1.comp_add_left s, h.2⟩

/-- A single characteristic identity supplies every restart and translate,
including the uniform almost-everywhere quantifier over all later times. -/
theorem change_origin (hc : characteristic q F) (s : ℝ≥0) (a : Box) :
    characteristic q (translate a (tailOrbit F s)) := by
  obtain ⟨f, hm, hd, he⟩ := hc
  apply of_steps (f := move s a f)
  · exact hm.comp ((measurable_const.add measurable_fst).prodMk
      ((origin_preserves a).measurable.comp measurable_snd))
  · intro t
    filter_upwards [(origin_preserves a).quasiMeasurePreserving.ae (hd (s+t)),
      Lp.coeFn_compMeasurePreserving (F (s+t)) (origin_preserves a)] with z h hz
    change f ((s:ℝ) + t) (origin a z) = (shift a (F (s+t))) z / _
    rw [show (shift a (F (s+t))) z = (F (s+t)) (origin a z) from hz]
    exact h
  · filter_upwards [(base_preserves s a).quasiMeasurePreserving.ae he] with z hz
    intro t ht
    have h (u : ℝ≥0) : Step f (base s a z) 0 u := by
      refine ⟨(hz u).1, ?_⟩
      rw [show flow 0 (base s a z) = base s a z by simp [flow, travel_zero]]
      exact (hz u).2
    have he := h ⟨(s:ℝ) + t, add_nonneg s.coe_nonneg ht⟩
    exact Step.move_origin a ((h s).between he)

theorem solution_of_segments (hp : ∀ t, nonnegative (F t)) (hc : Continuous F)
    (h : ∀ n : ℕ, ∃ f, SegmentRep q F n f) : solution q F := by
  refine ⟨hp, fun T => ?_, change_origin (characteristic_of_segments h)⟩
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ≥0) ≤ T from bot_le)) hc.norm.continuousOn
  exact ⟨‖F s‖, fun t ht => hs (show t ∈ Icc (0:ℝ≥0) T from ⟨bot_le,ht⟩)⟩

theorem equilibrium_ne_zero {m : Maxwell} {M : Gas} (hM : equilibrium q m M) : M ≠ 0 := by
  intro e
  subst M
  obtain ⟨z, hz, he⟩ := (Filter.Eventually.and hM
    (Lp.coeFn_zero ℝ ∞ (volume : Measure Phase))).exists
  have h : (0 : Gas) z = 0 := he
  exact (m.value_pos z.2).ne' (by simpa [density,h] using hz.symm)

/-! ## The backward problem on the actual graph -/

/-- Uniqueness with the nonlinear source evaluated on the graph. This uses the
backward estimate on the whole modified box, so that the comparison history
need not be assumed to lie in the inner chart. -/
theorem backward_unique {A W Z : Type*} [MetricSpace A] [NormedAddCommGroup W]
    [NormedAddCommGroup Z] {r : Graph.Rates} {L : Graph.System r A W Z}
    {h : A → W} (hg : L.Properties h) (hs : r.Small) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → A} {p : Graph.Path A W} (hx : L.Slow T x (L.forcing x (h ∘ x)))
    (hp : L.Segment T p) (he : x 0 = p.x 0)
    (hon : ∀ t ∈ Icc 0 T, p.z t = h (p.x t)) : EqOn x p.x (Icc 0 T) := by
  let w := fun t => Real.exp (-r.μ * t) * dist (x t) (p.x t)
  have hw (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ w t :=
    mul_nonneg (Real.exp_pos _).le dist_nonneg
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : w t ≤ 6*r.δ :=
    (mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.μpos.le) ht.1))).trans (L.diam _ _)
  have hsmall : 4 * r.slowGain < 1 := by
    unfold Graph.Rates.Small at hs
    linarith [r.fastGain_nn]
  have bound (D : ℝ) (hD : 0 ≤ D) (hd : ∀ t ∈ Icc 0 T, w t ≤ D)
      (t : ℝ) (ht : t ∈ Icc 0 T) : w t ≤ 0 + r.slowGain * (2 * D + 0) := by
    have hn (s : ℝ) (he' : s ∈ Icc 0 t) :
        dist (L.forcing x (h ∘ x) s) (L.forcing p.x p.z s) ≤
          r.ε * (2*D) * Real.exp (r.μ*s) := by
      have hst : s ∈ Icc 0 T := ⟨he'.1,he'.2.trans ht.2⟩
      have hl := (hg.lip.dist_le_mul (x s) (p.x s)).trans
        (mul_le_of_le_one_left dist_nonneg (r.factor_lt_one hs).le)
      have hh := Graph.discounted_le_iff.mp (hd s hst)
      have h₁ : ‖h (x s)‖ ≤ r.δ := (hg.small _).trans (r.radius_le hs)
      have h₂ := hp.bound s hst
      refine (L.sourceLip _ _ _ _ h₁ h₂).trans ?_
      rw [hon s hst, mul_assoc r.ε]
      apply mul_le_mul_of_nonneg_left _ r.εnn
      linarith only [hh,hl]
    have e := Graph.System.slow_response hx hp.slow ht (mul_nonneg r.εnn
      (mul_nonneg (by norm_num) hD)) hn
    rw [he, dist_self] at e
    exact e.trans_eq (by unfold Graph.Rates.slowGain; ring)
  intro t ht
  have hh := Graph.absorb (nonempty_Icc.mpr hT) hw hb hsmall bound t ht
  unfold w at hh
  rw [Graph.discounted_le_iff] at hh
  exact dist_le_zero.mp (by simpa using hh)

/-! ## Restriction of the modified graph to the inner chart -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Base (r : Graph.Rates) (E : Type) [NormedAddCommGroup E] :=
  ↥(Metric.closedBall (0:E) (3*r.δ))

/-- The box, slow embedding and bounded projection, and the history graph
from the modified problem. Fast vectors live in the kernel of the projection.
The ambient function h is specified only on the inner chart. -/
structure Chart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  r : Graph.Rates
  small : r.Small
  i : E →L[ℝ] Gas
  π : Gas →L[ℝ] E
  left : ∀ x, π (i x) = x
  sys : Graph.System r (Base r E) (↥π.ker) Gas
  g : Base r E → ↥π.ker
  props : sys.Properties g
  rest : ∀ b : Base r E, b.val = 0 → sys.Past ⟨fun _ => b, fun _ => 0⟩

namespace Chart

variable (A : Chart E)

def pt (x : E) (hx : ‖x‖ < A.r.δ) : Base A.r E :=
  ⟨x, by rw [Metric.mem_closedBall, dist_zero_right]; linarith [A.r.δpos]⟩

/-- An extension by zero away from the chart has no effect on graphSet. -/
def h (x : E) : Gas :=
  if hx : ‖x‖ < A.r.δ then (A.g (A.pt x hx)).val else 0

theorem h_eq {x : E} (hx : ‖x‖ < A.r.δ) : A.h x = (A.g (A.pt x hx)).val := by
  simp only [h, dite_eq_left hx]

theorem h_zero : A.h 0 = 0 := by
  have hz : ‖(0:E)‖ < A.r.δ := by simpa using A.r.δpos
  rw [A.h_eq hz, A.props.equilibrium _ _ (A.rest (A.pt 0 hz) rfl)]
  rfl

theorem h_lip : LipschitzOnWith A.r.factor A.h {x | ‖x‖ < A.r.δ} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [A.h_eq hx, A.h_eq hy]
  exact A.props.lip.dist_le_mul _ _

def localGraph : Slow.LocalGraph E Gas :=
  Slow.LocalGraph.ofRemainder A.i A.π A.h A.r.δpos A.left A.h_zero
    (fun x hx => by rw [A.h_eq hx]; exact (A.g (A.pt x hx)).property) A.h_lip

theorem lift_eq (x : E) : A.localGraph.lift x = A.i x + A.h x := rfl

theorem graph_mem (M : Gas) {x : E} (hx : ‖x‖ < A.r.δ) :
    M + A.localGraph.lift x ∈ graphSet M A.i A.h A.r.δ :=
  ⟨x, by simpa [Metric.mem_ball] using hx, add_assoc _ _ _⟩

/-- For an inner slow path x, run time backwards from T. Negative physical
times are irrelevant. The projection into the box uses the pointwise bound. -/
def reverse (x : ℝ≥0 → E) (hx : ∀ t, ‖x t‖ < A.r.δ) (T : ℝ≥0) (s : ℝ) :
    Base A.r E := A.pt (x ((T:ℝ)-s).toNNReal) (hx _)

def perturb (b : Base A.r E) (w : ↥A.π.ker) : Gas := A.i b.val + w.val

def phasePath (p : Graph.Path (Base A.r E) (↥A.π.ker)) (T : ℝ≥0) (t : ℝ≥0) : Gas :=
  A.perturb (p.x ((T:ℝ)-t)) (p.z ((T:ℝ)-t))

theorem perturb_pt {x : E} (hx : ‖x‖ < A.r.δ) :
    A.perturb (A.pt x hx) (A.g (A.pt x hx)) = A.localGraph.lift x := by
  rw [A.lift_eq, A.h_eq hx]
  rfl

/-- Identify a finite interval with one of the already constructed histories.
The assumption concerns only the slow equation with prescribed source. -/
theorem find_history {x : ℝ≥0 → E} (hx : ∀ t, ‖x t‖ < A.r.δ) (T : ℝ≥0)
    (hslow : A.sys.Slow T (A.reverse x hx T)
      (A.sys.forcing (A.reverse x hx T) (A.g ∘ A.reverse x hx T))) :
    ∃ p, A.sys.Segment T p ∧
      (∀ s ∈ Icc (0:ℝ) T, ‖(p.x s).val‖ < A.r.δ) ∧
      ∀ t : ℝ≥0, t ≤ T → A.phasePath p T t = A.localGraph.lift (x t) := by
  obtain ⟨p,hp,h₀,_,hon⟩ := A.props.backward (A.reverse x hx T 0)
  have hseg := hp T T.coe_nonneg
  have h := backward_unique A.props A.small T.coe_nonneg hslow hseg h₀.symm
    (fun _ hs => hon _ hs.1)
  refine ⟨p,hseg,?_,?_⟩
  · intro s hs
    rw [← h hs]
    exact hx _
  · intro t ht
    have hs : (T:ℝ)-t ∈ Icc (0:ℝ) T :=
      ⟨sub_nonneg.mpr (show (t:ℝ) ≤ T from ht), sub_le_self _ t.coe_nonneg⟩
    unfold phasePath
    rw [hon _ hs.1, ← h hs]
    unfold reverse
    rw [A.perturb_pt, sub_sub_cancel, Real.toNNReal_coe]

end Chart

/-! ## The collision operator and the Maxwellian -/

/-- The state and starred source are both stored as weighted L∞ classes. -/
abbrev Quadratic := Gas →L[ℝ] Gas →L[ℝ] Gas

/-- Decode a starred source with the fixed background collision frequency. -/
def starRhs (q : ℝ) (m : Maxwell) (g : Gas) (z : Phase) : ℝ :=
  MemoryPDE.nu m z.2 * density q g z

variable {m : Maxwell}

/-- Only the diagonal identity is needed, for any measurable representative. -/
def CollisionLaw (q : ℝ) (m : Maxwell) (B : Quadratic) : Prop :=
  ∀ g : Gas, ∀ v : Phase → ℝ, Measurable v → (∀ᵐ z, v z = density q g z) →
    ∀ᵐ z : Phase, starRhs q m (B g g) z =
      collision (fun w => v (z.1,w)) (fun w => v (z.1,w)) z.2

theorem density_add (q : ℝ) (g h : Gas) :
    ∀ᵐ z, density q (g+h) z = density q g z + density q h z := by
  filter_upwards [Lp.coeFn_add g h] with z hz
  simp only [density, hz, Pi.add_apply, add_div]

theorem density_ext (q : ℝ) {g h : Gas} (e : ∀ᵐ z, density q g z = density q h z) :
    g = h := by
  apply Lp.ext
  filter_upwards [e] with z hz
  exact (div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp hz

theorem density_shift (q : ℝ) (a : Box) (g : Gas) :
    ∀ᵐ z, density q (shiftL a g) z = density q g (origin a z) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving g (origin_preserves a)] with z hz
  exact congrArg (fun b => b / bracket z.2 ^ q) hz

theorem measurable_density (q : ℝ) (g : Gas) : Measurable (density q g) := by
  have hg : Measurable (fun z => g z) := (Lp.stronglyMeasurable g).measurable
  exact hg.div (by unfold bracket; fun_prop)

theorem starRhs_ext (q : ℝ) (m : Maxwell) {g h : Gas}
    (he : ∀ᵐ z, starRhs q m g z = starRhs q m h z) : g = h := by
  apply density_ext q
  filter_upwards [he] with z hz
  exact mul_left_cancel₀ ((MemoryPDE.frequency m).nu_pos z.2).ne' hz

theorem starRhs_shift (q : ℝ) (m : Maxwell) (a : Box) (g : Gas) :
    ∀ᵐ z, starRhs q m (shiftL a g) z = starRhs q m g (origin a z) := by
  filter_upwards [density_shift q a g] with z hz
  exact congrArg (MemoryPDE.nu m z.2 * ·) hz

theorem starRhs_add (q : ℝ) (m : Maxwell) (g h : Gas) :
    ∀ᵐ z, starRhs q m (g+h) z = starRhs q m g z + starRhs q m h z := by
  filter_upwards [density_add q g h] with z hz
  rw [starRhs, hz, mul_add]
  rfl

theorem collision_shift {B : Quadratic} (hB : CollisionLaw q m B) (a : Box) (g : Gas) :
    B (shiftL a g) (shiftL a g) = shiftL a (B g g) := by
  have h₁ := hB (shiftL a g) (density q g ∘ origin a)
    ((measurable_density q g).comp (origin_preserves a).measurable)
    (by filter_upwards [density_shift q a g] with z h using h.symm)
  have h₂ := (origin_preserves a).quasiMeasurePreserving.ae
    (hB g (density q g) (measurable_density q g) (Eventually.of_forall fun _ => rfl))
  apply starRhs_ext q m
  filter_upwards [h₁,h₂,starRhs_shift q m a (B g g)] with z hx hy hz
  exact hx.trans (hy.symm.trans hz.symm)

theorem sphere_probability : IsProbabilityMeasure uniformSphere := by
  let μ := (volume : Measure Velocity).toSphere
  have h : μ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  constructor
  change ((μ univ)⁻¹ • μ) univ = 1
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem maxwell_measurable (m : Maxwell) : Measurable m.value := by
  unfold Maxwell.value
  fun_prop

/-- Conservation of the centered sum of squares for the sphere
parametrization used by Kinetic.gain. -/
theorem kinetic_energy (v w u : Velocity) (ω : Direction) :
    let c := (1/2:ℝ) • (v+w)
    let d := (‖v-w‖/2) • ω.val
    ‖c + d - u‖^2 + ‖c - d - u‖^2 = ‖v - u‖^2 + ‖w - u‖^2 := by
  intro c d
  have e₁ : c - u = (1/2:ℝ) • ((v-u) + (w-u)) := by unfold c; module
  have e₂ : ‖d‖ = ‖v-w‖ / 2 := by
    have h : ‖ω.val‖ = 1 := by simp
    unfold d
    rw [norm_smul, Real.norm_of_nonneg (by positivity), h, mul_one]
  rw [show c + d - u = (c-u) + d by abel, show c - d - u = (c-u) - d by abel,
    parallelogram_law_with_norm ℝ, e₁, e₂, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := parallelogram_law_with_norm ℝ (v-u) (w-u)
  rw [sub_sub_sub_cancel_right] at h
  linarith

theorem detailed_balance (m : Maxwell) (v w : Velocity) (ω : Direction) :
    let c := (1/2:ℝ) • (v+w)
    let d := (‖v-w‖/2) • ω.val
    m.value (c + d) * m.value (c - d) = m.value v * m.value w := by
  intro c d
  have e : -(‖c + d - m.mean‖^2) / (2*m.temperature) +
      -(‖c - d - m.mean‖^2) / (2*m.temperature) =
      -(‖v - m.mean‖^2) / (2*m.temperature) + -(‖w - m.mean‖^2) / (2*m.temperature) := by
    rw [← add_div, ← add_div, ← neg_add, ← neg_add, kinetic_energy v w m.mean ω]
  unfold Maxwell.value
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _),
    ← Real.exp_add, ← Real.exp_add, e]

theorem maxwell_collision (m : Maxwell) (v : Velocity) : collision m.value m.value v = 0 := by
  have := sphere_probability
  have h (w : Velocity) :
      (∫ ω : Direction,
        let c := (1/2:ℝ) • (v+w)
        let d := (‖v-w‖/2) • ω.val
        ‖v-w‖ * (m.value (c+d) * m.value (c-d) + m.value (c+d) * m.value (c-d))
        ∂uniformSphere) = (2 * m.value v) * (‖v-w‖ * m.value w) := by
    simp only [detailed_balance, integral_const, probReal_univ, one_smul]
    ring
  unfold collision gain collisionRate
  simp_rw [h]
  rw [integral_const_mul]
  ring

theorem collision_equilibrium {B : Quadratic} {M : Gas} {m : Maxwell}
    (hB : CollisionLaw q m B) (hM : equilibrium q m M) : B M M = 0 := by
  have h := hB M (fun z => m.value z.2)
    ((maxwell_measurable m).comp measurable_snd) (by filter_upwards [hM] with z hz using hz.symm)
  apply starRhs_ext q m
  filter_upwards [h] with z hz
  rw [hz, maxwell_collision]
  simp [starRhs, density]

/-! ## Reconstructing the nonlinear characteristic equation -/

private theorem integral_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {w : α → β → ℝ} (h : Measurable (Function.uncurry w)) :
    Measurable (fun y => ∫ b, w y b ∂μ) :=
  (h.stronglyMeasurable.integral_prod_right).measurable

/-- Joint measurability of the raw collision evaluated at a moving velocity.
No continuity in the sup norm of translations is needed. -/
theorem collision_measurable {α : Type*} [MeasurableSpace α] (w : α → Velocity → ℝ)
    (hw : Measurable (Function.uncurry w)) (v : α → Velocity) (hv : Measurable v) :
    Measurable (fun a => collision (w a) (w a) (v a)) := by
  have hi := sphere_probability
  have rate : Measurable (fun a => collisionRate (w a) (v a)) := by
    unfold collisionRate
    apply integral_measurable
    exact ((hv.comp measurable_fst).sub measurable_snd).norm.mul hw
  have hdiag : Measurable (fun a => w a (v a)) :=
    hw.comp (measurable_id.prodMk hv)
  have hg : Measurable (fun a => gain (w a) (w a) (v a)) := by
    unfold gain
    apply Measurable.mul measurable_const
    apply integral_measurable
    unfold Function.uncurry
    apply integral_measurable
    let A := (α × Velocity) × Direction
    have va : Measurable (fun p : A => v p.1.1) := hv.comp (measurable_fst.comp measurable_fst)
    have vb : Measurable (fun p : A => p.1.2) := measurable_snd.comp measurable_fst
    have vc : Measurable (fun p : A => (1/2:ℝ) • (v p.1.1 + p.1.2)) :=
      (va.add vb).const_smul (1/2:ℝ)
    have vd : Measurable (fun p : A => (‖v p.1.1 - p.1.2‖ / 2) • p.2.val) :=
      ((va.sub vb).norm.div_const (2:ℝ)).smul (measurable_subtypeVal.comp measurable_snd)
    have plus := hw.comp ((measurable_fst.comp measurable_fst).prodMk (vc.add vd))
    have minus := hw.comp ((measurable_fst.comp measurable_fst).prodMk (vc.sub vd))
    exact (va.sub vb).norm.mul ((plus.mul minus).add (plus.mul minus))
  exact hg.sub (((hdiag.mul rate).add (hdiag.mul rate)).div_const _)

theorem measurable_flow : Measurable (fun p : ℝ × Phase => flow p.1 p.2) := by
  apply Continuous.measurable
  apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
  apply continuous_pi
  intro j
  exact (show Continuous (fun p : ℝ × Phase => p.2.1 j) by fun_prop).add
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (show Continuous (fun p : ℝ × Phase => p.1 * p.2.2 j) by fun_prop))

theorem rhs_measurable (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => rhs f p.2 p.1) := by
  let w := fun (p : ℝ × Phase) (b : Velocity) => f p.1 ((flow p.1 p.2).1,b)
  have h : Measurable (Function.uncurry w) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_flow.fst.comp measurable_fst).prodMk measurable_snd))
  exact collision_measurable w h (fun p => p.2.2) (measurable_snd.comp measurable_snd)

/-- Convert the identity at almost every phase point for each time to the
time identity along almost every characteristic. -/
theorem source_on_lines {T : ℝ≥0} {B : Quadratic} (hB : CollisionLaw q m B)
    (hf : Measurable (Function.uncurry f)) (hj : Measurable (Function.uncurry g))
    (hv : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ z, f t z = density q (F t) z)
    (hn : ∀ t : ℝ≥0, t ≤ T → ∀ᵐ z, g t z = starRhs q m (B (F t) (F t)) z) :
    ∀ᵐ z : Phase, (fun s => g s (flow s z)) =ᵐ[volume.restrict (Icc (0:ℝ) T)] rhs f z := by
  have hm : MeasurableSet {p : ℝ × Phase | g p.1 (flow p.1 p.2) = rhs f p.2 p.1} :=
    measurableSet_eq_fun (hj.comp (measurable_fst.prodMk measurable_flow)) (rhs_measurable hf)
  refine (Measure.ae_ae_comm (p := fun s z => g s (flow s z) = rhs f z s) hm).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  let u : ℝ≥0 := ⟨s,hs.1⟩
  have hu : u ≤ T := hs.2
  have h := hB (F u) (f s) (hf.comp (measurable_const.prodMk measurable_id)) (hv u hu)
  filter_upwards [(flow_preserves s).quasiMeasurePreserving.ae (hn u hu),
    (flow_preserves s).quasiMeasurePreserving.ae h] with z he hk
  exact he.trans hk

/-- Finite transport with independently prescribed right side. Both fields
are L∞ classes. The source is decoded with the fixed frequency of m. -/
def Transport (q : ℝ) (m : Maxwell) (T : ℝ≥0) (U H : Orbit) : Prop :=
  ∃ f j : Rep, Measurable (Function.uncurry f) ∧ Measurable (Function.uncurry j) ∧
    (∀ t : ℝ≥0, t ≤ T → ∀ᵐ z, f t z = density q (U t) z) ∧
    (∀ t : ℝ≥0, t ≤ T → ∀ᵐ z, j t z = starRhs q m (H t) z) ∧
    ∀ᵐ z : Phase, ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable (fun s => j s (flow s z)) volume 0 t ∧
        f t (flow t z) = f 0 (flow 0 z) + ∫ s in (0:ℝ)..t, j s (flow s z)

namespace Transport
variable {T : ℝ≥0} {U V H K : Orbit}

theorem add (h : Transport q m T U H) (k : Transport q m T V K) :
    Transport q m T (fun t => U t + V t) (fun t => H t + K t) := by
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  obtain ⟨g,l,hg,hl,hv,hk,hd⟩ := k
  refine ⟨f+g,j+l,hf.add hg,hj.add hl,?_,?_,?_⟩
  · intro t ht
    filter_upwards [hu t ht, hv t ht, density_add q (U t) (V t)] with z a b c
    exact (congrArg₂ (· + ·) a b).trans c.symm
  · intro t ht
    filter_upwards [hh t ht, hk t ht, starRhs_add q m (H t) (K t)] with z a b c
    exact (congrArg₂ (· + ·) a b).trans c.symm
  · filter_upwards [he,hd] with z hz hz'
    intro t ht
    obtain ⟨ha,ea⟩ := hz t ht
    obtain ⟨hb,eb⟩ := hz' t ht
    refine ⟨ha.add hb, ?_⟩
    simp only [Pi.add_apply, ea, eb, intervalIntegral.integral_add ha hb]
    abel

theorem congr (h : Transport q m T U H) (hu : ∀ t ≤ T, U t = V t)
    (hh : ∀ t ≤ T, H t = K t) : Transport q m T V K := by
  obtain ⟨f,j,hf,hj,h₁,h₂,he⟩ := h
  exact ⟨f,j,hf,hj,fun t ht => by rw [← hu t ht]; exact h₁ t ht,
    fun t ht => by rw [← hh t ht]; exact h₂ t ht,he⟩

theorem segment {B : Quadratic} (hB : CollisionLaw q m B)
    (h : Transport q m T F (fun t => B (F t) (F t))) : ∃ f, SegmentRep q F T f := by
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  refine ⟨f,hf,hu,?_⟩
  filter_upwards [he,source_on_lines hB hf hj hu hh] with z hz hz'
  intro t ht
  have e : (fun s => j s (flow s z)) =ᵐ[volume.restrict (uIoc 0 t)] rhs f z := by
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0:ℝ) t ⊆ Icc (0:ℝ) (T:ℝ) from fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩) hz'
  refine ⟨(hz t ht).1.congr_ae e, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict e]
  exact (hz t ht).2

theorem constant {M : Gas} {m : Maxwell} (hM : equilibrium q m M) :
    Transport q m T (fun _ => M) (fun _ => 0) := by
  refine ⟨fun _ z => m.value z.2, fun _ _ => 0, ?_, measurable_const, ?_, ?_, ?_⟩
  · exact (maxwell_measurable m).comp (measurable_snd.comp measurable_snd)
  · intro t _
    filter_upwards [hM] with z h using h.symm
  · intro t _
    simp [starRhs, density]
  · exact Eventually.of_forall fun z t _ => by simp [flow]

end Transport

def linearized (B : Quadratic) (M y : Gas) := B M y + B y M

theorem linearized_add (B : Quadratic) (M y z : Gas) :
    linearized B M (y+z) = linearized B M y + linearized B M z := by
  unfold linearized
  rw [map_add,map_add]
  change _ + (B y M + B z M) = _
  abel

theorem nonlinear_source {M : Gas} {m : Maxwell} {B : Quadratic}
    (hB : CollisionLaw q m B) (hM : equilibrium q m M) (v : Gas) :
    B (M+v) (M+v) = linearized B M v + B v v := by
  rw [map_add B]
  change B M (M+v) + B v (M+v) = _
  rw [map_add,map_add,collision_equilibrium hB hM,zero_add,linearized,add_assoc]

/-- A forced linear perturbation with the quadratic source yields the
original finite characteristic equation after adding M. -/
theorem segment_of_forced {M : Gas} {m : Maxwell} {B : Quadratic} {T : ℝ≥0}
    (hB : CollisionLaw q m B) (hM : equilibrium q m M) (v : Orbit)
    (h : Transport q m T v (fun t => linearized B M (v t) + B (v t) (v t)))
    (e : ∀ t ≤ T, M + v t = F t) : ∃ f, SegmentRep q F T f := by
  apply Transport.segment hB
  apply ((Transport.constant hM).add h).congr e
  intro t ht
  rw [zero_add, ← e t ht, nonlinear_source hB hM]

/-! ## Typed local linear inputs

The slow projection acts on the starred source. Its image is embedded
in the state space and represented in the starred space by R.
-/

variable {σ : ℝ} {B : Quadratic} {M : Gas}

namespace Chart

variable (A : Chart E)

def slowField (T : ℝ≥0) (x : ℝ → Base A.r E) : Orbit :=
  fun t => A.i (x ((T:ℝ)-t)).val

def fastField (T : ℝ≥0) (z : ℝ → ↥A.π.ker) : Orbit :=
  fun t => (z ((T:ℝ)-t)).val

def projectedSource (q : ℝ) (m : Maxwell) (P : Gas →L[ℝ] E) (T : ℝ≥0) (n : ℝ → Gas) (R : Orbit) : Prop :=
  ∀ t ≤ T, ∀ᵐ z, starRhs q m (R t) z = density q (A.i (P (n ((T:ℝ)-t)))) z

/-- Identities of the modification in the region where the cutoff vanishes. -/
structure Inner (B : Quadratic) : Prop where
  theta : ∀ b : Base A.r E, ‖b.val‖ < A.r.δ → A.sys.θ b = 0
  source : ∀ b : Base A.r E, ‖b.val‖ < A.r.δ → ∀ w : ↥A.π.ker, ‖w‖ ≤ A.r.δ →
    A.sys.N b w = B (A.perturb b w) (A.perturb b w)

/-- Linear cases of the splitting lemma, expressed on finite intervals.
Both equations have a prescribed n. Neither requires a graph or a solution
of the nonlinear equation. Times in the system are ages counted from T. -/
structure Linear (q : ℝ) (m : Maxwell) (M : Gas) (B : Quadratic) (D : Slow.Projected σ Gas E) where
  P : Gas →L[ℝ] E
  conservation : ∀ g, D.all (B g g) = P (B g g)
  slow_formula : ∀ (T : ℝ≥0) (x : ℝ≥0 → E) (hx : ∀ t, ‖x t‖ < A.r.δ) (n : ℝ → Gas),
    Continuous x → ContinuousOn n (Icc 0 T) →
    (∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ) →
    (∀ t ≤ T, x t = D.S t (x 0) +
      ∫ s in Ioc (0:ℝ) t, D.S (t - s) (P (n ((T:ℝ)-s)))) →
      A.sys.Slow T (A.reverse x hx T) n
  slow_lift : ∀ (T : ℝ≥0) (x : ℝ → Base A.r E) (n : ℝ → Gas),
    (∀ s ∈ Icc (0:ℝ) T, ‖(x s).val‖ < A.r.δ) →
    ContinuousOn n (Icc 0 T) → (∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ) →
    A.sys.Slow T x n →
    ∃ R : Orbit, A.projectedSource q m P T n R ∧
      Transport q m T (A.slowField T x)
        (fun t => linearized B M (A.slowField T x t) + R t)
  fast_lift : ∀ (T : ℝ≥0) (a : ℝ → ℝ) (n : ℝ → Gas) (z : ℝ → ↥A.π.ker) (R : Orbit),
    (∀ s ∈ Icc (0:ℝ) T, a s = 0) → ContinuousOn n (Icc 0 T) →
    (∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ) →
    (∀ s ∈ Icc (0:ℝ) T, ‖z s‖ ≤ A.r.δ) →
    A.sys.Fast T a n z → A.projectedSource q m P T n R →
    Transport q m T (A.fastField T z)
      (fun t => linearized B M (A.fastField T z t) + (n ((T:ℝ)-t) - R t))

variable {A} {D : Slow.Projected σ Gas E}

/-- Linear reconstruction by adding the projected and complementary equations. -/
theorem Linear.reconstruct (L : A.Linear q m M B D) (inn : A.Inner B)
    {T : ℝ≥0} {p : Graph.Path (Base A.r E) (↥A.π.ker)}
    (hp : A.sys.Segment T p) (hc : ∀ s ∈ Icc (0:ℝ) T, ‖(p.x s).val‖ < A.r.δ)
    (hn : ContinuousOn (A.sys.forcing p.x p.z) (Icc (0:ℝ) T)) :
    Transport q m T (A.phasePath p T)
      (fun t => linearized B M (A.phasePath p T t) + B (A.phasePath p T t) (A.phasePath p T t)) := by
  have hb : ∀ s ∈ Icc (0:ℝ) T, ‖A.sys.forcing p.x p.z s‖ ≤ A.r.ε * A.r.δ :=
    fun s hs => A.sys.source _ _ (hp.bound s hs)
  obtain ⟨R,hR,hx⟩ := L.slow_lift T p.x _ hc hn hb hp.slow
  have hz := L.fast_lift T _ _ p.z R
    (fun s hs => inn.theta _ (hc s hs)) hn hb hp.bound hp.fast hR
  refine (hx.add hz).congr (fun _ _ => rfl) ?_
  intro t ht
  have hs : (T:ℝ) - t ∈ Icc (0:ℝ) T :=
    ⟨sub_nonneg.mpr (show (t:ℝ) ≤ T from ht), sub_le_self _ t.coe_nonneg⟩
  change _ + (_ + (A.sys.N _ _ - R t)) =
    linearized B M (A.slowField T p.x t + A.fastField T p.z t) + _
  rw [inn.source _ (hc _ hs) _ (hp.bound _ hs), linearized_add]
  unfold phasePath
  abel

theorem reverse_source (inn : A.Inner B)
    {x : ℝ≥0 → E} (hx : ∀ t, ‖x t‖ < A.r.δ) (T : ℝ≥0) (s : ℝ) :
    A.sys.forcing (A.reverse x hx T) (A.g ∘ A.reverse x hx T) s =
      Slow.forcing A.localGraph B (x ((T:ℝ)-s).toNNReal) := by
  let b := A.reverse x hx T s
  change A.sys.N b (A.g b) = _
  rw [inn.source b (hx _) _ ((A.props.small b).trans (A.r.radius_le A.small))]
  unfold b reverse Slow.forcing
  rw [A.perturb_pt]

theorem reverse_continuous (inn : A.Inner B)
    {x : ℝ≥0 → E} (hx : ∀ t, ‖x t‖ < A.r.δ) (cx : Continuous x) (T : ℝ≥0) :
    Continuous (A.sys.forcing (A.reverse x hx T) (A.g ∘ A.reverse x hx T)) := by
  have h := A.localGraph.lift_continuous cx hx
  have hf : Continuous (fun s => Slow.forcing A.localGraph B (x s)) :=
    (B.continuous.comp h).clm_apply h
  rw [show A.sys.forcing (A.reverse x hx T) (A.g ∘ A.reverse x hx T) = _ from
    funext (reverse_source inn hx T)]
  exact hf.comp (by fun_prop : Continuous (fun s : ℝ => ((T:ℝ)-s).toNNReal))

/-- Projected Duhamel on the infinite path implies the history system's
slow equation on each reversed interval, using collision conservation. -/
theorem Linear.reverse_slow (L : A.Linear q m M B D) (inn : A.Inner B)
    {x : ℝ≥0 → E} (hx : ∀ t, ‖x t‖ < A.r.δ) (cx : Continuous x)
    (eq : ∀ t : ℝ≥0, x t = D.S t (x 0) + ∫ s in Ioc (0:ℝ) t,
        D.S (t - s) (D.all (Slow.forcing A.localGraph B (x s.toNNReal)))) (T : ℝ≥0) :
    A.sys.Slow T (A.reverse x hx T)
      (A.sys.forcing (A.reverse x hx T) (A.g ∘ A.reverse x hx T)) := by
  refine L.slow_formula T x hx _ cx (reverse_continuous inn hx cx T).continuousOn ?_ ?_
  · intro s _
    exact A.sys.source _ _ ((A.props.small _).trans (A.r.radius_le A.small))
  · intro t _
    refine (eq t).trans (congrArg (D.S t (x 0) + ·) ?_)
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _
    dsimp only
    rw [reverse_source inn hx T, sub_sub_cancel, Slow.forcing, L.conservation]

theorem Linear.finite_rep (L : A.Linear q m M B D) (inn : A.Inner B)
    (hB : CollisionLaw q m B) (hM : equilibrium q m M)
    {x : ℝ≥0 → E} (hx : ∀ t, ‖x t‖ < A.r.δ) (cx : Continuous x)
    (eq : ∀ t : ℝ≥0, x t = D.S t (x 0) + ∫ s in Ioc (0:ℝ) t,
        D.S (t - s) (D.all (Slow.forcing A.localGraph B (x s.toNNReal))))
    (graph : ∀ t, F t = M + A.localGraph.lift (x t)) (T : ℝ≥0) :
    ∃ f, SegmentRep q F T f := by
  obtain ⟨p,hp,hc,he⟩ := A.find_history hx T (L.reverse_slow inn hx cx eq T)
  have hn : ContinuousOn (A.sys.forcing p.x p.z) (Icc (0:ℝ) T) := by
    apply (reverse_continuous inn hx cx T).continuousOn.congr
    intro s hs
    rw [reverse_source inn hx T]
    have hst := sub_nonneg.mpr hs.2
    have ht : ((T:ℝ)-s).toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ hs.1)
    rw [Slow.forcing, ← he _ ht, phasePath, Real.coe_toNNReal _ hst, sub_sub_cancel]
    exact inn.source _ (hc _ hs) _ (hp.bound _ hs)
  exact segment_of_forced hB hM _ (L.reconstruct inn hp hc hn)
    (fun t ht => by rw [he t ht, graph])

end Chart

/-! ## Nonnegative endpoints and translation symmetry -/
namespace Chart

variable (A : Chart E)

/-- Finite endpoint coverage, obtained in the paper from the boundary map
and positivity of the truncated initial states. There is no limiting graph
in the coverage hypothesis. -/
def Covers (M : Gas) : Prop :=
  ∀ b : Base A.r E, ‖b.val‖ < A.r.δ → ∀ T : ℝ, 0 ≤ T →
    ∃ p, A.sys.Segment T p ∧ p.x 0 = b ∧ nonnegative (M + A.perturb b (p.z 0))

theorem positive_of_covers (hc : A.Covers M) {x : E} (hx : ‖x‖ < A.r.δ) :
    nonnegative (M + A.localGraph.lift x) := by
  let b := A.pt x hx
  have he (T : ℝ) : ∃ p, A.sys.Segment (max T 0) p ∧ p.x 0 = b ∧
      nonnegative (M + A.perturb b (p.z 0)) := hc b hx _ (le_max_right _ _)
  choose p hp hb hn using he
  let v := fun T => M + A.perturb b ((p T).z 0)
  have hv : Tendsto v atTop (𝓝 (M + A.localGraph.lift x)) := by
    have lim := A.r.decay_tendsto.const_mul (4 * A.r.C * A.r.δ)
    rw [mul_zero] at lim
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    have h := A.props.comparison (le_max_right _ _) (hp T)
    rw [hb T, max_eq_left hT] at h
    dsimp only [v]
    rw [← A.perturb_pt hx, dist_add_left, perturb, perturb, dist_add_left]
    exact h
  exact (Lp.coeFn_nonneg _).mpr (ge_of_tendsto hv
    (Eventually.of_forall fun T => (Lp.coeFn_nonneg _).mp (hn T)))

/-- The action on the slow space. Commutation is required for the two
linear spectral projections and the full group. -/
structure Action (D : Slow.Projected σ Gas E) where
  U : Box → E →L[ℝ] E
  norm : ∀ a x, ‖U a x‖ = ‖x‖
  embed : ∀ a x, A.i (U a x) = shiftL a (A.i x)
  proj : ∀ a y, A.π (shiftL a y) = U a (A.π y)
  group : ∀ a u x, D.S u (U a x) = U a (D.S u x)
  all : ∀ a y, D.all (shiftL a y) = U a (D.all y)
  fast : ∀ a y, D.fast (shiftL a y) = U a (D.fast y)

namespace Action

variable {A} {D : Slow.Projected σ Gas E} (V : A.Action D)

def onBase (a : Box) (b : Base A.r E) : Base A.r E :=
  ⟨V.U a b.val, by
    rw [Metric.mem_closedBall,dist_zero_right,V.norm]
    simpa only [Metric.mem_closedBall,dist_zero_right] using b.property⟩

def onFast (a : Box) (w : ↥A.π.ker) : ↥A.π.ker :=
  ⟨shiftL a w.val, by
    change A.π (shiftL a w.val) = 0
    rw [V.proj, show A.π w.val = 0 from w.property, map_zero]⟩

/-- Translation laws on the same finite source windows as the splitting
lemma. Values of a prescribed source outside its window are immaterial.
The slow equation identifies the damping in the complementary problem. -/
structure Commutes : Prop where
  damping : ∀ a b, A.sys.θ (V.onBase a b) = A.sys.θ b
  source : ∀ a b z, ‖z‖ ≤ A.r.δ →
    A.sys.N (V.onBase a b) (V.onFast a z) = shiftL a (A.sys.N b z)
  slow : ∀ a {T : ℝ} {x} {n n' : ℝ → Gas}, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ) →
    (∀ s ∈ Icc 0 T, n' s = shiftL a (n s)) → A.sys.Slow T x n →
    A.sys.Slow T (V.onBase a ∘ x) n'
  fast : ∀ a {T : ℝ} {x} {n n' : ℝ → Gas} {z : ℝ → ↥A.π.ker}, 0 ≤ T → (∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ) →
    (∀ s ∈ Icc 0 T, n' s = shiftL a (n s)) → (∀ s ∈ Icc 0 T, ‖z s‖ ≤ A.r.δ) →
    A.sys.Slow T x n → A.sys.Fast T (A.sys.θ ∘ x) n z →
    A.sys.Fast T (A.sys.θ ∘ x) n' (V.onFast a ∘ z)

theorem system_symmetry (hc : V.Commutes) (a : Box) :
    A.sys.Symmetry (V.onBase a) (V.onFast a) := by
  intro T p hT hp
  have hn : ∀ s ∈ Icc 0 T, ‖A.sys.forcing p.x p.z s‖ ≤ A.r.ε * A.r.δ :=
    fun s hs => A.sys.source _ _ (hp.bound s hs)
  have he : ∀ s ∈ Icc 0 T, A.sys.forcing (V.onBase a ∘ p.x) (V.onFast a ∘ p.z) s =
      shiftL a (A.sys.forcing p.x p.z s) := fun s hs => hc.source a _ _ (hp.bound s hs)
  have hd : A.sys.θ ∘ (V.onBase a ∘ p.x) = A.sys.θ ∘ p.x := funext fun _ => hc.damping a _
  refine ⟨fun s hs => (shiftL_norm a (p.z s).val).trans_le (hp.bound s hs),
    hc.slow a hT hn he hp.slow, ?_⟩
  change A.sys.Fast T (A.sys.θ ∘ (V.onBase a ∘ p.x)) _ _
  rw [hd]
  exact hc.fast a hT hn he hp.bound hp.slow hp.fast

theorem graph_shift (hc : V.Commutes) (a : Box) {x : E} (hx : ‖x‖ < A.r.δ) :
    A.h (V.U a x) = shiftL a (A.h x) := by
  have hx' : ‖V.U a x‖ < A.r.δ := by rwa [V.norm]
  rw [A.h_eq hx', A.h_eq hx]
  exact congrArg Subtype.val (A.props.equivariant (V.system_symmetry hc a) (A.pt x hx))

/-- Translation on the concrete weighted spaces is a symmetry of the
nonlinear correction map by the fixed point property of the modified graph. -/
def symmetry (hc : V.Commutes) (hB : CollisionLaw q m B) (a : Box) :
    Slow.Symmetry A.localGraph B D.split where
  slow := V.U a
  full := shiftL a
  src := shiftL a
  slow_norm := V.norm a
  full_norm := shiftL_norm a
  lift := by
    intro x hx
    rw [A.lift_eq, A.lift_eq, V.embed, V.graph_shift hc a hx, map_add]
  bilinear := collision_shift hB a
  forward := by
    intro u y
    change D.S u (D.fast (shiftL a y)) = V.U a (D.S u (D.fast y))
    rw [V.fast, V.group]
  backward := by
    intro u y
    change D.S u (D.all (shiftL a y) - D.fast (shiftL a y)) =
      V.U a (D.S u (D.all y - D.fast y))
    rw [V.all, V.fast, ← map_sub, V.group]

theorem planar_of_mode (hc : V.Commutes) (hB : CollisionLaw q m B) (hM : equilibrium q m M)
    {φ : E} (hφ : ∀ a : Box, a 0 = 0 → shift a (A.i φ) = A.i φ)
    {a ε : ℝ} {x : ℝ≥0 → E}
    (h : Slow.GraphTrajectory A.localGraph B D.split D.S M (fun t => D.S t φ) a ε x F) :
    planar F := by
  intro b hb t
  have hfix : V.U b φ = φ := by
    have e := V.embed b φ
    rw [shiftL_apply, hφ b hb] at e
    simpa only [A.left] using congrArg A.π e
  have hfree (u : ℝ≥0) : V.U b (D.S u φ) = D.S u φ := by rw [← V.group, hfix]
  exact (h.transverse (V.symmetry hc hB b) (equilibrium_shift hM b) hfree t).2

end Action
end Chart

/-! ## The nonlinear solution in Gas -/

theorem Decays.relaxation {S : Set Gas} (h : Decays q σ M S F) : relaxes F M := by
  obtain ⟨_,C,_,hC,he⟩ := h.bounds
  exact ⟨σ,h.rate_pos,C,hC.le,fun t => by
    rw [dist_eq_norm_sub, ← neg_mul]
    exact (he t).2⟩

theorem Decays.excludes_faster {S : Set Gas} (h : Decays q σ M S F) {τ : ℝ}
    (hτ : σ < τ) : ¬ tracks τ F (fun _ => M) := by
  obtain ⟨c,_,hc,_,hb⟩ := h.bounds
  rintro ⟨C,hC,h⟩
  let t : ℝ≥0 := ⟨C/c/(τ-σ), div_nonneg (div_nonneg hC hc.le) (sub_pos.mpr hτ).le⟩
  have ht : (τ-σ)*(t:ℝ) = C/c := mul_div_cancel₀ _ (sub_pos.mpr hτ).ne'
  have e := h t
  rw [dist_eq_norm_sub] at e
  have he := (mul_le_mul_of_nonneg_left (hb t).1 (Real.exp_pos (τ*t)).le).trans e
  rw [mul_left_comm, ← Real.exp_add, ← add_mul, ← sub_eq_add_neg, ht] at he
  have hlt := (lt_add_one (C/c)).trans_le (Real.add_one_le_exp _)
  exact (not_lt_of_ge he) ((div_lt_iff₀' hc).mp hlt)

namespace Chart
variable {A : Chart E} {D : Slow.Projected σ Gas E}

/-- Explicit orbit data required at one slow cutoff. The modified solver supplies
the cutoff and source identities, translation laws and positive finite
endpoint coverage. The two transport inputs have prescribed sources. -/
structure Inputs (A : Chart E) (q : ℝ) (m : Maxwell) (M : Gas) (B : Quadratic)
    (D : Slow.Projected σ Gas E) where
  collision : CollisionLaw q m B
  inner : A.Inner B
  linear : A.Linear q m M B D
  action : A.Action D
  commutes : action.Commutes
  covers : A.Covers M

/-- Transfer the contraction solution to the kinetic equation. -/
theorem Inputs.realize (I : A.Inputs q m M B D) (hM : equilibrium q m M)
    {φ : E} (hφ : ∀ a : Box, a 0 = 0 → shift a (A.i φ) = A.i φ)
    {a ε : ℝ} {x : ℝ≥0 → E}
    (h : Slow.GraphTrajectory A.localGraph B D.split D.S M (fun t => D.S t φ) a ε x F)
    (eq : ∀ t : ℝ≥0, x t = D.S t (x 0) + ∫ s in Ioc (0:ℝ) t,
      D.S (t - s) (D.all (Slow.forcing A.localGraph B (x s.toNNReal))))
    (close : ∀ t, ‖F t - M‖ < ‖M‖) :
    Decays q σ M (graphSet M A.i A.h A.r.δ) F := by
  refine ⟨D.pos, ?_, ?_, I.action.planar_of_mode I.commutes I.collision hM hφ h,
    ?_, ?_, h.decay⟩
  · apply solution_of_segments _ h.full_cont
    · intro n
      exact I.linear.finite_rep I.inner I.collision hM h.chart h.slow_cont eq h.graph n
    · intro t
      rw [h.graph]
      exact A.positive_of_covers I.covers (h.chart t)
  · intro t
    rw [h.graph]
    exact A.graph_mem M (h.chart t)
  · intro t e
    have hh := close t
    rw [e, zero_sub, norm_neg] at hh
    exact lt_irrefl _ hh
  · intro t e
    obtain ⟨c,_,hc,_,hb⟩ := h.decay
    have hh := (hb t).1
    rw [e, sub_self, norm_zero] at hh
    exact (mul_pos hc (Slow.weight_pos _ _)).not_ge hh

/-- Arbitrarily small genuine, planar, nonstationary solutions on the
specified gas graph. The first-order profile is retained in the projection. -/
theorem Inputs.from_mode [CompleteSpace E] (I : A.Inputs q m M B D)
    (hM : equilibrium q m M) (φ : E)
    (hφ : ∀ a : Box, a 0 = 0 → shift a (A.i φ) = A.i φ)
    {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ t : ℝ≥0, a * Slow.weight σ t ≤ ‖D.S t φ‖)
    (hhi : ∀ t : ℝ≥0, ‖D.S t φ‖ ≤ b * Slow.weight σ t) {η : ℝ} (hη : 0 < η) :
    ∃ ε ∈ Ioo (0:ℝ) η, ∃ F : Orbit, Decays q σ M (graphSet M A.i A.h A.r.δ) F ∧
      (∀ t, ‖F t - M‖ < η) ∧
      (∀ t : ℝ≥0, ‖A.π (F t - M) - ε • D.S t φ‖ ≤ ε * (a/2) * Slow.weight σ t) ∧
      Tendsto (fun t : ℝ≥0 => (Slow.weight σ t)⁻¹ • (A.π (F t - M) - ε • D.S t φ))
        atTop (𝓝 0) := by
  have hb : 0 ≤ b := by simpa [Slow.weight] using (norm_nonneg _).trans (hhi 0)
  let K := (A.localGraph.lip : ℝ) * (b + a/2)
  have hk : 0 ≤ K := mul_nonneg A.localGraph.lip.coe_nonneg (by positivity)
  have hm := norm_pos_iff.mpr (equilibrium_ne_zero hM)
  obtain ⟨u,hu,hub⟩ := exists_pos_mul_lt (lt_min hη hm) K
  obtain ⟨ε,hε,x,F,h,eq,lim⟩ :=
    Slow.Projected.exists_graph A.localGraph B D M φ ha hlo hhi (lt_min hη hu)
  have hp := hε.1
  have he : K*ε < min η ‖M‖ :=
    (mul_le_mul_of_nonneg_left (hε.2.le.trans (min_le_right _ _)) hk).trans_lt hub
  have bound (t : ℝ≥0) : ‖F t - M‖ < min η ‖M‖ := by
    have hv := norm_sub_norm_le (x t) (ε • D.S t φ)
    rw [norm_smul, Real.norm_of_nonneg hp.le] at hv
    have hx : ‖x t‖ ≤ (b + a/2) * ε * Slow.weight σ t := by
      refine (sub_le_iff_le_add.mp (hv.trans (h.correction t))).trans ?_
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hhi t) hp.le)).trans_eq (by ring)
    rw [h.graph,add_sub_cancel_left]
    refine (A.localGraph.upper (h.chart t)).trans_lt ?_
    calc
      _ ≤ (A.localGraph.lip:ℝ) * ((b+a/2) * ε * Slow.weight σ t) :=
        mul_le_mul_of_nonneg_left hx A.localGraph.lip.coe_nonneg
      _ = K * ε * Slow.weight σ t := by unfold K; ring
      _ ≤ K * ε := mul_le_of_le_one_right (mul_nonneg hk hp.le) (Slow.weight_le_one D.pos.le t)
      _ < _ := he
  refine ⟨ε,⟨hp,hε.2.trans_le (min_le_left _ _)⟩,F,
    I.realize hM hφ h eq (fun t => (lt_min_iff.mp (bound t)).2),
    fun t => (lt_min_iff.mp (bound t)).1, ?_, ?_⟩
  · intro t
    rw [show A.π (F t - M) = x t from h.projection t]
    exact h.correction t
  refine lim.congr (fun t => ?_)
  rw [show A.π (F t - M) = x t from h.projection t]

end Chart

/-! ## The hard sphere Fourier eigenvalue problem -/

open scoped RealInnerProductSpace

namespace Modes

theorem eigenvalue_iff (m : Maxwell) (c : ℂ) :
    Eigenvalue m c ↔ ∃ k, HasMode m (frequencyVector k) c := by
  classical
  constructor
  · rintro ⟨w, hw, ⟨k,hk⟩, _⟩
    exact ⟨k,w k,(hw k).1,hk,(hw k).2⟩
  · rintro ⟨k,ψ,hψ,hne,he⟩
    let w : Wave → Profile := fun l => if l = k then ψ else 0
    refine ⟨w,?_,⟨k, by simpa [w] using hne⟩,?_⟩
    · intro l
      by_cases h : l = k
      · subst l; simpa [w] using And.intro hψ he
      · have hzero : energy m 0 = 0 := by funext v; simp [energy]
        simp [w,h,Domain,hzero,Equation,generator,linear,collision,gain,collisionRate]
        exact measurable_const
    · apply summable_of_ne_finset_zero (s := {k})
      intro l hl
      have h : l ≠ k := by simpa using hl
      simp [w,h,energy]

theorem frequency_norm (k : Wave) :
    ‖frequencyVector k‖ = Slow.Spectral.frequency (2 * Real.pi) k := by
  rw [EuclideanSpace.norm_eq]
  simp only [frequencyVector, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Finset.mul_sum, Fin.sum_univ_three, Slow.Spectral.frequency]
  rw [← mul_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem frequency_size (k : Wave) : ‖frequencyVector k‖ = FiniteModes.size k := by
  rw [frequency_norm, Slow.Spectral.frequency, FiniteModes.size, Fin.sum_univ_three]

theorem first_norm : ‖frequencyVector first‖ = 2*Real.pi := by
  rw [frequency_norm, Slow.Spectral.planar_frequency]

def axis (r : ℝ) : Velocity := WithLp.toLp 2 ![r,0,0]

theorem maxwell_scale (m : Maxwell) (v : Velocity) :
    m.value v = m.mass * (unitMass m).value v := by
  unfold Maxwell.value unitMass
  dsimp only
  ring

theorem scale_domain (m : Maxwell) (ψ : Profile) : Domain m ψ ↔ Domain (unitMass m) ψ := by
  have h : energy m ψ = fun v => m.mass⁻¹ * energy (unitMass m) ψ v := by
    funext v
    unfold energy
    rw [maxwell_scale,show (unitMass m).mean = m.mean from rfl]
    ring
  unfold Domain
  rw [h]
  refine and_congr_right (fun _ => ⟨fun hi => ?_, fun hi => hi.const_mul _⟩)
  simpa only [← mul_assoc, mul_inv_cancel₀ m.mass_pos.ne', one_mul] using hi.const_mul m.mass

theorem collision_scale (m : Maxwell) (ψ : Velocity → ℝ) (v : Velocity) :
    collision m.value ψ v = m.mass * collision (unitMass m).value ψ v := by
  have hm : m.value = fun v => m.mass * (unitMass m).value v := funext (maxwell_scale m)
  have hr : collisionRate m.value v = m.mass * collisionRate (unitMass m).value v := by
    unfold collisionRate
    rw [hm, ← integral_const_mul]
    congr 1
    funext w
    ring
  have hg : gain m.value ψ v = m.mass * gain (unitMass m).value ψ v := by
    unfold gain
    rw [hm, mul_left_comm m.mass, ← integral_const_mul m.mass]
    congr 2
    funext w
    rw [← integral_const_mul]
    congr 1
    funext ω
    dsimp only
    ring
  unfold collision
  rw [hr,hg,maxwell_scale]
  ring

theorem generator_scale (m : Maxwell) (k : Velocity) (ψ : Profile) (v : Velocity) :
    generator m k ψ v = (m.mass:ℂ) * generator (unitMass m) (m.mass⁻¹ • k) ψ v := by
  have hn : (m.mass : ℂ) ≠ 0 := by exact_mod_cast m.mass_pos.ne'
  unfold generator linear
  rw [collision_scale m, collision_scale m, real_inner_smul_left]
  push_cast
  field_simp

theorem mode_scale (m : Maxwell) (k : Velocity) (c : ℂ) :
    HasMode m k c ↔ HasMode (unitMass m) (m.mass⁻¹ • k) (c / m.mass) := by
  have hn : (m.mass : ℂ) ≠ 0 := by exact_mod_cast m.mass_pos.ne'
  have eq (ψ : Profile) :
      Equation m k c ψ ↔ Equation (unitMass m) (m.mass⁻¹ • k) (c/m.mass) ψ := by
    unfold Equation
    apply eventually_congr
    exact Eventually.of_forall fun v => by
      rw [generator_scale, div_mul_eq_mul_div, eq_div_iff hn, mul_comm (m.mass:ℂ)]
  simp only [HasMode, Mode, eq, scale_domain m]

/-! ## Normalized spectral inputs -/

open Asymptotics

def gaussianNorm (m : Maxwell) (ψ : Profile) : ℝ :=
  Real.sqrt (∫ v, ‖ψ v‖^2 / m.value v)

def dissipationNorm (m : Maxwell) (ψ : Profile) : ℝ :=
  Real.sqrt (∫ v, collisionRate m.value v * ‖ψ v‖^2 / m.value v)

/-- Normalized spectrum with just the conserved point removed. No zero
or imaginary eigenvalues at nonzero wave number have been discarded. -/
def normalized (m : Maxwell) (r R : ℝ) : Prop :=
  ∃ c : ℂ, HasMode (centered m) (axis r) c ∧ (r ≠ 0 ∨ c ≠ 0) ∧ R = -c.re

/-- The coercivity estimates in (lower), and the local
five-branch input. At fixed temperature all are for the centered unit gas.
The expansion has no positivity or ordering requirement on its coefficients. -/
structure LocalSpectrum (m : Maxwell) where
  C : ℝ
  d : ℝ
  δ : ℝ
  Cpos : 0 < C
  dpos : 0 < d
  δpos : 0 < δ
  lower : ∀ r : ℝ, 0 ≤ r → ∀ c, HasMode (centered m) (axis r) c →
    Slow.Spectral.Coercive C C d (‖c‖ + r) (-c.re)
  branch : Fin 5 → ℝ → ℂ
  coeff : Fin 5 → ℝ
  expansion : ∀ j, (fun r : ℝ => -(branch j r).re - coeff j * r^2)
    =O[𝓝[>] 0] (fun r => r^3)
  realize : ∀ j r, 0 < r → r ≤ δ → HasMode (centered m) (axis r) (branch j r)
  isolate : ∀ r : ℝ, 0 ≤ r → ∀ c, HasMode (centered m) (axis r) c → ‖c‖ + r ≤ δ →
    (r = 0 ∧ c = 0) ∨ (0 < r ∧ ∃ j, c = branch j r)

theorem normalized_rates (H : LocalSpectrum m) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ γs : ℝ,
      0 < γs ∧ c₀ / ρ ≤ γs ∧ γs < Cstar / ρ ∧
      normalized m (2*Real.pi / ρ) (γs / ρ) ∧
      (∀ k R, normalized m (‖frequencyVector k‖ / ρ) (R / ρ) → γs ≤ R) ∧
      (∀ k R, normalized m (‖frequencyVector k‖ / ρ) (R / ρ) →
        ‖frequencyVector k‖ ≠ 2*Real.pi → Cstar / ρ ≤ R) := by
  simp_rw [frequency_norm]
  refine Slow.Spectral.slowest_of_asymptotic (normalized m) (fun j r => -(H.branch j r).re)
    H.coeff H.δpos H.Cpos H.Cpos.le H.dpos H.expansion ?_ ?_
  · intro j r hr hδ
    exact ⟨H.branch j r,H.realize j r hr hδ,Or.inl hr.ne',rfl⟩
  · rintro r Q hr ⟨c,hc,hne,rfl⟩
    refine ⟨‖c‖ + r, le_add_of_nonneg_left (norm_nonneg _), H.lower r hr c hc, ?_⟩
    intro hs
    rcases H.isolate r hr c hc hs with ⟨rfl,rfl⟩ | ⟨h,j,rfl⟩
    · simp at hne
    · exact ⟨h,j,rfl⟩

/-! ## Orthogonal changes of variables and Galilean transformations -/

abbrev Rotation := Velocity ≃ₗᵢ[ℝ] Velocity

def rotate (R : Rotation) : Direction ≃ₜ Direction where
  toFun ω := ⟨R ω.val, by simp⟩
  invFun ω := ⟨R.symm ω.val, by simp⟩
  left_inv ω := Subtype.ext (R.symm_apply_apply ω.val)
  right_inv ω := Subtype.ext (R.apply_symm_apply ω.val)
  continuous_toFun := (R.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtypeVal).subtype_mk _

open scoped Pointwise in
theorem cone_preimage (R : Rotation) (s : Set Direction) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (rotate R ⁻¹' s)) =
      R ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext v
  constructor
  · rintro ⟨a,ha,_,⟨ω,hω,rfl⟩,rfl⟩
    exact ⟨a,ha,_,⟨rotate R ω,hω,rfl⟩,(map_smul R a ω.val).symm⟩
  · rintro ⟨a,ha,_,⟨ω,hω,rfl⟩,he⟩
    refine ⟨a,ha,_,⟨(rotate R).symm ω,?_,rfl⟩,?_⟩
    · exact show rotate R ((rotate R).symm ω) ∈ s by simpa
    · apply R.injective
      rw [map_smul]
      change a • R (R.symm ω.val) = R v
      rw [R.apply_symm_apply]
      exact he

/-- Invariance of the very measure used in gain, including normalization. -/
theorem rotate_preserves (R : Rotation) :
    MeasurePreserving (rotate R) uniformSphere uniformSphere := by
  let μ := (volume : Measure Velocity)
  have h : MeasurePreserving (rotate R) μ.toSphere μ.toSphere := by
    refine ⟨(rotate R).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (rotate R).measurable hs,
      μ.toSphere_apply' ((rotate R).measurable hs), μ.toSphere_apply' hs,
      cone_preimage, ← (show MeasurableEmbedding R from R.toHomeomorph.measurableEmbedding).map_apply μ,
      show Measure.map R μ = μ from R.measurePreserving.map_eq]
  refine ⟨h.measurable, ?_⟩
  unfold uniformSphere
  rw [Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

def frameMap (R : Rotation) (b : Velocity) : Velocity ≃ₜ Velocity :=
  R.toHomeomorph.trans (Homeomorph.addRight b)

theorem frame_preserves (R : Rotation) (b : Velocity) :
    MeasurePreserving (frameMap R b) volume volume :=
  (measurePreserving_add_right volume b).comp R.measurePreserving

theorem frame_dist (R : Rotation) (b v w : Velocity) :
    ‖frameMap R b v - frameMap R b w‖ = ‖v-w‖ := by
  change ‖(R v + b) - (R w + b)‖ = _
  rw [add_sub_add_right_eq_sub, ← map_sub, R.norm_map]

theorem frame_center (R : Rotation) (b v w : Velocity) :
    (1/2:ℝ) • (frameMap R b v + frameMap R b w) = frameMap R b ((1/2:ℝ) • (v+w)) := by
  change (1/2:ℝ) • ((R v + b) + (R w + b)) = R ((1/2:ℝ) • (v+w)) + b
  rw [map_smul,map_add]
  module

theorem frame_add (R : Rotation) (b x : Velocity) (r : ℝ) (ω : Direction) :
    frameMap R b x + r • (rotate R ω).val = frameMap R b (x + r • ω.val) := by
  change R x + b + r • R ω.val = R (x + r • ω.val) + b
  rw [map_add,map_smul]
  abel

theorem frame_sub (R : Rotation) (b x : Velocity) (r : ℝ) (ω : Direction) :
    frameMap R b x - r • (rotate R ω).val = frameMap R b (x - r • ω.val) := by
  change R x + b - r • R ω.val = R (x - r • ω.val) + b
  rw [map_sub,map_smul]
  abel

theorem rate_change (R : Rotation) (b : Velocity) (g : Velocity → ℝ) (v : Velocity) :
    collisionRate (g ∘ frameMap R b) v = collisionRate g (frameMap R b v) := by
  unfold collisionRate
  conv_rhs => rw [← (frame_preserves R b).integral_comp (frameMap R b).measurableEmbedding]
  simp only [frame_dist,Function.comp_apply]

theorem gain_change (R : Rotation) (b : Velocity) (g h : Velocity → ℝ) (v : Velocity) :
    gain (g ∘ frameMap R b) (h ∘ frameMap R b) v = gain g h (frameMap R b v) := by
  unfold gain
  congr 1
  conv_rhs => rw [← (frame_preserves R b).integral_comp (frameMap R b).measurableEmbedding]
  congr 1
  funext w
  conv_rhs => rw [← (rotate_preserves R).integral_comp (rotate R).measurableEmbedding]
  simp only [frame_dist,frame_center,frame_add,frame_sub,Function.comp_apply]

theorem collision_change (R : Rotation) (b : Velocity) (g h : Velocity → ℝ) (v : Velocity) :
    collision (g ∘ frameMap R b) (h ∘ frameMap R b) v = collision g h (frameMap R b v) := by
  simp only [collision,gain_change,rate_change,Function.comp_apply]

/-- Frame covariance at mass one. Rotation acts on space and velocity.
Changing the mean shifts a frequency by a purely imaginary constant. -/
def Frame (m : Maxwell) : Prop :=
  ∀ k : Velocity, ∀ c : ℂ, HasMode (unitMass m) k c ↔
    HasMode (centered m) (axis ‖k‖) (c + Complex.I * (⟪k,m.mean⟫ : ℝ))

theorem value_frame (R : Rotation) (m : Maxwell) :
    (centered m).value = (unitMass m).value ∘ frameMap R m.mean := by
  funext v
  have h : frameMap R m.mean v - (unitMass m).mean = R v := add_sub_cancel_right _ _
  unfold Maxwell.value
  simp only [Function.comp_apply,h,R.norm_map,show (centered m).mean = 0 from rfl,sub_zero]
  rfl

theorem ae_frame (R : Rotation) (b : Velocity) (P : Velocity → Prop) :
    (∀ᵐ v, P v) ↔ ∀ᵐ v, P (frameMap R b v) := by
  rw [ae_iff,ae_iff]
  have h := (frameMap R b).measurableEmbedding.map_apply volume {v | ¬ P v}
  rw [(frame_preserves R b).map_eq] at h
  exact iff_of_eq (congrArg (· = 0) h)

theorem domain_frame (R : Rotation) (m : Maxwell) (ψ : Profile) :
    Domain (unitMass m) ψ ↔ Domain (centered m) (ψ ∘ frameMap R m.mean) := by
  have e : energy (centered m) (ψ ∘ frameMap R m.mean) =
      energy (unitMass m) ψ ∘ frameMap R m.mean := by
    funext v
    have h : frameMap R m.mean v - (unitMass m).mean = R v := add_sub_cancel_right _ _
    simp only [Function.comp_apply,energy,value_frame R m,h,R.norm_map,
      show (centered m).mean = 0 from rfl,sub_zero]
  unfold Domain
  rw [e,(frame_preserves R m.mean).integrable_comp_emb (frameMap R m.mean).measurableEmbedding]
  refine and_congr_left (fun _ => ⟨fun h => h.comp (frameMap R m.mean).measurable, ?_⟩)
  intro h
  simpa [Function.comp_def] using h.comp (frameMap R m.mean).symm.measurable

theorem linear_frame (R : Rotation) (m : Maxwell) (ψ : Profile) (v : Velocity) :
    linear (centered m) (ψ ∘ frameMap R m.mean) v =
      linear (unitMass m) ψ (frameMap R m.mean v) := by
  unfold linear
  rw [value_frame R m, ← collision_change R m.mean _ (fun u => (ψ u).re),
    ← collision_change R m.mean _ (fun u => (ψ u).im)]
  rfl

theorem mode_frame (R : Rotation) (m : Maxwell) {k k' : Velocity} (hk : R k' = k)
    (c : ℂ) (ψ : Profile) :
    Mode (unitMass m) k c ψ ↔ Mode (centered m) k'
      (c + Complex.I * (⟪k,m.mean⟫ : ℝ)) (ψ ∘ frameMap R m.mean) := by
  have hinner (v) : ⟪k, frameMap R m.mean v⟫ = ⟪k',v⟫ + ⟪k,m.mean⟫ := by
    change ⟪k, R v + m.mean⟫ = _
    rw [inner_add_right, ← hk, R.inner_map_map]
  unfold Mode Equation
  rw [domain_frame R m, ae_frame R m.mean (fun v => ψ v = 0),
    ae_frame R m.mean (fun v => generator (unitMass m) k ψ v = c * ψ v)]
  refine and_congr_right (fun _ => and_congr_right (fun _ => eventually_congr ?_))
  refine Eventually.of_forall fun v => ?_
  unfold generator
  rw [hinner, linear_frame,Complex.ofReal_add, Function.comp_apply]
  conv_lhs => rw [← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  refine iff_of_eq (congrArg (fun v : ℂ => v = 0) ?_)
  ring

/-- The change of frame follows from the hard sphere formula. A reflection
suffices to carry the chosen axis to the requested frequency. -/
theorem frame (m : Maxwell) : Frame m := by
  intro k c
  have hn : ‖axis ‖k‖‖ = ‖k‖ := by
    rw [EuclideanSpace.norm_eq]
    simp [axis,Fin.sum_univ_three,Real.sqrt_sq (norm_nonneg _)]
  let R := (ℝ ∙ (axis ‖k‖ - k))ᗮ.reflection
  have hk : R (axis ‖k‖) = k := Submodule.reflection_sub hn
  constructor
  · rintro ⟨ψ,hψ⟩
    exact ⟨_, (mode_frame R m hk c ψ).mp hψ⟩
  · rintro ⟨ψ,hψ⟩
    refine ⟨ψ ∘ (frameMap R m.mean).symm, (mode_frame R m hk c _).mpr ?_⟩
    simpa [Function.comp_def] using hψ

def offset (m : Maxwell) (k : Velocity) : ℂ :=
  Complex.I * (⟪m.mass⁻¹ • k,m.mean⟫ : ℝ)

theorem offset_re (m : Maxwell) (k : Velocity) : (offset m k).re = 0 := by
  simp [offset]

theorem mode_normalized (hframe : Frame m) (k : Velocity) (c : ℂ) :
    HasMode m k c ↔ HasMode (centered m) (axis (‖k‖ / m.mass)) (c / m.mass + offset m k) := by
  rw [mode_scale, hframe, norm_smul, Real.norm_of_nonneg (inv_pos.mpr m.mass_pos).le,
    inv_mul_eq_div]
  rfl

theorem spectral_member (hframe : Frame m) {k : Wave} {c : ℂ} (hc : c ≠ 0)
    (hm : HasMode m (frequencyVector k) c) :
    normalized m (‖frequencyVector k‖ / m.mass) (-c.re / m.mass) := by
  let v := frequencyVector k
  refine ⟨c / m.mass + offset m v, (mode_normalized hframe _ _).mp hm, ?_, ?_⟩
  · by_cases hv : v = 0
    · right
      simp [hv,offset,div_ne_zero hc (by exact_mod_cast m.mass_pos.ne' : (m.mass:ℂ) ≠ 0)]
    · exact Or.inl (div_ne_zero (norm_ne_zero_iff.mpr hv) m.mass_pos.ne')
  · rw [Complex.add_re,offset_re,add_zero, Complex.div_ofReal_re, neg_div]

/-- Recover a physical, complex planar eigenvalue from a normalized rate. -/
theorem first_realized (hframe : Frame m)
    (h : normalized m (2 * Real.pi / m.mass) (σ / m.mass)) :
    ∃ c : ℂ, HasMode m (frequencyVector first) c ∧ -c.re = σ := by
  obtain ⟨z,hz,_,he⟩ := h
  let v := frequencyVector first
  have hp := m.mass_pos
  have hn : (m.mass:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨(z - offset m v) * (m.mass:ℂ), ?_, ?_⟩
  · rw [mode_normalized hframe, mul_div_cancel_right₀ _ hn,
      show frequencyVector first = v from rfl, sub_add_cancel]
    exact (show ‖v‖ = 2 * Real.pi from first_norm) ▸ hz
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.sub_re,offset_re,sub_zero]
    linear_combination -((div_eq_iff hp.ne').mp he)

theorem centered_eq {m₀ : Maxwell} (ht : m.temperature = m₀.temperature) :
    centered m = centered m₀ := by
  cases m
  cases m₀
  simp only at ht
  subst_vars
  rfl

/-- The constants are chosen before the mass and the bulk velocity. -/
theorem large_mass {m₀ : Maxwell} (H : LocalSpectrum m₀) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ m : Maxwell, m.temperature = m₀.temperature → ρ₀ ≤ m.mass →
      ∃ σ, c₀ / m.mass ≤ σ ∧ σ < Cstar / m.mass ∧ Slowest m σ Cstar := by
  obtain ⟨ρ₀,c₀,Cstar,hρ,hc,hC,rates⟩ := normalized_rates H
  refine ⟨ρ₀,c₀,Cstar,hρ,hc,hC,?_⟩
  intro m ht hm
  have hfr := frame m
  obtain ⟨σ,hσ,hlo,hhi,hex,hle,hout⟩ := rates m.mass hm
  have hn : normalized m = normalized m₀ := by unfold normalized; rw [centered_eq ht]
  rw [← hn] at hex hle hout
  obtain ⟨c,⟨ψ,hψ⟩,he⟩ := first_realized hfr hex
  have hc' : c ≠ 0 := by
    intro h
    rw [h, Complex.zero_re, neg_zero] at he
    exact hσ.ne he
  refine ⟨σ,hlo,hhi,hσ,⟨c,ψ,hψ,he,hc'⟩,?_,?_⟩
  · intro w hw hw'
    obtain ⟨k,hk⟩ := (eigenvalue_iff m w).mp hw
    exact hle k _ (spectral_member hfr hw' hk)
  · intro k w hw hw' hne
    exact hout k _ (spectral_member hfr hw' hw) hne

theorem Slowest.eigenvalue {Cstar : ℝ} (h : Slowest m σ Cstar) :
    ∃ c, Eigenvalue m c ∧ c ≠ 0 ∧ c.re = -σ ∧
      ∀ z, Eigenvalue m z → z ≠ 0 → z.re ≤ c.re := by
  obtain ⟨c,ψ,hψ,he,hc⟩ := h.attained
  refine ⟨c,(eigenvalue_iff _ _).mpr ⟨first,ψ,hψ⟩,hc,by linarith,?_⟩
  intro z hz hn
  linarith [h.global z hz hn]

/-- Theorem 2.1 requires the cutoff to avoid the real parts of the spectrum. -/
def Admissible (m : Maxwell) (bar γ : ℝ) : Prop :=
  0 < γ ∧ γ < bar ∧ ∀ c, Eigenvalue m c → -c.re ≠ γ

theorem exists_cutoff (m : Maxwell) {β Cstar : ℝ} (hβ : 0 < β) (hC : 0 < Cstar)
    (hm : max 1 (Cstar/β) < m.mass)
    (fin : {r : ℝ | r < β*m.mass ∧ ∃ c, Eigenvalue m c ∧ -c.re = r}.Finite) :
    ∃ γ, Cstar/m.mass ≤ γ ∧ Admissible m (β*m.mass) γ := by
  have hρ := m.mass_pos
  have hh : Cstar/m.mass < β*m.mass := by
    rw [div_lt_iff₀ hρ]
    exact ((div_lt_iff₀' hβ).mp ((max_lt_iff.mp hm).2)).trans_le
      (le_mul_of_one_le_right (mul_pos hβ hρ).le (max_lt_iff.mp hm).1.le)
  obtain ⟨γ,hγ,hn⟩ := (Set.Ioo_infinite hh).exists_notMem_finite fin
  refine ⟨γ,hγ.1.le,(div_pos hC hρ).trans hγ.1,hγ.2,?_⟩
  exact fun c hc he => hn ⟨hγ.2,c,hc,he⟩

/-- A temperature-dependent strip in which all nonzero modes are on the
five branches, hence only finitely many real parts can occur at fixed mass. -/
def LocalSpectrum.edge {m₀ : Maxwell} (H : LocalSpectrum m₀) : ℝ :=
  H.d / (H.C + 2 * H.C)^2 * (min H.δ 1)^2

theorem LocalSpectrum.edge_pos {m₀ : Maxwell} (H : LocalSpectrum m₀) : 0 < H.edge := by
  have h₁ := H.dpos
  have h₂ := H.Cpos
  have h₃ := H.δpos
  unfold edge
  positivity

theorem LocalSpectrum.finite_band {m₀ : Maxwell} (H : LocalSpectrum m₀)
    (ht : m.temperature = m₀.temperature) :
    {r : ℝ | r < H.edge*m.mass ∧ ∃ c, Eigenvalue m c ∧ -c.re = r}.Finite := by
  obtain ⟨K,hK⟩ := FiniteModes.modes (H.δ * m.mass)
  let rate : Wave × Fin 5 → ℝ :=
    fun kj => -(H.branch kj.2 (FiniteModes.size kj.1 / m.mass)).re * m.mass
  have hfin : (insert 0 (rate '' ((K:Set Wave) ×ˢ (univ:Set (Fin 5))))).Finite :=
    ((K.finite_toSet.prod finite_univ).image rate).insert 0
  refine hfin.subset ?_
  rintro _ ⟨h,c,hc,rfl⟩
  by_cases hz : c = 0
  · simp [hz]
  apply mem_insert_of_mem
  obtain ⟨k,hk⟩ := (eigenvalue_iff m c).mp hc
  obtain ⟨z,hz',hne,he⟩ := spectral_member (frame m) hz hk
  rw [centered_eq ht] at hz'
  let r := ‖frequencyVector k‖ / m.mass
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) m.mass_pos.le
  have he' : -z.re < H.edge := by rw [← he]; exact (div_lt_iff₀ m.mass_pos).mpr h
  have hnear : ‖z‖ + r < H.δ := by
    by_contra! hn
    have co := H.lower r hr z hz'
    exact he'.not_ge (Slow.Spectral.coercive_gap H.Cpos H.Cpos.le H.dpos co
      (lt_min H.δpos one_pos) (min_le_right _ _) ((min_le_left _ _).trans hn))
  have hfreq : ‖frequencyVector k‖ < H.δ*m.mass :=
    (div_lt_iff₀ m.mass_pos).mp ((le_add_of_nonneg_left (norm_nonneg z)).trans_lt hnear)
  rw [frequency_size] at hfreq
  rcases H.isolate r hr z hz' hnear.le with ⟨hr₀,hz₀⟩ | ⟨_,j,hj⟩
  · exact False.elim (hne.elim (fun h => h hr₀) (fun h => h hz₀))
  refine ⟨(k,j), ⟨hK k hfreq,mem_univ _⟩,?_⟩
  change -(H.branch j (FiniteModes.size k / m.mass)).re * m.mass = -c.re
  rw [← frequency_size,← hj]
  exact ((div_eq_iff m.mass_pos.ne').mp he).symm

theorem LocalSpectrum.cutoff {m₀ : Maxwell} (H : LocalSpectrum m₀)
    {β Cstar : ℝ} (hβ : 0 < β) (hC : 0 < Cstar)
    (ht : m.temperature = m₀.temperature)
    (hm : max 1 (Cstar / min β H.edge) < m.mass) :
    ∃ γ, Cstar/m.mass ≤ γ ∧ Admissible m (β*m.mass) γ := by
  have hup := mul_le_mul_of_nonneg_right (min_le_right β H.edge) m.mass_pos.le
  obtain ⟨γ,hγ,hp,hb,havoid⟩ := exists_cutoff m (lt_min hβ H.edge_pos) hC hm
    ((H.finite_band ht).subset (fun _ h => ⟨h.1.trans_le hup,h.2⟩))
  exact ⟨γ,hγ,hp,hb.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) m.mass_pos.le),
    havoid⟩

/-! ## A real wave from a complex eigenfunction -/

theorem phase_character (x : Box) : phase x = character (-first) x := by
  simp [phase,character,first,Fin.sum_univ_three]

theorem phase_add (x y : Box) : phase (x+y) = phase x * phase y := by
  simp [phase,AddCircle.toCircle_add]

theorem phase_transverse (a : Box) (ha : a 0 = 0) : phase a = 1 := by
  simp [phase,ha]

theorem phase_quarter : phase quarter = Complex.I := by
  change (AddCircle.toCircle ((↑(1/4:ℝ)) : AddCircle (1:ℝ)) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
    show (2*Real.pi/1)*(1/4) = Real.pi/2 by ring]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem phase_half : phase (quarter + quarter) = -1 := by
  rw [phase_add,phase_quarter,Complex.I_mul_I]

variable {i : E →L[ℝ] Gas} {T : ℂ →L[ℝ] E} {ψ : Profile}

theorem Displays.shifted (h : Displays q i T ψ) (a : Box) (z : ℂ) :
    shift a (i (T z)) = i (T (phase a * z)) := by
  apply density_ext q
  filter_upwards [density_shift q a (i (T z)),
    (origin_preserves a).quasiMeasurePreserving.ae (h z), h (phase a * z)] with p h₁ h₂ h₃
  rw [shiftL_apply] at h₁
  rw [h₁,h₂,h₃]
  simp only [origin,phase_add]
  congr 1
  ring

theorem Displays.planar (h : Displays q i T ψ) (z : ℂ) (a : Box) (ha : a 0 = 0) :
    shift a (i (T z)) = i (T z) := by
  rw [h.shifted,phase_transverse a ha,one_mul]

theorem Displays.injective (h : Displays q i T ψ) (hn : ¬ ∀ᵐ v, ψ v = 0) :
    Function.Injective T := by
  have ker (z : ℂ) (hz : T z = 0) : z = 0 := by
    by_contra he
    have him : i (T (Complex.I * z)) = 0 := by
      rw [← phase_quarter, ← h.shifted, hz, map_zero, map_zero]
    have hzero : ∀ᵐ p : Phase, ψ p.2 = 0 := by
      filter_upwards [h z,h (Complex.I * z)] with p hre hi
      rw [hz,map_zero] at hre
      rw [him, mul_assoc Complex.I, mul_assoc Complex.I, Complex.I_mul_re] at hi
      have hp : z * phase p.1 * ψ p.2 = 0 := by
        apply Complex.ext
        · simpa [density] using hre.symm
        · exact neg_eq_zero.mp (hi.symm.trans (by simp [density]))
      exact (mul_eq_zero.mp hp).resolve_left
        (mul_ne_zero he (Circle.coe_ne_zero _))
    obtain ⟨_,hx⟩ := (Measure.ae_ae_of_ae_prod hzero).exists
    exact hn hx
  intro x y hxy
  exact sub_eq_zero.mp (ker _ (by rw [map_sub,hxy,sub_self]))

/-- The only spectral selection input at the first wave number. The
real and imaginary parts lie in the slow subspace above the cutoff and
the group acts on them by complex multiplication. -/
def Selects (q : ℝ) (m : Maxwell) (γ : ℝ) (i : E →L[ℝ] Gas)
    (S : ℝ → E →L[ℝ] E) : Prop :=
  ∀ (c : ℂ) (ψ : Profile), Mode m (frequencyVector first) c ψ → -γ < c.re →
    ∃ T : ℂ →L[ℝ] E, Displays q i T ψ ∧
      ∀ (t : ℝ) (z : ℂ), S t (T z) = T (Complex.exp (c * (t:ℂ)) * z)

/-- A real profile in the slow space, with a lower bound uniform in phase. -/
theorem real_mode [FiniteDimensional ℝ E] {S : ℝ → E →L[ℝ] E}
    {Cstar γ : ℝ} (hs : Slowest m σ Cstar) (hcut : σ < γ)
    (sel : Selects q m γ i S) :
    ∃ φ : E, φ ≠ 0 ∧
      (∀ a : Box, a 0 = 0 → shift a (i φ) = i φ) ∧
      shift (quarter + quarter) (i φ) = -(i φ) ∧
      ∃ a b : ℝ, 0 < a ∧
        (∀ t : ℝ≥0, a * Slow.weight σ t ≤ ‖S t φ‖) ∧
        (∀ t : ℝ≥0, ‖S t φ‖ ≤ b * Slow.weight σ t) := by
  obtain ⟨c,f,hf,he,_⟩ := hs.attained
  obtain ⟨J,hJ,act⟩ := sel c f hf (by linarith)
  have hin := hJ.injective hf.2.1
  obtain ⟨D,hD⟩ := SlowInjective.recover J hin
  have hexp (t : ℝ≥0) : ‖Complex.exp (c * (t:ℝ))‖ = Slow.weight σ t := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, show c.re = -σ by linarith]
    rfl
  refine ⟨J 1, fun hz => one_ne_zero (hin (hz.trans (map_zero J).symm)), hJ.planar 1,
    ?_,1/(‖D‖+1), ‖J‖, by positivity, ?_, ?_⟩
  · rw [hJ.shifted, phase_half, mul_one, map_neg, map_neg]
  · intro t
    rw [act,mul_one,div_mul_eq_mul_div, one_mul, div_le_iff₀' (by positivity), ← hexp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right one_pos.le) (norm_nonneg _))
    simpa only [hD] using D.le_opNorm (J (Complex.exp (c * (t:ℝ))))
  · intro t
    rw [act,mul_one,← hexp]
    exact J.le_opNorm _

end Modes

/-! ## From the first Fourier shell to an actual planar solution -/

open Modes

/-- A vector fixed by an isometry cannot be too close to a vector on
which the same isometry acts as minus one. -/
theorem anti_distance (U : E →L[ℝ] E) (hu : ∀ z, ‖U z‖ = ‖z‖) {x y : E}
    (hx : U x = x) (hy : U y = -y) : ‖y‖ ≤ ‖x-y‖ := by
  have he := hu (x-y)
  rw [map_sub, hx, hy, sub_neg_eq_add] at he
  have h := norm_sub_le (x+y) (x-y)
  rw [show x+y-(x-y) = (2:ℝ) • y by module, norm_smul, Real.norm_of_nonneg (by norm_num), he] at h
  linarith

theorem Chart.Action.breaks_half_period {A : Chart E} {D : Slow.Projected σ Gas E}
    (V : A.Action D) (hM : equilibrium q m M)
    {φ : E} (hφ : shift (quarter + quarter) (A.i φ) = -(A.i φ))
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hlo : ∀ t : ℝ≥0, a * Slow.weight σ t ≤ ‖D.S t φ‖)
    (hsmall : ∀ t : ℝ≥0, ‖A.π (F t - M) - ε • D.S t φ‖ ≤ ε * (a/2) * Slow.weight σ t)
    (t : ℝ≥0) : shift (quarter + quarter) (F t) ≠ F t := by
  let b := quarter + quarter
  intro h
  have hv : V.U b φ = -φ := by
    have e := V.embed b φ
    rw [shiftL_apply,hφ] at e
    simpa only [A.left,map_neg] using congrArg A.π e
  have hy : V.U b (ε • D.S t φ) = -(ε • D.S t φ) := by
    rw [map_smul, ← V.group, hv, map_neg, smul_neg]
  have hx : V.U b (A.π (F t - M)) = A.π (F t - M) := by
    rw [← V.proj, map_sub, equilibrium_shift hM, shiftL_apply, h]
  have hle := (anti_distance _ (V.norm b) hx hy).trans (hsmall t)
  rw [norm_smul, Real.norm_of_nonneg hε.le] at hle
  have he := (mul_le_mul_of_nonneg_left (hlo t) hε.le).trans hle
  linarith only [he, mul_pos (mul_pos hε ha) (Slow.weight_pos σ t)]

/-- For the chosen graph, all sufficiently small perturbation scales are
available. The last assertion excludes even spatially constant solutions.
The phase is allowed to rotate and no derivative of h occurs. -/
theorem solution_on_graph [FiniteDimensional ℝ E] {A : Chart E} {D : Slow.Projected σ Gas E}
    {γ Cstar : ℝ} (hs : Slowest m σ Cstar) (hcut : σ < γ)
    (hM : equilibrium q m M) (sel : Selects q m γ A.i D.S)
    (I : A.Inputs q m M B D) {η : ℝ} (hη : 0 < η) :
    ∃ φ : E, φ ≠ 0 ∧ ∃ ε ∈ Ioo (0:ℝ) η, ∃ F : Orbit,
      Decays q σ M (graphSet M A.i A.h A.r.δ) F ∧
      (∀ t, ‖F t - M‖ < η) ∧
      Tendsto (fun t : ℝ≥0 => (Slow.weight σ t)⁻¹ • (A.π (F t - M) - ε • D.S t φ))
        atTop (𝓝 0) ∧
      ∀ t, shift (quarter + quarter) (F t) ≠ F t := by
  obtain ⟨φ,hφ,hplan,hanti,a,b,ha,hlo,hhi⟩ := real_mode hs hcut sel
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨ε,hε,F,hF,hsmall,he,hlim⟩ := I.from_mode hM φ hplan ha hlo hhi hη
  exact ⟨φ,hφ,ε,hε,F,hF,hsmall,hlim,
    I.action.breaks_half_period hM hanti ha hε.1 hlo he⟩

/-- The slow subspace, graph and collision operator are fixed before the
splitting rate is selected. In finite dimension, grouping generalized
eigenvectors on the two sides of 2τ gives the two projected estimates. -/
structure AtCutoff (A : Chart E) (q : ℝ) (m : Maxwell) (M : Gas) (γ : ℝ) where
  S : ℝ → E →L[ℝ] E
  B : Quadratic
  select : Selects q m γ A.i S
  split : ∀ τ : ℝ, 0 < τ → τ < γ →
    ∃ D : Slow.Projected τ Gas E, D.S = S ∧ Nonempty (A.Inputs q m M B D)

theorem AtCutoff.slow_solution [FiniteDimensional ℝ E] {A : Chart E} {γ Cstar : ℝ}
    (L : AtCutoff A q m M γ) (hM : equilibrium q m M) (hs : Slowest m σ Cstar)
    (hcut : σ < γ) {η : ℝ} (hη : 0 < η) :
    ∃ F : Orbit, Decays q σ M (graphSet M A.i A.h A.r.δ) F ∧
      (∀ t, ‖F t - M‖ < η) ∧ (∀ t, shift (quarter + quarter) (F t) ≠ F t) := by
  obtain ⟨D,hD,⟨I⟩⟩ := L.split σ hs.positive hcut
  have sel : Selects q m γ A.i D.S := by rw [hD]; exact L.select
  obtain ⟨_,_,_,_,F,hF,he,_,hsp⟩ := solution_on_graph hs hcut hM sel I hη
  exact ⟨F,hF,he,hsp⟩

theorem AtCutoff.contains {A : Chart E} {γ Cstar : ℝ}
    (L : AtCutoff A q m M γ) (hs : Slowest m σ Cstar) (hcut : σ < γ) :
    HasSlowPlane q m σ A.i L.S := by
  obtain ⟨c,ψ,hψ,hr,hc⟩ := hs.attained
  obtain ⟨T,hd,ht⟩ := L.select c ψ hψ (by linarith)
  exact ⟨c,ψ,T,hc,by linarith,hψ,hd.injective hψ.2.1,hd,ht,hd.planar⟩

/-- A direct formulation for an arbitrary chart at an admissible cutoff.
The first two conclusions and the spectral bounds are independent of the
chart. In particular none of the spectral assertions is conditional on
existence of the nonlinear trajectory. -/
theorem content_of_chart {m₀ : Maxwell} (H : LocalSpectrum m₀)
    {β : ℝ} (hβ : 0 < β) :
    ∃ ρ₀ c₀ Cstar : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧
    ∀ m : Maxwell, m.temperature = m₀.temperature → ρ₀ ≤ m.mass →
      (∃ γ, Cstar/m.mass ≤ γ ∧ Admissible m (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        (∃ c, Eigenvalue m c ∧ c ≠ 0 ∧ c.re = -σ ∧
          ∀ z, Eigenvalue m z → z ≠ 0 → z.re ≤ c.re) ∧
        ∀ γ, Cstar / m.mass ≤ γ → Admissible m (β*m.mass) γ →
        ∀ (q : ℝ) (M : Gas), equilibrium q m M →
        ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          (A : Chart E) (L : AtCutoff A q m M γ), HasSlowPlane q m σ A.i L.S ∧
          ∀ η > (0:ℝ), ∃ F : Orbit, solution q F ∧
            onGraph (graphSet M A.i A.h A.r.δ) F ∧ planar F ∧
            (∀ t, F t ≠ 0 ∧ F t ≠ M ∧ ‖F t - M‖ < η ∧ shift (quarter+quarter) (F t) ≠ F t) ∧
            ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ≥0,
              c * Real.exp (-σ*t) ≤ ‖F t - M‖ ∧ ‖F t - M‖ ≤ C * Real.exp (-σ*t) := by
  obtain ⟨ρ₀,c₀,Cstar,hρ,hc,hC,h⟩ := large_mass H
  refine ⟨max ρ₀ (max 1 (Cstar / min β H.edge) + 1),c₀,Cstar,
    hρ.trans_le (le_max_left _ _),hc,hC,?_⟩
  intro m ht hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨σ,hlo,hhi,hs⟩ := h m ht h₁
  refine ⟨H.cutoff hβ hC ht ((lt_add_one _).trans_le h₂),
    σ,hlo,hhi,hs,hs.eigenvalue,?_⟩
  intro γ hγ _ q M hM E _ _ _ A L
  refine ⟨L.contains hs (hhi.trans_le hγ), ?_⟩
  intro η hη
  obtain ⟨F,hF,he,hsp⟩ := L.slow_solution hM hs (hhi.trans_le hγ) hη
  exact ⟨F,hF.solves,hF.graph,hF.plane,
    fun t => ⟨hF.nonzero t,hF.nontrivial t,he t,hsp t⟩,hF.bounds⟩

/-! ## Supplying the projections from finite-dimensional group estimates

A single decomposition suffices for every split in AtCutoff. Each block
carries one decay rate and can include arbitrary Jordan multiplicities.
-/

structure Blocks (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : ℝ → E →L[ℝ] E
  continuous : Continuous S
  at_zero : ∀ x, S 0 x = x
  group : ∀ u v x, S u (S v x) = S (u+v) x
  count : ℕ
  rate : Fin count → ℝ
  project : Fin count → Gas →L[ℝ] E
  C : ℝ
  m : ℕ
  nonneg : 0 ≤ C
  bound : ∀ j t, ‖(S t).comp (project j)‖ ≤ C * (1+|t|)^m * Real.exp (-rate j * t)

namespace Blocks
variable (K : Blocks E)

def total : Gas →L[ℝ] E := ∑ j, K.project j

def upper (τ : ℝ) := Finset.univ.filter (fun j => 2*τ ≤ K.rate j)
def lower (τ : ℝ) := Finset.univ.filter (fun j => ¬ 2*τ ≤ K.rate j)

def fast (τ : ℝ) : Gas →L[ℝ] E := ∑ j ∈ K.upper τ, K.project j

theorem difference (τ : ℝ) : K.total - K.fast τ = ∑ j ∈ K.lower τ, K.project j := by
  apply sub_eq_iff_eq_add'.mpr
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 2*τ ≤ K.rate j)
    K.project).symm

theorem lower_gap (τ : ℝ) : ∃ β : ℝ, β < 2*τ ∧ ∀ j ∈ K.lower τ, K.rate j ≤ β := by
  rcases (K.lower τ).eq_empty_or_nonempty with h|h
  · exact ⟨2*τ-1,sub_lt_self _ one_pos,by simp [h]⟩
  obtain ⟨i,hi,hm⟩ := (K.lower τ).exists_max_image K.rate h
  exact ⟨K.rate i,lt_of_not_ge (Finset.mem_filter.mp hi).2,hm⟩

theorem sum_bound (s : Finset (Fin K.count)) (t b : ℝ)
    (hb : ∀ j ∈ s, -K.rate j * t ≤ b) :
    ‖(K.S t).comp (∑ j ∈ s, K.project j)‖ ≤
      K.count * K.C * (1+|t|)^K.m * Real.exp b := by
  have hC := K.nonneg
  have h : (K.S t).comp (∑ j ∈ s, K.project j) =
      ∑ j ∈ s, (K.S t).comp (K.project j) :=
    map_sum (ContinuousLinearMap.compL ℝ Gas E E (K.S t)) K.project s
  rw [h]
  have hc : (s.card:ℝ) ≤ K.count := by exact_mod_cast (by
    simpa using s.card_le_univ : s.card ≤ K.count)
  calc
    _ ≤ ∑ j ∈ s, ‖(K.S t).comp (K.project j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ s, K.C * (1+|t|)^K.m * Real.exp b := by
      apply Finset.sum_le_sum
      intro j hj
      exact (K.bound j t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (hb _ hj)) (by positivity))
    _ = (s.card:ℝ) * (K.C * (1+|t|)^K.m * Real.exp b) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (K.count:ℝ) * (K.C * (1+|t|)^K.m * Real.exp b) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- Group the blocks relative to 2τ. Equality goes in the forward
projection, where the extra power of time is harmless. -/
def split (τ : ℝ) (hτ : 0 < τ) : Slow.Projected τ Gas E where
  S := K.S
  all := K.total
  fast := K.fast τ
  continuous := K.continuous
  at_zero := K.at_zero
  group := K.group
  pos := hτ
  β := (K.lower_gap τ).choose
  N := K.count * K.C
  m := K.m
  n := K.m
  gap := (K.lower_gap τ).choose_spec.1
  nonneg := mul_nonneg (Nat.cast_nonneg _) K.nonneg
  fast_bound := by
    intro u hu
    have h := K.sum_bound (K.upper τ) u (-2*τ*u) (by
      intro j hj
      have hr := (Finset.mem_filter.mp hj).2
      nlinarith [mul_le_mul_of_nonneg_right hr hu])
    rwa [abs_of_nonneg hu] at h
  intermediate_bound := by
    intro u hu
    rw [K.difference]
    have h := K.sum_bound (K.lower τ) (-u) ((K.lower_gap τ).choose * u) (by
      intro j hj
      rw [neg_mul_neg]
      exact mul_le_mul_of_nonneg_right ((K.lower_gap τ).choose_spec.2 j hj) hu)
    rwa [abs_neg,abs_of_nonneg hu] at h

theorem fast_equivariant (U : Box → E →L[ℝ] E)
    (hc : ∀ a j g, K.project j (shiftL a g) = U a (K.project j g)) (τ : ℝ) (a : Box) (y : Gas) :
    K.fast τ (shiftL a y) = U a (K.fast τ y) := by
  have h (g : Gas) : K.fast τ g = ∑ j ∈ K.upper τ, K.project j g :=
    map_sum (ContinuousLinearMap.apply ℝ E g) K.project (K.upper τ)
  rw [h,h,map_sum]
  exact Finset.sum_congr rfl (fun j _ => hc _ j _)

/-- All chart and transport data can be supplied once for one fixed
decomposition. Only the fast projection changes when τ changes. -/
def inputs (A : Chart E) (I : A.Inputs q m M B (K.split 1 one_pos))
    (hc : ∀ a j g, K.project j (shiftL a g) = I.action.U a (K.project j g))
    (τ : ℝ) (hτ : 0 < τ) : A.Inputs q m M B (K.split τ hτ) where
  collision := I.collision
  inner := I.inner
  covers := I.covers
  linear := ⟨I.linear.P,I.linear.conservation,I.linear.slow_formula,
    I.linear.slow_lift,I.linear.fast_lift⟩
  action := ⟨I.action.U,I.action.norm,I.action.embed,I.action.proj,I.action.group,
    I.action.all,K.fast_equivariant _ hc τ⟩
  commutes := ⟨I.commutes.damping,I.commutes.source,I.commutes.slow,I.commutes.fast⟩

def atCutoff (A : Chart E) {γ : ℝ}
    (sel : Selects q m γ A.i K.S) (I : A.Inputs q m M B (K.split 1 one_pos))
    (hc : ∀ a j g, K.project j (shiftL a g) = I.action.U a (K.project j g)) :
    AtCutoff A q m M γ where
  S := K.S
  B := B
  select := sel
  split τ hτ _ := ⟨K.split τ hτ,rfl,⟨K.inputs A I hc τ hτ⟩⟩

end Blocks

/-! ## Finite positive endpoint coverage

The application of Brouwer is isolated here. The stopping map is the
projected endpoint, stopped on the outer sphere as in the positivity proof.
It need not be assumed onto.
-/

namespace Chart

/-- The usual closed-ball fixed point theorem, needed only for the outer
ball of the finite-dimensional slow space. -/
def Brouwer (r : Graph.Rates) (E : Type) [NormedAddCommGroup E] : Prop :=
  ∀ f : Base r E → Base r E, Continuous f → ∃ x, f x = x

variable (r : Graph.Rates)

private def factor (x : E) := max 1 (‖x‖ / (3*r.δ))

omit [NormedSpace ℝ E] in
private theorem factor_pos (x : E) : 0 < factor r x :=
  one_pos.trans_le (le_max_left _ _)

private def clip (x : E) : Base r E := by
  have hr : 0 < 3*r.δ := mul_pos (by norm_num) r.δpos
  refine ⟨(factor r x)⁻¹ • x, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (factor_pos r x)).le, inv_mul_le_iff₀ (factor_pos r x)]
  exact (div_le_iff₀ hr).mp (le_max_right _ _)

private theorem continuous_clip : Continuous (clip r (E:=E)) := by
  have h : Continuous (factor r (E:=E)) := by unfold factor; fun_prop
  exact ((h.inv₀ fun x => (factor_pos r x).ne').smul continuous_id).subtype_mk _

private theorem clip_of_le (x : E) (hx : ‖x‖ ≤ 3*r.δ) : (clip r x).val = x := by
  have hr : 0 < 3*r.δ := mul_pos (by norm_num) r.δpos
  change (factor r x)⁻¹ • x = x
  rw [factor,max_eq_left ((div_le_one hr).mpr hx),inv_one,one_smul]

private theorem clip_inner (x : E) (hx : ‖(clip r x).val‖ < 3*r.δ) : (clip r x).val = x := by
  rcases le_or_gt ‖x‖ (3*r.δ) with h|h
  · exact clip_of_le r x h
  have hr : 0 < 3*r.δ := mul_pos (by norm_num) r.δpos
  change ‖(factor r x)⁻¹ • x‖ < 3*r.δ at hx
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (factor_pos r x)).le,
    inv_mul_lt_iff₀ (factor_pos r x),factor,max_eq_right ((one_le_div hr).mpr h.le),
    div_mul_cancel₀ _ hr.ne'] at hx
  exact (lt_irrefl _ hx).elim

theorem onto_of_fixed (hb : Brouwer r E) (f : Base r E → Base r E)
    (hc : Continuous f) (boundary : ∀ u, ‖u.val‖ = 3*r.δ → f u = u) :
    Function.Surjective f := by
  intro y
  let z := fun u : Base r E => u.val + (y.val - (f u).val)
  have hz : Continuous z := continuous_subtypeVal.add
    (continuous_const.sub (continuous_subtypeVal.comp hc))
  obtain ⟨u,hu⟩ := hb (clip r ∘ z) ((continuous_clip r).comp hz)
  change clip r (z u) = u at hu
  have hle : ‖u.val‖ ≤ 3*r.δ := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using u.property
  refine ⟨u, ?_⟩
  rcases hle.eq_or_lt with he|he
  · have hy : ‖y.val‖ ≤ 3*r.δ := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
    rw [boundary _ he]
    have e : z u = y.val := by unfold z; rw [boundary u he,add_sub_cancel]
    apply Subtype.ext
    rw [← hu,e,clip_of_le r _ hy]
  · have hu' := clip_inner r (z u) (by rw [hu]; exact he)
    rw [hu] at hu'
    have hzero : y.val - (f u).val = 0 := by
      apply add_left_cancel (a := u.val)
      rw [add_zero]
      exact hu'.symm
    exact Subtype.ext (sub_eq_zero.mp hzero).symm

/-- Local flow and positivity facts about stopped endpoints, before the
topological and limiting arguments. The witnesses are only finite segments. -/
structure Shooting (A : Chart E) (M : Gas) where
  stop : ℝ → Base A.r E → Base A.r E
  continuous : ∀ T, 0 ≤ T → Continuous (stop T)
  boundary : ∀ T, 0 ≤ T → ∀ u, ‖u.val‖ = 3*A.r.δ → stop T u = u
  positive : ∀ T, 0 ≤ T → ∀ u, ‖(stop T u).val‖ < 3*A.r.δ →
    ∃ p, A.sys.Segment T p ∧ p.x 0 = stop T u ∧ nonnegative (M + A.perturb (p.x 0) (p.z 0))

theorem Shooting.covers {A : Chart E} (S : A.Shooting M) (hb : Brouwer A.r E) :
    A.Covers M := by
  intro b h T hT
  obtain ⟨u,hu⟩ := onto_of_fixed A.r hb _ (S.continuous T hT) (S.boundary T hT) b
  have he : ‖(S.stop T u).val‖ < 3*A.r.δ := by rw [hu]; linarith [A.r.δpos]
  obtain ⟨p,hp,hx,hn⟩ := S.positive T hT u he
  rw [hx,hu] at hn
  exact ⟨p,hp,hx.trans hu,hn⟩

end Chart

namespace Chart

/-- Obtain the exact chart from finite prescribed-source solvers, so the
history assumptions of the gas construction need not be postulated. -/
def ofFinite {r : Graph.Rates} (hs : r.Small)
    (i : E →L[ℝ] Gas) (π : Gas →L[ℝ] E) (left : ∀ x, π (i x) = x)
    (L : Graph.System r (Base r E) (↥π.ker) Gas)
    (aut : L.Autonomous) (slow : L.FiniteSlow) (fast : L.ForcedFast)
    (rest : ∀ b : Base r E, b.val = 0 → L.Past ⟨fun _ => b, fun _ => 0⟩) : Chart E := by
  have : CompleteSpace (↥π.ker) := π.isClosed_ker.isComplete.completeSpace_coe
  have e := (L.invariant_graph_of_finite hs aut slow fast).exists
  exact ⟨r,hs,i,π,left,L,e.choose,e.choose_spec,rest⟩

/-- The ambient extension of h plays no role on the physical manifold. -/
theorem graphSet_eq (A : Chart E) (M : Gas) {h : E → Gas}
    (hh : ∀ x, ∀ hx : ‖x‖ < A.r.δ, h x = (A.g (A.pt x hx)).val) :
    graphSet M A.i h A.r.δ = graphSet M A.i A.h A.r.δ := by
  unfold graphSet
  apply Set.image_congr
  intro x hx
  have he : ‖x‖ < A.r.δ := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  rw [hh _ he, A.h_eq he]

end Chart

/-! ## Realizing the equilibrium in the weighted L∞ space -/

theorem bracket_bound (v u : Velocity) :
    bracket v ≤ (2 + ‖u‖) * (1 + ‖v-u‖^2) := by
  calc
    _ ≤ 1 + ‖v‖ := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith [norm_nonneg v]⟩
    _ ≤ _ := by
      have h := norm_sub_norm_le v u
      nlinarith only [h,sq_nonneg (‖v-u‖-1),sq_nonneg ‖v-u‖,
        mul_nonneg (norm_nonneg u) (sq_nonneg ‖v-u‖)]

theorem weighted_maxwell_bound (q : ℝ) (m : Maxwell) :
    ∃ C : ℝ, ∀ v, ‖bracket v ^ q * m.value v‖ ≤ C := by
  obtain ⟨n,hn⟩ := exists_nat_ge q
  let b := 1/(2*m.temperature)
  let D := m.mass / (2 * Real.pi * m.temperature) ^ (3/2:ℝ)
  have hm := m.mass_pos
  have ht := m.temp_pos
  have hb : 0 < b := by unfold b; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(2+‖m.mean‖)^n * Slow.jordanCost n b * D, ?_⟩
  intro v
  have h₁ : 1 ≤ bracket v := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖v‖])
  have h₂ := Real.rpow_le_rpow_of_exponent_le h₁ hn
  rw [Real.rpow_natCast] at h₂
  have h₃ := pow_le_pow_left₀ (bracket_pos v).le (bracket_bound v m.mean) n
  rw [mul_pow] at h₃
  have h₄ := Slow.polynomial_bound n hb (sq_nonneg ‖v-m.mean‖)
  have h₅ : m.value v = D * Real.exp (-(b * ‖v-m.mean‖^2)) := by
    change D * Real.exp _ = _
    unfold b
    congr 2
    ring
  rw [Real.norm_of_nonneg (mul_pos (Real.rpow_pos_of_pos (bracket_pos v) q)
    (m.value_pos v)).le]
  refine (mul_le_mul_of_nonneg_right
    (h₂.trans (h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))))
    (m.value_pos v).le).trans_eq ?_
  rw [h₅,Real.exp_neg]
  field_simp

/-- The equilibrium exists uniquely in Gas for every real weight exponent.
Analytic inputs concerning collision estimates may impose stronger hypotheses
on q. -/
theorem exists_unique_equilibrium (q : ℝ) (m : Maxwell) : ∃! M, equilibrium q m M := by
  let f := fun z : Phase => bracket z.2 ^ q * m.value z.2
  have hm : Measurable f := by
    exact Measurable.mul (by unfold bracket; fun_prop) ((maxwell_measurable m).comp measurable_snd)
  obtain ⟨C,hC⟩ := weighted_maxwell_bound q m
  have h : MemLp f ∞ (volume : Measure Phase) :=
    memLp_top_of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun z => hC z.2)
  have he : equilibrium q m (h.toLp f) := by
    filter_upwards [h.coeFn_toLp] with z hz
    rw [density,hz]
    exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne'
  refine ⟨_,he,?_⟩
  intro N hN
  exact density_ext q (by filter_upwards [hN,he] with z u v using u.trans v.symm)

theorem collision_comm (g h : Velocity → ℝ) (v : Velocity) :
    collision g h v = collision h g v := by
  have hg : gain g h v = gain h g v := by
    unfold gain
    congr 2
    funext w
    congr 1
    funext ω
    dsimp only
    rw [add_comm (g _ * h _)]
  unfold collision
  rw [hg, add_comm (g v * _)]

end ExactFluid.SlowGas
end
