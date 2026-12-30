-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverWindow

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver

open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph ExactFluid.Manifold SplitProjection
open PositiveFlow.Model (reverse)
open Real (exp exp_pos)
open scoped RealInnerProductSpace NNReal

variable {q T U R t : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : SplitProjection.Flow E} {D : SplitProjection.Split q m F} {r : Rates}
variable {A : Model q m M D.i D.data r}
variable {a a' k : ℝ → ℝ} {n n' : ℝ → Gas} {z w : ℝ → Fast D.data}

open LinearSource (Equation Setup Damping forcingDiff)
variable {C V η : ℝ} {x : Gas} {N g : ℝ → Gas}

/-- The two conclusions of Lemma 2.3 used here. Both refer to the full
forced linear problem from LinearSource. No comparison law is assumed. -/
structure Estimates (D : SplitProjection.Split q m F) (ν C : ℝ) : Prop where
  preserve : ∀ {k T x N g}, 0 ≤ T → Equation q m univ T k x N g →
    D.data x = 0 → (∀ s ∈ Icc 0 T, D.src (N s) = 0) →
    ∀ t ∈ Icc 0 T, D.data (g t) = 0
  estimate : ∀ {k T x N g}, 0 ≤ T → Equation q m univ T k x N g → D.data x = 0 →
    ∀ t ∈ Icc 0 T, ‖D.fast (g t)‖ ≤
      C * (exp (-ν*t) * ‖x‖ + budget ν t N)

/-- Unfolded type of SplitBridge.PhysicalPropagation in SplitAssembly.
Keeping this boundary independent of the spectral construction lets the
solver build in the PositiveFlow copy as well. -/
abbrev PhysicalPropagation (D : SplitProjection.Split q m F) (ν C : ℝ) : Prop :=
  ∀ {T k x N g}, 0 ≤ T → Equation q m univ T k x N g →
    Propagation D ν C k T (Equation q m univ T k) x N g

/-- Adapter for the full finite-window conclusion of SplitProjection.
FastSolver.ofDecay gives an independent construction from spectral decay,
without needing the general reverse implication in LinearLaws.ofY. -/
theorem ofPropagation {ν : ℝ}
    (hp : PhysicalPropagation D ν C) :
    Estimates D ν C := by
  constructor
  · intro k T x N g hT e hx hn t ht
    have he := ((hp hT e).integrated t ht).2
    have hz : (∫ s in (0 : ℝ)..t, F.back k s (D.src (N s))) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : E)) ?_).trans (by simp)
      rw [uIcc_of_le ht.1]
      intro s hs
      simp only [hn s ⟨hs.1,hs.2.trans ht.2⟩,map_zero]
    simpa only [hx,hz,add_zero,map_zero] using he
  · intro k T x N g hT e hx t ht
    have he := (hp hT e).estimate t ht
    have eq : D.fast x = x := by
      change x - D.i (D.data x) = x
      rw [hx,map_zero,sub_zero]
    rwa [eq] at he

theorem fixes (u : Fast D.data) : D.fast u.val = u.val := by
  change u.val - D.i (D.data u.val) = u.val
  rw [show D.data u.val = 0 from u.property,map_zero,sub_zero]

/-- A measurable extension is required in LinearSource only because its
time parameter ranges over all reals. -/
def coeff (T : ℝ) (a : ℝ → ℝ) : ℝ → ℝ := (Icc 0 T).indicator (reverse T a)

theorem coeff_eq (a : ℝ → ℝ) (ht : t ∈ Icc 0 T) : coeff T a t = a (T-t) :=
  indicator_of_mem ht _

theorem damping {κ : ℝ} (ha : ∀ t ∈ Icc 0 T, a t ∈ Icc 0 κ)
    (hc : ContinuousOn a (Icc 0 T)) : Damping T (coeff T a) := by
  have hrev : ContinuousOn (reverse T a) (Icc 0 T) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn (fun _ hs => flip hs)
  have he (s) (hs : s ∈ Icc 0 T) : coeff T a s ∈ Icc 0 κ := by
    rw [coeff_eq a hs]
    exact ha _ (flip hs)
  refine ⟨?_,fun s hs => (he s hs).1,κ,fun s hs => (he s hs).2⟩
  have eq : coeff T a = (Icc 0 T).piecewise (reverse T a) (fun _ => 0) := by
    funext s
    by_cases hs : s ∈ Icc 0 T <;> simp [coeff,hs]
  rw [eq]
  exact hrev.measurable_piecewise continuousOn_const measurableSet_Icc

theorem load_eq (A : Model q m M D.i D.data r) (a : ℝ → ℝ) (n : ℝ → Gas)
    (z : ℝ → Fast D.data) :
    EqOn (load A T a n z) (force A (coeff T a) (projected D T n) (state T z)) (Icc 0 T) := by
  intro s hs
  simp only [load,force,coeff_eq a hs,reverse]

theorem Solves.linear (h : Solves A T a n z) (R : MemoryPDE.R1 q) :
    Equation q m univ T (coeff T a) (z T).val (projected D T n) (state T z) := by
  obtain ⟨B,hB⟩ := h.bound
  have hg : ∃ b, ∀ t ∈ Icc 0 T, ‖state T z t‖ ≤ b :=
    ⟨B,fun t ht => (hB _ (flip ht)).1⟩
  have hn : ∃ b, ∀ t ∈ Icc 0 T, ‖projected D T n t‖ ≤ b :=
    ⟨‖D.fastSrc‖ * B,fun t ht => (D.fastSrc_bound _).trans
      (mul_le_mul_of_nonneg_left (hB _ (flip ht)).2 (norm_nonneg _))⟩
  have he := ofTransport A R h.time (FastSolver.damping h.damping h.continuous) hg hn
    (h.equation.congrOn h.time (fun _ _ => rfl) (load_eq A a n z))
  rwa [show state T z 0 = (z T).val by simp [state]] at he

/-- Intrinsic source regularity forced by a solution. The unprojected
slow part of n is invisible to the fast equation. -/
theorem Solves.joint (h : Solves A T a n z) (R : MemoryPDE.R1 q) :
    Joint 0 T (projected D T n) := by
  obtain ⟨f,_,_,_,hf,_⟩ := (h.linear R).2
  apply Joint.of_rhs (q := q) (m := m) (j := Function.curry f) hf.meas
  intro t ht
  filter_upwards [hf.rep t ht] with u hu
  exact (mul_comm _ _).trans hu.symm

/-- Existence from a representative of the projected source alone.
There is no smallness condition on the datum or the forcing. -/
theorem solveProjected (A : Model q m M D.i D.data r) (H : Setup q m V η)
    (L : Estimates D r.ν C) (hT : 0 ≤ T) (ha : ∀ t ∈ Icc 0 T, a t ∈ Icc 0 A.κ)
    (hc : ContinuousOn a (Icc 0 T)) (hj : Joint 0 T (projected D T n))
    (hn : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ‖n t‖ ≤ B) (x : Fast D.data) :
    ∃ z, Solves A T a n z ∧ z T = x := by
  obtain ⟨B,hB⟩ := hn
  have hpos : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,hT⟩)
  obtain ⟨p,hp⟩ := source_rep q m hj (mul_nonneg (norm_nonneg D.fastSrc) hpos)
    (fun _ ht => (D.fastSrc_bound _).trans
      (mul_le_mul_of_nonneg_left (hB _ (flip ht)) (norm_nonneg _)))
  obtain ⟨g,he,hi,⟨b,hb⟩,_⟩ := H.transport hT (damping ha hc) x.val hp
  have hk := L.preserve hT he x.property (fun _ _ => D.src_fast _)
  let z : ℝ → Fast D.data := fun t => ⟨D.fast (g (T-t)),D.data_fast _⟩
  have hz : EqOn g (state T z) (Icc 0 T) := by
    intro s hs
    change g s = g (T-(T-s)) - D.i (D.data (g (T-(T-s))))
    rw [sub_sub_cancel,hk s hs,map_zero,sub_zero]
  refine ⟨z,⟨hT,ha,hc,⟨max b B,?_⟩,?_⟩,?_⟩
  · intro s hs
    have e : g (T-s) = (z s).val := by
      simpa only [state,sub_sub_cancel] using hz (flip hs)
    refine ⟨le_max_of_le_left ?_,(hB s hs).trans (le_max_right _ _)⟩
    change ‖(z s).val‖ ≤ b
    rw [← e]
    exact hb _ (flip hs)
  · apply (toTransport A H.R hT he).congrOn hT hz
    intro s hs
    simp only [force,load,reverse,coeff_eq a hs,hz hs]
  · apply Subtype.ext
    change D.fast (g (T-T)) = _
    rw [sub_self,hi,fixes]

theorem solveContinuous (A : Model q m M D.i D.data r) (H : Setup q m V η)
    (L : Estimates D r.ν C) (hT : 0 ≤ T) (ha : ∀ t, a t ∈ Icc 0 A.κ)
    (hc : Continuous a) (hn : Continuous n)
    (hb : ∀ t, ‖n t‖ ≤ r.ε * r.δ) (x : Fast D.data) :
    ∃ z, Solves A T a n z ∧ z T = x :=
  solveProjected A H L hT (fun t _ => ha t) hc.continuousOn
    (Joint.strong (D.fastSrc.continuous.comp
      (hn.comp (continuous_const.sub continuous_id))).stronglyMeasurable)
    ⟨r.ε * r.δ,fun t _ => hb t⟩ x

/-- Cost of translating the two pieces of the age error into the starred
norm. The inclusion need not be contractive. -/
def factor (D : SplitProjection.Split q m F) : ℝ := max 1 (max ‖D.fastSrc‖ ‖J m‖)

theorem factor_ge (D : SplitProjection.Split q m F) : 1 ≤ factor D := le_max_left _ _
theorem factor_nn (D : SplitProjection.Split q m F) : 0 ≤ factor D :=
  zero_le_one.trans (factor_ge D)

theorem incl_star (m : Maxwell) (u : Gas) : LinearSource.inclusion m u = J m u := by
  apply Lp.ext
  exact ((LinearSource.inclusion_mem m u).coeFn_toLp).trans (Jfield_eq m u).symm

def changeSource (D : SplitProjection.Split q m F) (T : ℝ) (a a' : ℝ → ℝ)
    (n n' : ℝ → Gas) (w : ℝ → Fast D.data) : ℝ → Gas :=
  forcingDiff m (coeff T a) (coeff T a') (projected D T n) (projected D T n') (state T w)

theorem changeSource_bound (ht : t ∈ Icc 0 T) :
    ‖changeSource D T a a' n n' w t‖ ≤ factor D *
      (dist (n (T-t)) (n' (T-t)) + dist (a (T-t)) (a' (T-t)) * ‖w (T-t)‖) := by
  have hP : ‖D.fastSrc‖ ≤ factor D := le_max_of_le_right (le_max_left _ _)
  have hJ : ‖J m‖ ≤ factor D := le_max_of_le_right (le_max_right _ _)
  unfold changeSource forcingDiff projected state
  rw [coeff_eq a ht,coeff_eq a' ht,← map_sub,incl_star,mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm]
    exact (D.fastSrc_bound _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
  · rw [norm_smul,dist_eq_norm,mul_left_comm (factor D)]
    exact mul_le_mul_of_nonneg_left (((J m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))) (norm_nonneg _)

/-- A difference with two different damping functions solves one forced
linear equation with the first damping. The reference solution w enters
the forcing, and both initial values are at age T. -/
theorem difference (H : Setup q m V η) (h : Solves A T a n z) (h' : Solves A T a' n' w) :
    Equation q m univ T (coeff T a) ((z T).val - (w T).val)
      (changeSource D T a a' n n' w) (state T z - state T w) := by
  obtain ⟨_,_,⟨hfull⟩,_⟩ := H.both
  exact (h.linear H.R).sub (h'.linear H.R) hfull

theorem change_budget {b : ℝ} (ht : t ∈ Icc 0 T) (hb : 0 ≤ b)
    (he : ∀ s ∈ Ioo t T, exp (-r.ν * (s - t)) *
      (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) :
    budget r.ν (T-t) (changeSource D T a a' n n' w) ≤ factor D * b := by
  apply csSup_le (insert_nonempty _ _)
  rintro u (rfl|⟨s,hs,rfl⟩)
  · exact mul_nonneg (factor_nn D) hb
  have hh : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans (flip ht).2⟩
  have e := he (T-s) ⟨by linarith [hs.2],sub_lt_self _ hs.1⟩
  rw [show T-s-t = T-t-s by ring] at e
  refine (mul_le_mul_of_nonneg_left (changeSource_bound (w := w) hh) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (factor_nn D)

/-- The physical estimate ignores both source endpoints. -/
theorem fastEstimate_open (H : Setup q m V η) (L : Estimates D r.ν C)
    (hC : 0 ≤ C) (hfit : C * factor D ≤ r.C)
    (h : Solves A T a n z) (h' : Solves A T a' n' w) (t : ℝ) (ht : t ∈ Icc 0 T)
    (b : ℝ) (hb : 0 ≤ b)
    (he : ∀ s ∈ Ioo t T, exp (-r.ν * (s - t)) *
      (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) :
    dist (z t) (w t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (w T) + b) := by
  have hx : D.data ((z T).val - (w T).val) = 0 := by
    rw [map_sub,show D.data (z T).val = 0 from (z T).property,
      show D.data (w T).val = 0 from (w T).property,sub_self]
  have e := L.estimate h.time (difference H h h') hx (T-t) (flip ht)
  simp only [Pi.sub_apply,state,sub_sub_cancel,map_sub,fixes] at e
  rw [dist_eq_norm,dist_eq_norm]
  refine e.trans ?_
  let d := exp (-r.ν * (T-t)) * ‖(z T).val - (w T).val‖
  have hd : 0 ≤ d := mul_nonneg (exp_pos _).le (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hfit (add_nonneg hd hb))
  rw [mul_assoc C, mul_add (factor D)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left hd (factor_ge D)) (change_budget ht hb he)) hC

theorem fastEstimate (H : Setup q m V η) (L : Estimates D r.ν C)
    (hC : 0 ≤ C) (hfit : C * factor D ≤ r.C)
    (h : Solves A T a n z) (h' : Solves A T a' n' w) (t : ℝ) (ht : t ∈ Icc 0 T)
    (b : ℝ) (hb : 0 ≤ b)
    (he : ∀ s ∈ Icc t T, exp (-r.ν * (s - t)) *
      (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) :
    dist (z t) (w t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (w T) + b) := by
  exact fastEstimate_open H L hC hfit h h' t ht b hb
    (fun s hs => he s ⟨hs.1.le,hs.2.le⟩)

end ExactFluid.FastSolver
end
