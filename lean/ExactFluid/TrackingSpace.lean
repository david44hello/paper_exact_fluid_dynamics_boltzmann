-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingCauchy
public import ExactFluid.TrackingRegular

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Theorem 2.1(iii), periodic tracking in exponential norms. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


variable {q γ C B D r : ℝ} {m : Maxwell} {F u : Orbit} {M : Gas}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
    (R : R1 q) (V : Frequency m)

theorem solution_joint (hF : solution q F) : Joint F := by
  obtain ⟨f,hf,he,_⟩ := hF.2.2 0 0
  have hh : translate 0 (tailOrbit F 0) = F := by
    funext t
    simp only [translate,tailOrbit,zero_add,shift_zero]
  rw [hh] at he
  exact joint_of_rep (q := q) (f := f) ⟨hf,he⟩

theorem mul_bound (γ : ℝ) (hu : ∀ t, ‖u t‖ ≤ B) (x : Path) :
    Bound γ (pair R V u (orbit γ x)) (R.C/V.c * B * ‖x‖) := by
  intro t
  have hc := (div_pos R.pos V.pos).le
  have hp := (norm_nonneg _).trans (hu t)
  apply (mul_le_mul_of_nonneg_left (Periodic.Qfield_bound R V (u t) (eval γ t x))
    (Real.exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hu t) hc) (weighted γ x t)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mul_nonneg hc hp)

def left (γ : ℝ) (hj : Joint u) (hu : ∀ t, ‖u t‖ ≤ B) : Path →L[ℝ] Path :=
  let f := fun x => pack (Joint.pair R V hj (joint γ x)) (mul_bound R V γ hu x)
  let L : Path →ₗ[ℝ] Path := {
    toFun := f
    map_add' := by
      intro x y
      apply ext γ
      intro t
      rw [map_add]
      simp only [f,eval_pack,pair,orbit,map_add]
    map_smul' := by
      intro c x
      apply ext γ
      intro t
      rw [RingHom.id_apply,map_smul]
      simp only [f,eval_pack,pair,orbit,map_smul] }
  L.mkContinuous (R.C/V.c * B) (fun x => norm_pack (Joint.pair R V hj (joint γ x)) (mul_bound R V γ hu x))

theorem eval_left (γ : ℝ) (hj : Joint u) (hu : ∀ t, ‖u t‖ ≤ B) (x : Path) (t : ℝ≥0) :
    eval γ t (left R V γ hj hu x) = Periodic.Q R V (u t) (eval γ t x) :=
  eval_pack (Joint.pair R V hj (joint γ x)) (mul_bound R V γ hu x) t

theorem left_norm (γ : ℝ) (hj : Joint u) (hu : ∀ t, ‖u t‖ ≤ B) :
    ‖left R V γ hj hu‖ ≤ R.C/V.c * B := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_pos R.pos V.pos).le ((norm_nonneg _).trans (hu 0)))
  intro x
  exact norm_pack (Joint.pair R V hj (joint γ x)) (mul_bound R V γ hu x)

theorem uniform_orbit (hγ : 0 ≤ γ) (x : Path) (t : ℝ≥0) : ‖orbit γ x t‖ ≤ ‖x‖ :=
  uniform hγ x t

theorem bilinear (hγ : 0 ≤ γ) :
    IsBoundedBilinearMap ℝ (fun p : Path × Path =>
      left R V γ (joint γ p.1) (uniform_orbit hγ p.1) p.2) where
  add_left := by
    intro x y z
    apply ext γ
    intro t
    rw [map_add,eval_left,eval_left,eval_left,orbit_add,Pi.add_apply,map_add,app_add]
  smul_left := by
    intro c x z
    apply ext γ
    intro t
    rw [map_smul,eval_left,eval_left,orbit_smul,Pi.smul_apply,map_smul]
    rfl
  add_right x y z := map_add _ y z
  smul_right c x z := map_smul _ c z
  bound := by
    refine ⟨R.C / V.c,div_pos R.pos V.pos,fun x y => ?_⟩
    exact (left R V γ (joint γ x) (uniform_orbit hγ x)).le_of_opNorm_le
      (left_norm R V γ (joint γ x) (uniform_orbit hγ x)) y

/-- Timewise collision into the frequency-divided source coordinates. -/
def Q (hγ : 0 ≤ γ) : Path →L[ℝ] Path →L[ℝ] Path :=
  (bilinear R V hγ).toContinuousLinearMap

/-- Keep the operator norm on the abstract normed space instances used
by Tracking.Response. -/
def BilinearBound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] X →L[ℝ] X) (k : ℝ) : Prop := ‖Q‖ ≤ k

theorem bilinear_bound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Q : X →L[ℝ] X →L[ℝ] X) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ x, ‖Q x‖ ≤ k * ‖x‖) : BilinearBound Q k :=
  Q.opNorm_le_bound hk h

theorem Q_norm (hγ : 0 ≤ γ) : BilinearBound (Q R V hγ) (R.C/V.c) :=
  bilinear_bound _ (div_pos R.pos V.pos).le
    (fun x => left_norm R V γ (joint γ x) (uniform_orbit hγ x))

theorem orbit_Q (hγ : 0 ≤ γ) (x y : Path) :
    orbit γ (Q R V hγ x y) = pair R V (orbit γ x) (orbit γ y) :=
  funext fun t => eval_left R V γ (joint γ x) (uniform_orbit hγ x) y t

def A (γ : ℝ) (hF : Joint F) (hb : ∀ t, ‖F t - M‖ ≤ B) : Path →L[ℝ] Path :=
  (2:ℝ) • left R V γ (hF.sub (joint_const M)) hb

theorem orbit_A (γ : ℝ) (hF : Joint F) (hb : ∀ t, ‖F t - M‖ ≤ B) (x : Path) :
    orbit γ (A R V γ hF hb x) = cross R V F M (orbit γ x) := by
  change orbit γ ((2:ℝ) • left R V γ (hF.sub (joint_const M)) hb x) = _
  rw [orbit_smul]
  exact congrArg ((2:ℝ) • ·) (funext fun t =>
    eval_left R V γ (hF.sub (joint_const M)) hb x t)

theorem A_norm (γ : ℝ) (hF : Joint F) (hb : ∀ t, ‖F t - M‖ ≤ B) :
    ‖A R V γ hF hb‖ ≤ 2*(R.C/V.c)*B := by
  have h₀ := (norm_nonneg _).trans (hb 0)
  have hc := R.pos
  have hv := V.pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(2:ℝ) • left R V γ (hF.sub (joint_const M)) hb x‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc (2:ℝ) (R.C/V.c),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((left R V γ (hF.sub (joint_const M)) hb).le_of_opNorm_le
    (left_norm R V γ (hF.sub (joint_const M)) hb) x) (by norm_num)

/-- The actual response at F. The source space and state space use
the same time-weighted Gas coordinates with different physical readings. -/
def pathResponse (hγ : 0 ≤ γ) (hM : equilibrium q m M)
    (L : LinearSolver m q γ i P C) (hF : Joint F) (hb : ∀ t, ‖F t - M‖ ≤ B) :
    Tracking.Response m q γ i P F Path Path where
  eval := eval γ
  weighted x := weighted γ x
  S := LinearSolver.S R V L hM
  T := LinearSolver.T R V L hM
  init y b := by rw [LinearSolver.sum_eq]; exact L.initial y b
  sourceRep s a y := source q m s a (orbit γ y)
  linear y b s a N hN _ _ := by
    rw [LinearSolver.sum_eq]
    exact (L.mild y b).linear hN
  A := A R V γ hF hb
  B := Q R V hγ
  densityRep x s a := ((joint γ x).translated s a).rep q
  remainder x s a f d hf hd := by
    rw [orbit_add,orbit_A,orbit_Q]
    exact remainder R V hM F (orbit γ x) s a hf hd
  congr _ _ _ _ _ _ := source_congr

/-- Tracking's actual state space has the extra continuity on
characteristics. The two range proofs use the integrated equation. -/
def response (hγ : 0 ≤ γ) (hM : equilibrium q m M)
    (L : LinearSolver m q γ i P C) (hF : Joint F) (hb : ∀ t, ‖F t - M‖ ≤ B) :
    Tracking.Response m q γ i P F State Path :=
  restrict (pathResponse R V hγ hM L hF hb) regular
    (fun y => (L.mild y 0).regular) (fun b => (L.mild 0 b).regular)

theorem eval_zero (γ : ℝ) : ‖eval γ 0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [NNReal.coe_zero,mul_zero,Real.exp_zero,one_mul,orbit] using weighted γ x 0

/-- A common constant fixed before the orbit. C is the linear estimate
and D is the uniform stability constant of the background. -/
def constantBound (P : Gas →L[ℝ] E) (C D : ℝ) :=
  max (max 1 D) (max C (max ‖P‖ (max (2*(R.C/V.c)*D) (R.C/V.c))))

theorem constant_pos (P : Gas →L[ℝ] E) (C D : ℝ) :
    0 < constantBound R V P C D := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem boundedResponse (hγ : 0 ≤ γ) (hM : equilibrium q m M)
    (L : LinearSolver m q γ i P C) (hF : solution q F)
    (hr : 0 ≤ r) (hb : ∀ t, ‖F t - M‖ ≤ D*r) :
    Tracking.boundedResponse m q γ i P F State Path (constantBound R V P C D) r := by
  let k := constantBound R V P C D
  have h₀ : max C (max ‖P‖ (max (2*(R.C/V.c)*D) (R.C/V.c))) ≤ k := le_max_right _ _
  have hC := (max_le_iff.mp h₀).1
  have hP := (max_le_iff.mp (max_le_iff.mp h₀).2).1
  obtain ⟨hA,hB⟩ := max_le_iff.mp (max_le_iff.mp (max_le_iff.mp h₀).2).2
  have hj := solution_joint hF
  refine ⟨response R V hγ hM L hj hb,?_⟩
  refine restrict_bounds (pathResponse R V hγ hM L hj hb) regular
    (fun y => (L.mild y 0).regular) (fun b => (L.mild 0 b).regular)
    ((LinearSolver.S_norm R V L hM).trans hC) ((LinearSolver.T_norm R V L hM).trans hC)
    ?_ ?_ ?_
  · exact (P.opNorm_comp_le (eval γ 0)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (eval_zero γ)).trans hP)
  · apply (A_norm R V γ hj hb).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hr
  · exact le_trans (Q_norm R V hγ) hB

include R V in
/-- The linear premise of assemble_graph with concrete H and Y.
The companion stability theorem is used only for the background bound. -/
theorem uniform_response (hγ : 0 ≤ γ) (hM : equilibrium q m M)
    (L : LinearSolver m q γ i P C) (stable : Manifold.Stable q M) :
    ∃ C₀ > (0:ℝ), ∃ τ > (0:ℝ), ∀ F, solution q F → dist (F 0) M < τ →
      Tracking.boundedResponse m q γ i P F State Path C₀ (dist (F 0) M) := by
  obtain ⟨τ,D,hτ,_,hst⟩ := stable
  refine ⟨_,constant_pos R V P C D,τ,hτ,?_⟩
  intro F hF hnear
  obtain ⟨G,_,_,hg,hu⟩ := hst (F 0) (hF.1 0) hnear
  apply boundedResponse R V hγ hM L hF dist_nonneg
  intro t
  rw [← dist_eq_norm]
  have hh := hg t
  rw [← hu F hF rfl] at hh
  exact hh

/-- Natural inclusion of a state path into the starred source path.
Multiplication by the inverse frequency preserves joint measurability. -/
theorem joint_J (hu : Joint u) : Joint (fun t => Periodic.J V (u t)) := by
  obtain ⟨f,hf⟩ := hu.rep 0
  apply SourceRep.joint (q := 0) (m := m) (n := f)
  refine ⟨hf.1,fun t => ?_⟩
  filter_upwards [hf.2 t,Periodic.J_formula V 0 (u t)] with z hz he
  exact hz.trans he.symm

theorem J_bound (γ : ℝ) (x : Path) :
    Bound γ (fun t => Periodic.J V (eval γ t x)) (V.c⁻¹ * ‖x‖) := by
  intro t
  have hv := V.pos
  apply (mul_le_mul_of_nonneg_left
    ((Periodic.J V).le_of_opNorm_le (Periodic.J_norm V) (eval γ t x)) (Real.exp_pos _).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weighted γ x t) (by positivity)

def J (γ : ℝ) : Path →L[ℝ] Path :=
  let f := fun x => pack (joint_J V (joint γ x)) (J_bound V γ x)
  let L : Path →ₗ[ℝ] Path := {
    toFun := f
    map_add' := by
      intro x y
      apply ext γ
      intro t
      rw [map_add]
      simp only [f,eval_pack,orbit,map_add]
    map_smul' := by
      intro c x
      apply ext γ
      intro t
      rw [RingHom.id_apply,map_smul]
      simp only [f,eval_pack,orbit,map_smul] }
  L.mkContinuous V.c⁻¹ (fun x => norm_pack (joint_J V (joint γ x)) (J_bound V γ x))

theorem J_norm (γ : ℝ) : ‖J V γ‖ ≤ V.c⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr V.pos.le) (fun x =>
    norm_pack (joint_J V (joint γ x)) (J_bound V γ x))

theorem eval_J (γ : ℝ) (x : Path) (t : ℝ≥0) :
    eval γ t (J V γ x) = Periodic.J V (eval γ t x) :=
  eval_pack (joint_J V (joint γ x)) (J_bound V γ x) t


/-- The full state norm controls and is controlled by the sum of the two
component norms used in the paper. -/
theorem split_norm (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (g : Gas) :
    ‖g‖ ≤ max 1 ‖i‖ * (‖P g‖ + ‖Tracking.fast i P g‖) ∧
    ‖P g‖ + ‖Tracking.fast i P g‖ ≤ (‖P‖ + (1 + ‖i‖*‖P‖)) * ‖g‖ := by
  have hi := i.le_opNorm (P g)
  have hp := P.le_opNorm g
  constructor
  · rw [mul_add]
    exact (norm_le_norm_sub_add g (i (P g))).trans (by
      rw [add_comm]
      exact add_le_add (hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
        (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
  · rw [add_mul,add_mul,one_mul,mul_assoc]
    exact add_le_add hp ((norm_sub_le _ _).trans (add_le_add_right
      (hi.trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))) _))

/-- The graph slope is chosen after the linear constants but before the
tracking neighborhood. Signed invariance and positivity are graph inputs. -/
def Attracts (q γ : ℝ) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) : Prop :=
  ∃ η > (0:ℝ), ∀ (h : E → Gas) (D δ ρ : ℝ),
    0 < D → 0 ≤ δ → δ ≤ η → 0 < ρ → h 0 = 0 → (∀ x, P (h x) = 0) →
    (∀ x y, ‖h x - h y‖ ≤ δ*‖x-y‖) →
    Tracking.invariantTube q M (graphSet M i h D) ρ →
    (∀ g ∈ graphSet M i h D, nonnegative g) →
    (∀ U V, solution q U → onGraph (graphSet M i h D) U →
      solution q V → onGraph (graphSet M i h D) V →
      ∃ a C : ℝ, a < γ ∧ 0 ≤ C ∧
        ∀ t : ℝ≥0, dist (U 0) (V 0) ≤ C * Real.exp (a*t) * dist (U t) (V t)) →
    ∃ r > (0:ℝ), trackingNear q γ r M (graphSet M i h D)

include R V in
theorem tracking_of_solver (hγ : 0 < γ) (hM : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (L : LinearSolver m q γ i P C) (stable : Manifold.Stable q M)
    (uniq : Manifold.FiniteUnique q) : Attracts q γ M i P := by
  obtain ⟨τ,b,hτ,_,hst⟩ := stable
  let k := constantBound R V P C b
  have hk : 0 < k := constant_pos _ _ _ _ _
  have hb : b ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hu (F : Orbit) (hF : solution q F) (hn : dist (F 0) M < τ) (t : ℝ≥0) :
      ‖F t - M‖ ≤ b * dist (F 0) M := by
    obtain ⟨G,_,_,hg,he⟩ := hst (F 0) (hF.1 0) hn
    rw [← dist_eq_norm]
    have hh := hg t
    rw [← he F hF rfl] at hh
    exact hh
  refine ⟨1/(4*k*k),by positivity,?_⟩
  intro h D δ ρ hD hδ hs hρ h0 hf hh ht hp hback
  have hsmall : k*δ*k < 1/2 := by
    calc
      _ ≤ k*(1/(4*k*k))*k := by gcongr
      _ = 1/4 := by field_simp
      _ < _ := by norm_num
  exact Tracking.uniform_attraction (H := State) (Y := Path) m q γ M i P h D δ k ρ τ
    hγ hf hi hδ hD hk hρ hτ hsmall h0 hh ht hp
    (fun F hF hn t => (hu F hF hn t).trans (mul_le_mul_of_nonneg_right hb dist_nonneg))
    (fun _ _ h₁ h₂ he => Manifold.solution_unique uniq h₁ h₂ he) hback
    (fun F hF hn => boundedResponse R V hγ.le hM L hF dist_nonneg (hu F hF hn))

open SplitProjection
variable [CompleteSpace E] {L : Flow E} {S : Split q m L} (H : L.Estimates q m)

include R in
theorem response_of_windows (hM : equilibrium q m M) (gain : MemoryPDE.GainLarge q m)
    (hγ : H.a < γ) (hC : 0 ≤ C) (W : Windows S γ C)
    (stable : Manifold.Stable q M) :
    ∃ C₀ > (0:ℝ), ∃ τ > (0:ℝ), ∀ F, solution q F → dist (F 0) M < τ →
      Tracking.boundedResponse m q γ S.i S.data F State Path C₀ (dist (F 0) M) :=
  uniform_response R (MemoryPDE.frequency m) (H.pos.trans hγ).le hM
    (solver_of_windows H R hM W hγ hC (cauchy R hM gain)) stable

variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι]

include R in
theorem linear_of_split (hM : equilibrium q m M) (gain : MemoryPDE.GainLarge q m)
    (e : Module.Basis ι ℝ E) (I : Lift q m L) {b K : ℝ} (ha : H.a < γ) (hgap : γ < b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hf : I.Decay b K) (W : WindowInputs q m L γ C) :
    ∃ C₀, LinearSolver m q γ I.i (split H e I).data C₀ :=
  solver_of_split H R hM e I ha hgap hC hK hf W (cauchy R hM gain)

include R in
/-- Theorem 2.1(iii) for a graph with the forward and backward properties
from the earlier parts of the theorem, using the spectral split of Lemma 2.3. -/
theorem tracking_of_split (hM : equilibrium q m M) (gain : MemoryPDE.GainLarge q m)
    (e : Module.Basis ι ℝ E) (I : Lift q m L) {b K : ℝ} (ha : H.a < γ) (hgap : γ < b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hf : I.Decay b K) (W : WindowInputs q m L γ C)
    (comp : Manifold.Companion q M) (uniq : Manifold.FiniteUnique q) :
    Attracts q γ M I.i (split H e I).data := by
  obtain ⟨_,solver⟩ := linear_of_split R H hM gain e I ha hgap hC hK hf W
  exact tracking_of_solver R (MemoryPDE.frequency m) (H.pos.trans ha) hM (split H e I).data_i
    solver (comp.stable uniq) uniq


end
end ExactFluid.TrackingSpace
