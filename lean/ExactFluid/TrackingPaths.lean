-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.UniformTracking
public import ExactFluid.OuterCollision

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Half-line torus paths and the fast boundary problem. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


variable {q γ : ℝ} {m : Maxwell} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}

/-- Values are in stored coordinates. Each time slice represents its Gas
class, with its own phase-space exceptional set. -/
def Joint (u : Orbit) : Prop :=
  ∃ f : ℝ × Phase → ℝ, Measurable f ∧ ∀ t : ℝ≥0, ∀ᵐ z : Phase, f (t,z) = u t z

def Bound (γ : ℝ) (u : Orbit) (B : ℝ) : Prop :=
  ∀ t : ℝ≥0, Real.exp (γ * (t:ℝ)) * ‖u t‖ ≤ B

def SourceRep (q : ℝ) (m : Maxwell) (N : Orbit) (n : Representative) : Prop :=
  Measurable (Function.uncurry n) ∧
    ∀ t : ℝ≥0, ∀ᵐ z : Phase, n t z = Periodic.rhs q m (N t) z

def trace (n : Representative) (z : Phase) (r : ℝ) :=
  n r (travel z.1 z.2 r,z.2)

/-- At the single origin (0,0) in physical coordinates. -/
def Mild (m : Maxwell) (q : ℝ) (N u : Orbit) : Prop :=
  ∃ d n, represents q u d ∧ SourceRep q m N n ∧
    integrates d (Tracking.linearRhs m d + trace n)

/-- A raw-orbit formulation of the linear fast boundary problem.
No path-space linearity, continuity or restart properties are required. -/
structure LinearSolver (m : Maxwell) (q γ : ℝ) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  exists_bound : ∀ (N : Orbit) (B : ℝ), Joint N → Bound γ N B → ∀ b : Gas,
    ∃ u : Orbit, Mild m q N u ∧ Tracking.fast i P (u 0) = Tracking.fast i P b ∧
      Bound γ u (C * (B + ‖b‖))
  unique : ∀ {N u v : Orbit}, Mild m q N u → Mild m q N v →
    Tracking.fast i P (u 0) = Tracking.fast i P (v 0) →
    (∃ A, Bound γ u A) → (∃ B, Bound γ v B) → u = v

theorem joint_zero : Joint (0 : Orbit) := by
  refine ⟨fun _ => 0, measurable_const, fun t => ?_⟩
  exact (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Phase))).symm

theorem Joint.add {u v : Orbit} (hu : Joint u) (hv : Joint v) : Joint (u + v) := by
  obtain ⟨f, hfm, hf⟩ := hu
  obtain ⟨g, hgm, hg⟩ := hv
  refine ⟨fun a => f a + g a, hfm.add hgm, fun t => ?_⟩
  filter_upwards [hf t, hg t, Lp.coeFn_add (u t) (v t)] with z hz hw ha
  exact (congrArg₂ (· + ·) hz hw).trans ha.symm

theorem Joint.smul {u : Orbit} (hu : Joint u) (c : ℝ) : Joint (c • u) := by
  obtain ⟨f, hfm, hf⟩ := hu
  refine ⟨fun a => c * f a, measurable_const.mul hfm, fun t => ?_⟩
  filter_upwards [hf t, Lp.coeFn_smul c (u t)] with z hz ha
  exact (congrArg (c * ·) hz).trans ha.symm

/-- The ambient time supremum space, before imposing joint measurability. -/
abbrev Ambient := lp (fun _ : ℝ≥0 => Gas) ∞

def paths : Submodule ℝ (Ambient) where
  carrier := {u | Joint (fun t => u t)}
  zero_mem' := joint_zero
  add_mem' := fun {u v} hu hv => Joint.add (u := fun t => u t) (v := fun t => v t) hu hv
  smul_mem' := fun c u hu => Joint.smul (u := fun t => u t) hu c

abbrev Path := ↥(paths)

theorem field_ae_le (x : Gas) : ∀ᵐ z : Phase, ‖x z‖ ≤ ‖x‖ := by
  rw [Lp.norm_def, toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top (Lp.memLp x)

theorem ae_tendsto_field {u : ℕ → Gas} {x : Gas} (h : Tendsto u atTop (𝓝 x)) :
    ∀ᵐ z : Phase, Tendsto (fun n => u n z) atTop (𝓝 (x z)) := by
  have ha : ∀ n : ℕ, ∀ᵐ z : Phase, dist (u n z) (x z) ≤ dist (u n) x := by
    intro n
    filter_upwards [field_ae_le (u n - x), Lp.coeFn_sub (u n) x] with z hz he
    rw [dist_eq_norm, dist_eq_norm]
    rw [he] at hz
    exact hz
  filter_upwards [ae_all_iff.mpr ha] with z hz
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hz (tendsto_iff_dist_tendsto_zero.mp h)

/-- Uniform convergence in the time supremum space gives a measurable
representative by taking a single pointwise limsup. For each time the
exceptional set is allowed to depend on that time. -/
theorem paths_closed : IsClosed (paths : Set (Ambient)) := by
  apply IsSeqClosed.isClosed
  intro u x hu hx
  choose f hf using (show ∀ n : ℕ, Joint (fun t => u n t) from hu)
  refine ⟨fun a => limsup (fun n => f n a) atTop,
    Measurable.limsup (fun n => (hf n).1), fun t => ?_⟩
  have ht : Tendsto (fun n => u n t) atTop (𝓝 (x t)) :=
    ((lp.evalCLM ℝ (fun _ : ℝ≥0 => Gas) ∞ t).continuous.tendsto x).comp hx
  filter_upwards [ae_all_iff.mpr (fun n => (hf n).2 t), ae_tendsto_field ht] with z hz he
  simpa only [hz] using he.limsup_eq

instance pathComplete : CompleteSpace (Path) :=
  (paths_closed).isComplete.completeSpace_coe

variable {u v : Orbit} {B D : ℝ}

theorem Joint.scale (hu : Joint u) {c : ℝ → ℝ} (hc : Measurable c) :
    Joint (fun t => c t • u t) := by
  obtain ⟨f,hm,h⟩ := hu
  refine ⟨fun a => c a.1 * f a,(hc.comp measurable_fst).mul hm,fun t => ?_⟩
  filter_upwards [h t,Lp.coeFn_smul (c t) (u t)] with z hz hv
  exact (congrArg (c t * ·) hz).trans hv.symm

theorem joint_const (b : Gas) : Joint (fun _ => b) :=
  ⟨fun a => b a.2, (Lp.stronglyMeasurable b).measurable.comp measurable_snd,
    fun _ => ae_eq_rfl⟩

theorem Joint.sub (hu : Joint u) (hv : Joint v) : Joint (u-v) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hu.add (hv.smul (-1))

theorem joint_of_rep {f : Representative} (hf : represents q u f) : Joint u := by
  refine ⟨fun a => f a.1 a.2 * poly q a.2.2,
    hf.1.mul ((measurable_poly q).comp measurable_snd.snd),fun t => ?_⟩
  filter_upwards [hf.2 t] with z hz
  exact (congrArg (· * poly q z.2) hz).trans (div_mul_cancel₀ _ (poly_pos q _).ne')

theorem Joint.rep (hu : Joint u) (q : ℝ) : ∃ f, represents q u f := by
  obtain ⟨f,hm,h⟩ := hu
  refine ⟨fun t z => f (t,z) / poly q z.2,hm.div ((measurable_poly q).comp measurable_snd.snd),
    fun t => ?_⟩
  filter_upwards [h t] with z hz
  exact congrArg (· / poly q z.2) hz

theorem Joint.source (hu : Joint u) (q : ℝ) (m : Maxwell) : ∃ n, SourceRep q m u n := by
  obtain ⟨f,hm,h⟩ := hu.rep q
  refine ⟨fun t z => nu m z.2 * f t z,((measurable_nu _).comp measurable_snd.snd).mul hm,
    fun t => ?_⟩
  filter_upwards [h t] with z hz
  exact congrArg (nu m z.2 * ·) hz

theorem Bound.add (hu : Bound γ u B) (hv : Bound γ v D) : Bound γ (u+v) (B+D) := by
  intro t
  rw [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (hu t) (hv t)

theorem Bound.smul (hu : Bound γ u B) (c : ℝ) : Bound γ (c • u) (‖c‖*B) := by
  intro t
  rw [Pi.smul_apply,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu t) (norm_nonneg _)

theorem Bound.nonneg (hu : Bound γ u B) : 0 ≤ B :=
  (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hu 0)

/-- Both state and source paths store exp(γt) times their spatial class.
The two coordinate interpretations are density and Periodic.rhs. -/
def eval (γ : ℝ) (t : ℝ≥0) : Path →L[ℝ] Gas :=
  (Real.exp (γ * (t:ℝ)))⁻¹ • ((lp.evalCLM ℝ (fun _ : ℝ≥0 => Gas) ∞ t).comp
    paths.subtypeL)

def orbit (γ : ℝ) (x : Path) : Orbit := fun t => eval γ t x

theorem eval_eq (γ : ℝ) (t : ℝ≥0) (x : Path) :
    eval γ t x = (Real.exp (γ * (t:ℝ)))⁻¹ • x.val t := rfl

theorem weight_eq (γ : ℝ) (t : ℝ≥0) (x : Path) :
    Real.exp (γ * (t:ℝ)) * ‖eval γ t x‖ = ‖x.val t‖ := by
  rw [eval_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.exp_pos _)),
    mul_inv_cancel_left₀ (Real.exp_pos _).ne']

theorem weighted (γ : ℝ) (x : Path) : Bound γ (orbit γ x) ‖x‖ := by
  intro t
  rw [orbit,weight_eq]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.val t

theorem uniform (hγ : 0 ≤ γ) (x : Path) (t : ℝ≥0) : ‖eval γ t x‖ ≤ ‖x‖ := by
  have h : 1 ≤ Real.exp (γ * (t:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  exact (le_mul_of_one_le_left (norm_nonneg _) h).trans (weighted γ x t)

theorem norm_le {x : Path} (h : Bound γ (orbit γ x) B) : ‖x‖ ≤ B := by
  apply lp.norm_le_of_forall_le' B
  intro t
  change ‖x.val t‖ ≤ B
  rw [← weight_eq γ]
  exact h t

theorem joint (γ : ℝ) (x : Path) : Joint (orbit γ x) :=
  Joint.scale (u := fun t => x.val t) x.property
    (c := fun s => (Real.exp (γ*s))⁻¹) (by fun_prop)

theorem ext {x y : Path} (γ : ℝ) (h : ∀ t, eval γ t x = eval γ t y) : x = y := by
  apply Subtype.ext
  apply lp.ext
  funext t
  have ht := h t
  rw [eval_eq,eval_eq] at ht
  exact smul_right_injective _ (inv_ne_zero (Real.exp_pos _).ne') ht

def pack (hu : Joint u) (hb : Bound γ u B) : Path :=
  ⟨⟨fun t => Real.exp (γ * (t:ℝ)) • u t,memℓp_infty_iff.mpr ⟨B,by
    rintro _ ⟨t,rfl⟩
    change ‖Real.exp (γ * (t:ℝ)) • u t‖ ≤ B
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hb t⟩⟩,hu.scale (c := fun s => Real.exp (γ*s)) (by fun_prop)⟩

@[simp] theorem eval_pack (hu : Joint u) (hb : Bound γ u B) (t : ℝ≥0) :
    eval γ t (pack hu hb) = u t := inv_smul_smul₀ (Real.exp_pos _).ne' _

theorem norm_pack (hu : Joint u) (hb : Bound γ u B) : ‖pack hu hb‖ ≤ B :=
  norm_le (γ := γ) (by intro t; rw [orbit, eval_pack]; exact hb t)

@[simp] theorem orbit_add (γ : ℝ) (x y : Path) :
    orbit γ (x+y) = orbit γ x + orbit γ y := funext fun _ => map_add _ _ _

@[simp] theorem orbit_smul (γ c : ℝ) (x : Path) :
    orbit γ (c • x) = c • orbit γ x := funext fun _ => map_smul _ _ _

@[simp] theorem orbit_zero (γ : ℝ) : orbit γ 0 = 0 := funext fun _ => map_zero _

end
end ExactFluid.TrackingSpace
