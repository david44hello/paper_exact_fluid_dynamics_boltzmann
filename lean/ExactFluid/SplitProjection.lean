-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitPropagation

@[expose] public section
noncomputable section
namespace ExactFluid.SplitProjection
open MeasureTheory Set Filter Topology MemoryPDE
open scoped ENNReal RealInnerProductSpace
open Real (exp)

variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E}

/-! ## The fast component of the forced solution (Lemma 2.3)

The entry point is lemma_2_3. Representation records the integral formulas
and bounds. UniformPropagation quantifies the estimate over windows after
choosing its constant. All times are elapsed times from the initial datum.

* SplitDual works with the real form Y of the conjugated Hilbert space.
  Flow specifies Duhamel, the small semigroup U, the projected group R
  with generator A, and intertwining on Y. Flow.Estimates uses rates
  H.a (γ₁) and H.b (the faster small-semigroup rate). Its force field
  is just the finite-time W estimate at constant forcing. The proof derives
  the projected primitive identity before sending the endpoint to infinity.
* SplitPropagation uses Lift for the two realizations of E. Cutoffs supplies
  the finite-energy variation of constants and Lemma 2.2(iii).
  LinearLaws gives agreement with the physical equation and subtraction.
  The slow equation, the lift of its solution and the fast equation follow.
* In this file Lift.Decay supplies the earlier X estimate at b (γ₂).
  WZLaw supplies Lemma 2.2 at a (γ′) with constant C. We keep the Z
  integral in Y throughout, since strong measurability of a Gas-valued
  integrand is not part of the source theory. FastSource.fast_source
  handles the scalar integral of the resulting continuous majorant.

Gas stores a state multiplied by the polynomial weight and a source
multiplied by that weight divided by ν. Source.formula and Source.limit
apply to physical representatives. Split.unique_src proves independence
of the basis and of the bounds chosen for the construction.
-/

variable {T t : ℝ} {θ : ℝ → ℝ}

namespace DataBound
variable {x y : Y} {b c : ℝ}

theorem add (hx : DataBound q m x b) (hy : DataBound q m y c) :
    DataBound q m (x+y) (b+c) := by
  filter_upwards [hx,hy,Lp.coeFn_add x y] with z hz hz' he
  rw [he,Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _)
    (root_pos _ _).le) (poly_pos _ _).le).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add hz hz'

theorem scale (hx : DataBound q m x b) {a : ℝ} (ha : 0 ≤ a) :
    DataBound q m (a • x) (a*b) := by
  filter_upwards [hx,Lp.coeFn_smul a x] with z hz he
  rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ha,mul_assoc,mul_assoc]
  rw [mul_assoc] at hz
  exact mul_le_mul_of_nonneg_left hz ha

def cone (q : ℝ) (m : Maxwell) : Set (Y × ℝ) := {p | DataBound q m p.1 p.2}

theorem closed (q : ℝ) (m : Maxwell) : IsClosed (cone q m) := by
  apply IsSeqClosed.isClosed
  intro u p hu hp
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp hp.fst_nhds).exists_seq_tendsto_ae
  have hb : ∀ᵐ z : Phase, ∀ n,
      |(u (k n)).1 z| * rootM m z * poly q z.2 ≤ (u (k n)).2 :=
    ae_all_iff.mpr fun n => hu _
  filter_upwards [h,hb] with z hz he
  exact le_of_tendsto_of_tendsto (((hz.abs).mul_const _).mul_const _)
    (hp.snd_nhds.comp hk.tendsto_atTop) (Eventually.of_forall he)

theorem convex (q : ℝ) (m : Maxwell) : Convex ℝ (cone q m) := by
  intro u hu v hv a b ha hb _
  exact add (scale hu ha) (scale hv hb)

/-- Integrate a variable polynomial bound using the closed convex cone in
Y × ℝ. This works without a strongly measurable L∞ representative. -/
theorem integral {f : ℝ → Y} {w : ℝ → ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hw : IntervalIntegrable w volume 0 t)
    (h : ∀ s ∈ Icc 0 t, DataBound q m (f s) (w s)) :
    DataBound q m (∫ s in (0 : ℝ)..t, f s) (∫ s in (0 : ℝ)..t, w s) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    rw [intervalIntegral.integral_same,intervalIntegral.integral_same]
    filter_upwards with z
    simp
  let F := fun s => (f s,w s)
  have hv : volume (Ioc (0 : ℝ) t) ≠ ∞ := by finiteness
  have hp : volume (Ioc (0 : ℝ) t) ≠ 0 := by
    rw [Real.volume_Ioc,sub_zero]
    exact (ENNReal.ofReal_pos.mpr he).ne'
  have ha : (⨍ s in Ioc (0 : ℝ) t, F s) ∈ cone q m :=
    (convex q m).set_average_mem (closed q m) hp hv
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => h s ⟨hs.1.le,hs.2⟩)
      (hf.1.prodMk hw.1)
  have hs : volume.real (Ioc (0 : ℝ) t) • (⨍ s in Ioc (0 : ℝ) t, F s) ∈ cone q m :=
    scale ha measureReal_nonneg
  rw [measure_smul_setAverage F hv] at hs
  unfold F at hs
  rw [integral_pair hf.1 hw.1] at hs
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  exact hs

theorem gas_norm {u : Gas} (hx : DataBound q m x b) (hb : 0 ≤ b)
    (hu : stateInY q m u x) : ‖u‖ ≤ b := by
  apply Lp.norm_le_of_ae_bound_top hb
  filter_upwards [hx,hu] with z hz he
  rwa [he,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (root_pos _ _),abs_of_pos (poly_pos _ _)]
end DataBound

/-- Real counterpart of the conjugated X ball with velocity weight ⟨v⟩⁻². -/
def XBound (x : Y) (B : ℝ) : Prop :=
  ∀ᵐ z : Phase, |x z| ≤ B * (1 / (1 + ‖z.2‖ ^ 2))

theorem x_embedding (hq : 0 ≤ q) (m : Maxwell) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x B, 0 ≤ B → XBound x B → DataBound q m x (D*B) := by
  obtain ⟨a,ha⟩ := maxwell_weighted m (q := q+q) (by positivity)
  have hs : ∀ᵐ z : Phase, |m.value z.2| * poly (q+q) z.2 ≤ a :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Box))).ae ha.2
  refine ⟨Real.sqrt a, Real.sqrt_nonneg _, fun x B hb hx => ?_⟩
  filter_upwards [hs,hx] with z hz he
  have hv : rootM m z * poly q z.2 ≤ Real.sqrt a := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,rootM,Real.sq_sqrt (m.value_pos _).le, sq (poly _ _)]
    rw [abs_of_pos (m.value_pos _),poly,Real.rpow_add (bracket_pos _)] at hz
    exact hz
  have hu : 1 / (1 + ‖z.2‖ ^ 2) ≤ 1 := by
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (le_add_of_nonneg_right (sq_nonneg _)) |>.trans (by norm_num)
  rw [mul_assoc,mul_comm (Real.sqrt a)]
  exact mul_le_mul (he.trans (mul_le_of_le_one_right hb hu)) hv
    (mul_pos (root_pos _ _) (poly_pos _ _)).le hb


theorem stateInY.sub {g u : Gas} {x y : Y} (hx : stateInY q m g x) (hy : stateInY q m u y) :
    stateInY q m (g-u) (x-y) := by
  filter_upwards [hx,hy,Lp.coeFn_sub g u,Lp.coeFn_sub x y] with z hg hu he hf
  simp only [he,hf,Pi.sub_apply,hg,hu,sub_mul]

namespace Split
variable (D : Split q m L)

theorem state_fast {g : Gas} {x : Y} (hx : stateInY q m g x) :
    stateInY q m (D.fast g) (D.fastY x) := by
  change stateInY q m (g - D.i (D.data g)) (x - D.j (L.P x))
  rw [D.data_agree hx]
  exact hx.sub (D.same _)

theorem fast_idem (g : Gas) : D.fast (D.fast g) = D.fast g := by
  change D.fast g - D.i (D.data (D.fast g)) = _
  rw [D.data_fast,map_zero,sub_zero]

/-- Agreement on Y and bounded convergence fix the extension uniquely. -/
theorem unique_src (D' : Split q m L) : D.src = D'.src := by
  ext u
  refine tendsto_nhds_unique (D.limit (cut_limit u)) ((D'.limit (cut_limit u)).congr' ?_)
  filter_upwards with n
  obtain ⟨x,hx,_⟩ := cut_repr q m u n
  exact (D'.agree hx).trans (D.agree hx).symm

end Split

/-- Fast spectral input on Y alone, restricted to the real form of X.
Here I.j ∘ L.P is the original Hilbert-space projection. -/
def Lift.Decay (I : Lift q m L) (b C : ℝ) : Prop :=
  ∀ s, 0 ≤ s → ∀ x B, 0 ≤ B → XBound x B →
    XBound (L.S s (x - I.j (L.P x))) (C * exp (-b*s) * B)

/-- Data provided by the W,Z construction on a finite window. F represents
K_c W in Y. The star budget is an arbitrary upper bound over the open
interval, so no value is imposed on the source at either endpoint. -/
structure WZ (q : ℝ) (m : Maxwell) (L : Flow E) (θ : ℝ → ℝ) (a C T : ℝ)
    (x : Gas) (N g : ℝ → Gas) where
  W : ℝ → Gas
  F : ℝ → Y
  small : ∀ s ∈ Icc 0 T, ∀ B : ℝ, 0 ≤ B →
    (∀ r ∈ Ioo 0 s, exp (-a*(s-r)) * ‖N r‖ ≤ B) →
    ‖W s‖ ≤ C * (exp (-a*s) * ‖x‖ + B)
  core : ∀ s ∈ Icc 0 T, XBound (F s) (C * ‖W s‖)
  integrable : ∀ t ∈ Icc 0 T,
    IntervalIntegrable (fun s => damp θ t s • L.S (t-s) (F s)) volume 0 t
  remainder : ∀ t ∈ Icc 0 T,
    stateInY q m (g t - W t) (∫ s in (0 : ℝ)..t, damp θ t s • L.S (t-s) (F s))

namespace WZ
variable {a b C K H : ℝ} {x : Gas} {N g : ℝ → Gas}
    (w : WZ q m L θ a C T x N g) (D : Split q m L)

def fastTerm (t s : ℝ) : Y := damp θ t s • L.S (t-s) (D.fastY (w.F s))

/-- The projected Z identity as a Bochner integral in Y. -/
theorem fast_remainder (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (w.fastTerm D t) volume 0 t ∧
    stateInY q m (D.fast (g t) - D.fast (w.W t)) (∫ s in (0 : ℝ)..t, w.fastTerm D t s) := by
  obtain ⟨hi,he⟩ := transport D.fastY ht.1 (w.integrable t ht)
    (g := w.fastTerm D t) (by
      intro s hs
      rw [map_smul,D.fast_commutes (sub_nonneg.mpr hs.2)]
      rfl)
  refine ⟨hi,?_⟩
  rw [← map_sub,← he]
  exact D.state_fast (w.remainder t ht)

theorem small_le (ht : t ∈ Icc 0 T) {B : ℝ} (hB : 0 ≤ B)
    (hn : ∀ r ∈ Ioo 0 t, exp (-a*(t-r)) * ‖N r‖ ≤ B) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖w.W s‖ ≤ C * exp (a*(t-s)) * (exp (-a*t) * ‖x‖ + B) := by
  have h : ∀ r ∈ Ioo 0 s, exp (-a*(s-r)) * ‖N r‖ ≤ exp (a*(t-s)) * B := by
    intro r hr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hn r ⟨hr.1,hr.2.trans_le hs.2⟩) (Real.exp_pos _).le)
    rw [← mul_assoc,← Real.exp_add,show a*(t-s) + -a*(t-r) = -a*(s-r) by ring]
  refine (w.small s ⟨hs.1,hs.2.trans ht.2⟩ _ (by positivity) h).trans_eq ?_
  rw [mul_assoc C, mul_add (exp _), ← mul_assoc (exp _) (exp _), ← Real.exp_add,
    show a*(t-s) + -a*t = -a*s by ring]

/-- Pointwise estimate before integration, with a scalar majorant for W. -/
theorem fastTerm_bound (hC : 0 ≤ C) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hX : ∀ x B, 0 ≤ B → XBound x B → DataBound q m x (H*B))
    (hf : D.toLift.Decay b K) (ht : t ∈ Icc 0 T) (hθ : ∀ r ∈ Icc 0 T, 0 ≤ θ r)
    {s : ℝ} (hs : s ∈ Icc 0 t) {V : ℝ} (hv : ‖w.W s‖ ≤ V) :
    DataBound q m (w.fastTerm D t s) ((H*K*C) * (exp (-b*(t-s)) * V)) := by
  have h₁ := hf (t-s) (sub_nonneg.mpr hs.2) (w.F s) _ (by positivity)
    (w.core s ⟨hs.1,hs.2.trans ht.2⟩)
  have h₂ := (hX _ _ (by positivity) h₁).scale (show 0 ≤ damp θ t s from (Real.exp_pos _).le)
  have hd := damp_le (θ := θ) (fun r hr => hθ r ⟨hr.1,hr.2.trans ht.2⟩) hs
  filter_upwards [h₂] with z hz
  refine hz.trans ?_
  refine (mul_le_of_le_one_left (by positivity) hd).trans ?_
  calc
    _ = H*K*C * (exp (-b*(t-s)) * ‖w.W s‖) := by ring
    _ ≤ _ := by gcongr
end WZ


namespace WZ
variable {a b C K H : ℝ} {x : Gas} {N g : ℝ → Gas}
    (w : WZ q m L θ a C T x N g) (D : Split q m L)

include w in
/-- The bracket estimate for (1-P)g given W,Z for g. A continuous scalar
majorant suffices, so no time measurability of the L∞ norm is used. -/
theorem fast_bound (hC : 0 ≤ C) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hX : ∀ x B, 0 ≤ B → XBound x B → DataBound q m x (H*B))
    (hf : D.toLift.Decay b K) (hgap : a < b)
    (ht : t ∈ Icc 0 T) (hθ : ∀ r ∈ Icc 0 T, 0 ≤ θ r)
    {B : ℝ} (hB : 0 ≤ B) (hn : ∀ r ∈ Ioo 0 t, exp (-a*(t-r)) * ‖N r‖ ≤ B) :
    ‖D.fast (g t)‖ ≤ (‖D.fast‖ + H*K*C)*C*(1 + 1/(b-a)) * (exp (-a*t)*‖x‖ + B) := by
  let R := exp (-a*t) * ‖x‖ + B
  let V := fun s => C * exp (a*(t-s)) * R
  let d := ‖D.fast‖ + H*K*C
  let f := fun s => exp (-b*(t-s)) * V s
  have hr : 0 ≤ R := by unfold R; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hv (s : ℝ) : 0 ≤ V s := by unfold V; positivity
  have hw (s : ℝ) (hs : s ∈ Icc 0 t) : ‖w.W s‖ ≤ V s := w.small_le ht hB hn hs
  have hi : IntervalIntegrable f volume 0 t :=
    (show Continuous f by unfold f V; fun_prop).intervalIntegrable _ _
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ => mul_nonneg (Real.exp_pos _).le (hv s)
  obtain ⟨hz,he⟩ := w.fast_remainder D ht
  have hdata := DataBound.integral ht.1 hz (hi.const_mul (H*K*C))
    (fun s hs => w.fastTerm_bound D hC hK hH hX hf ht hθ hs (hw s hs))
  rw [intervalIntegral.integral_const_mul] at hdata
  have hZ := hdata.gas_norm (by positivity) he
  calc
    _ ≤ ‖D.fast (g t) - D.fast (w.W t)‖ + ‖D.fast (w.W t)‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ d * (∫ s in (0 : ℝ)..t, f s) + d * V t := by
      refine add_le_add (hZ.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (norm_nonneg _)) hI)) ((D.fast.le_opNorm _).trans ?_)
      exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (hw t ⟨ht.1,le_rfl⟩)
        (norm_nonneg _) hd
    _ = d * V t + d * (∫ s in (0 : ℝ)..t, f s) := add_comm _ _
    _ ≤ _ := FastSource.fast_source a b hgap C d R t hC hd hr ht.1 V
      (fun _ _ => le_rfl) hi
end WZ

/-- The nonnegative source supremum, including zero for an empty interval. -/
def budget (a t : ℝ) (N : ℝ → Gas) :=
  sSup (insert 0 ((fun s => exp (-a*(t-s)) * ‖N s‖) '' Ioo 0 t))

theorem budget_zero (a : ℝ) (N : ℝ → Gas) : budget a 0 N = 0 := by simp [budget]

theorem budget_spec {a B : ℝ} {N : ℝ → Gas} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hN : ∀ s ∈ Icc 0 t, ‖N s‖ ≤ B) :
    0 ≤ budget a t N ∧ ∀ s ∈ Ioo 0 t, exp (-a*(t-s)) * ‖N s‖ ≤ budget a t N := by
  have hb : BddAbove (insert 0 ((fun s => exp (-a*(t-s)) * ‖N s‖) '' Ioo 0 t)) := by
    refine ⟨B,?_⟩
    rintro r (rfl|⟨s,hs,rfl⟩)
    · exact hB
    · have hw : exp (-a*(t-s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr ha) (sub_nonneg.mpr hs.2.le))
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hN s ⟨hs.1.le,hs.2.le⟩)
  exact ⟨le_csSup hb (mem_insert _ _),fun s hs =>
    le_csSup hb (mem_insert_of_mem _ (mem_image_of_mem _ hs))⟩

namespace Split
variable {a b C K H : ℝ} {x : Gas} {N g : ℝ → Gas}
  {Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop} (D : Split q m L)

def fastConstant (a b C K H : ℝ) :=
  (‖D.fast‖ + H*K*C)*C*(1 + 1/(b-a)) * (1+‖D.fastSrc‖)

/-- Applying W,Z to the projected equation gives the initial norm of the
fast part alone. Only the original source enters the bracket. -/
theorem fast_estimate (hC : 0 ≤ C) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hX : ∀ x B, 0 ≤ B → XBound x B → DataBound q m x (H*B))
    (hf : D.toLift.Decay b K) (ha : 0 ≤ a) (hgap : a < b)
    (ht : t ∈ Icc 0 T) (hθ : ∀ r ∈ Icc 0 T, 0 ≤ θ r)
    {B : ℝ} (hB : 0 ≤ B) (hn : ∀ r ∈ Icc 0 T, ‖N r‖ ≤ B)
    (w : WZ q m L θ a C T (D.fast x) (fun s => D.fastSrc (N s))
      (fun s => D.fast (g s))) :
    ‖D.fast (g t)‖ ≤ D.fastConstant a b C K H *
      (exp (-a*t)*‖D.fast x‖ + budget a t N) := by
  obtain ⟨hb,hs⟩ := budget_spec ha hB (N := N) (t := t)
    (fun r hr => hn r ⟨hr.1, hr.2.trans ht.2⟩)
  have hsrc (r : ℝ) (hr : r ∈ Ioo 0 t) :
      exp (-a*(t-r)) * ‖D.fastSrc (N r)‖ ≤ ‖D.fastSrc‖ * budget a t N := by
    refine (mul_le_mul_of_nonneg_left (D.fastSrc_bound _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs r hr) (norm_nonneg _)
  have he := w.fast_bound D hC hK hH hX hf hgap ht hθ (by positivity) hsrc
  rw [D.fast_idem] at he
  refine he.trans ?_
  unfold fastConstant
  rw [mul_assoc _ (1 + ‖D.fastSrc‖)]
  have hd := sub_pos.mpr hgap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul,mul_add]
  linarith [mul_nonneg (norm_nonneg D.fastSrc)
    (mul_nonneg (Real.exp_pos (-a*t)).le (norm_nonneg (D.fast x)))]
end Split


/-! ## Physical representatives

The linear source theory states its estimates on representatives using
|N| times the polynomial weight. Normalization is handled here, so the
formula can also be used without constructing an L∞ class by hand.
-/

structure Source (q : ℝ) (m : Maxwell) (f : State) (b : ℝ) : Prop where
  meas : Measurable f
  nn : 0 ≤ b
  bound : ∀ᵐ z, |f z| * poly q z.2 ≤ nu m z.2 * b

namespace Source
variable {f : State} {b : ℝ} (h : Source q m f b)
include h

theorem normalized_le : ∀ᵐ z, ‖f z / starWeight q m z‖ ≤ b := by
  filter_upwards [h.bound] with z hz
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (star_pos _ _ _)]
  apply (div_le_iff₀ (star_pos _ _ _)).mpr
  rw [starWeight,← mul_div_assoc,mul_comm b]
  exact (le_div_iff₀ (poly_pos _ _)).mpr hz

def gas : Gas :=
  (memLp_top_of_bound
    (h.meas.div (show Measurable (starWeight q m) by unfold starWeight; fun_prop)).aestronglyMeasurable
    b h.normalized_le).toLp _

theorem gas_eq : ⇑h.gas =ᵐ[volume] fun z => f z / starWeight q m z :=
  MemLp.coeFn_toLp _

theorem gas_le : ‖h.gas‖ ≤ b := by
  apply Lp.norm_le_of_ae_bound_top h.nn
  filter_upwards [h.gas_eq,h.normalized_le] with z hz hb
  rwa [hz]

theorem represents : ∀ᵐ z, h.gas z * starWeight q m z = f z := by
  filter_upwards [h.gas_eq] with z hz
  rw [hz,div_mul_cancel₀ _ (star_pos _ _ _).ne']

theorem bounded_limit {u : ℕ → State} {B : ℝ} (hu : ∀ n, Source q m (u n) B)
    (hl : ∀ᵐ z, Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    BoundedLimit (fun n => (hu n).gas) h.gas := by
  refine ⟨⟨B,fun n => (hu n).gas_le⟩,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => (hu n).gas_eq),h.gas_eq,hl] with z hn hz he
  simp only [hn,hz]
  exact he.div_const _

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
  {P : Y →L[ℝ] E} {C : ℝ} (hp : StarEstimate q m P C) (e : Module.Basis ι ℝ E)

omit [Fintype ι] in
include hp in
/-- The pairing is an ordinary absolutely convergent integral. -/
theorem integrable (i : ι) : Integrable (fun z => f z * psi P e i m z) := by
  apply (pair_integrable (hp.integrable e i) h.gas).congr
  filter_upwards [h.represents] with z hz
  rw [dual_eq,← mul_assoc,hz]

theorem formula :
    hp.extend e h.gas = ∑ i, (∫ z, f z * psi P e i m z) • e i := by
  rw [hp.formula]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [h.represents] with z hz
  rw [hz]

theorem limit {u : ℕ → State} {B : ℝ} (hu : ∀ n, Source q m (u n) B)
    (hl : ∀ᵐ z, Tendsto (fun n => u n z) atTop (𝓝 (f z))) :
    Tendsto (fun n => hp.extend e (hu n).gas) atTop (𝓝 (hp.extend e h.gas)) :=
  hp.limit e (h.bounded_limit hu hl)
end Source

theorem cut_J (m : Maxwell) (x : Gas) (n : ℕ) : J m (cut x n) = cut (J m x) n := by
  apply Lp.ext
  filter_upwards [J_eq m (cut x n), cut_eq x n, cut_eq (J m x) n, J_eq m x] with z hz hx he hj
  by_cases hp : z ∈ patch n <;> simp [hz,hx,he,hj,hp]

theorem cut_state (q : ℝ) (m : Maxwell) (x : Gas) (n : ℕ) :
    ∃ a : Y, stateInY q m (cut x n) a := by
  obtain ⟨a,ha,_⟩ := cut_repr q m (J m x) n
  refine ⟨a,?_⟩
  rwa [state_iff,cut_J]

/-- The projection on unweighted physical densities is given by the same rows. -/
theorem data_formula [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {P : Y →L[ℝ] E} {C : ℝ} (hp : StarEstimate q m P C) (e : Module.Basis ι ℝ E)
    (x : Gas) :
    hp.extend e (J m x) = ∑ i, (∫ z, density q x z * psi P e i m z) • e i := by
  rw [hp.formula]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [J_eq m x] with z hz
  rw [hz,starWeight,← mul_div_assoc,div_mul_cancel₀ _ ((frequency m).nu_pos _).ne']
  rfl


/-! ## Combined conclusions for Lemma 2.3 up to the end of its proof -/

section Representation
variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

theorem hilbert_formula (P : Y →L[ℝ] E) (e : Module.Basis ι ℝ E) (m : Maxwell) (x : Y) :
    P x = ∑ i, (∫ z, (x z * rootM m z) * psi P e i m z) • e i := by
  refine (e.sum_repr (P x)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change row P e i x • e i = _
  rw [(dual_pair _ _).2]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [psi, mul_assoc, mul_div_cancel₀ _ (root_pos _ _).ne']

/-- Both integrability properties and the same-coordinate extension of P. -/
structure Representation (D : Split q m L) (e : Module.Basis ι ℝ E) (C : ℝ) : Prop where
  hilbert : ∀ x : Y, L.P x = ∑ i, (∫ z, (x z * rootM m z) * psi L.P e i m z) • e i
  square : ∀ i, MemLp (fun z => psi L.P e i m z * rootM m z) 2 volume
  weighted : ∀ i, Integrable (fun z => starWeight q m z * |psi L.P e i m z|)
  formula : ∀ u : Gas, D.src u = ∑ i, (∫ z, (u z * starWeight q m z) * psi L.P e i m z) • e i
  physical : ∀ {f : State} {b : ℝ} (h : Source q m f b),
    (∀ i, Integrable (fun z => f z * psi L.P e i m z)) ∧
    D.src h.gas = ∑ i, (∫ z, f z * psi L.P e i m z) • e i
  states : ∀ u : Gas, D.data u = ∑ i, (∫ z, density q u z * psi L.P e i m z) • e i
  bound : ∀ u : Gas, ‖D.src u‖ ≤ C * ‖u‖
  raw_bound : ∀ {f : State} {b : ℝ} (h : Source q m f b), ‖D.src h.gas‖ ≤ C * b
  bounded_limit : ∀ {u v}, BoundedLimit u v → Tendsto (fun n => D.src (u n)) atTop (𝓝 (D.src v))

omit [FiniteDimensional ℝ E] in
theorem Flow.Estimates.starC_nonneg (H : L.Estimates q m) : 0 ≤ H.starC := by
  have := H.nn
  have := sub_pos.mpr H.gap
  unfold Flow.Estimates.starC Flow.Estimates.dataC
  positivity

variable [CompleteSpace E]

theorem representation (H : L.Estimates q m) (e : Module.Basis ι ℝ E) (I : Lift q m L) :
    Representation (split H e I) e H.starC where
  hilbert := hilbert_formula L.P e m
  square i := psi_L2 L.P e i m
  weighted := H.starEstimate.integrable_psi e
  formula := H.starEstimate.formula e
  physical h := ⟨h.integrable H.starEstimate e, h.formula H.starEstimate e⟩
  states := data_formula H.starEstimate e
  bound := H.starEstimate.bound e
  raw_bound h := (H.starEstimate.bound e h.gas).trans
    (mul_le_mul_of_nonneg_left h.gas_le H.starC_nonneg)
  bounded_limit := (split H e I).limit

end Representation

/-- All finite-window split conclusions. The slow derivative is in the
finite-dimensional real coordinates of the spectral input. -/
structure Propagation (D : Split q m L) (a M : ℝ) (θ : ℝ → ℝ) (T : ℝ)
    (Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop) (x : Gas) (N g : ℝ → Gas) : Prop where
  integrated : L.Slow θ T (D.data x) (fun s => D.src (N s)) (fun t => D.data (g t))
  ode : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
    HasDerivAt (fun r => D.data (g r))
      (L.A (D.data (g t)) - θ t • D.data (g t) + D.src (N t)) t
  slow : Sol (D.i (D.data x)) (fun s => J m (D.i (D.src (N s)))) (fun t => D.i (D.data (g t)))
  fast : Sol (D.fast x) (fun s => D.fastSrc (N s)) (fun t => D.fast (g t))
  estimate : ∀ t ∈ Icc 0 T, ‖D.fast (g t)‖ ≤ M *
    (exp (-a*t)*‖D.fast x‖ + budget a t N)

/-- W,Z is required only for the linear solutions under consideration, with
the same C on all windows and all damping functions in the conclusion. -/
def WZLaw (q : ℝ) (m : Maxwell) (L : Flow E) (θ : ℝ → ℝ) (a C T : ℝ)
    (Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop) : Prop :=
  ∀ {x N g}, Sol x N g → Nonempty (WZ q m L θ a C T x N g)

def UniformPropagation (D : Split q m L) (a C M : ℝ) : Prop :=
  ∀ {θ T} {Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop} {x : Gas} {N g : ℝ → Gas} {B : ℝ},
    0 ≤ T → IntervalIntegrable θ volume 0 T → (∀ s ∈ Icc 0 T, 0 ≤ θ s) →
    0 ≤ B → (∀ s ∈ Icc 0 T, ‖N s‖ ≤ B) →
    LinearLaws q m L θ T Sol → WZLaw q m L θ a C T Sol →
    Cutoffs q m L θ T x N g → Sol x N g → Propagation D a M θ T Sol x N g

variable [CompleteSpace E]

theorem Split.uniform (D : Split q m L) (hq : 0 ≤ q) {a b C K : ℝ}
    (ha : 0 ≤ a) (hgap : a < b) (hC : 0 ≤ C) (hK : 0 ≤ K) (hf : D.toLift.Decay b K) :
    ∃ M : ℝ, 0 ≤ M ∧ UniformPropagation D a C M := by
  obtain ⟨H,hH,hX⟩ := x_embedding hq m
  refine ⟨D.fastConstant a b C K H, ?_, ?_⟩
  · have := sub_pos.mpr hgap
    unfold fastConstant
    positivity
  intro θ T Sol x N g B hT hθ hn hB hN hl hw c hg
  have hs := D.propagate c hθ hN
  have hslow := D.slow_solution hl hT hθ hN hs
  have hfast := D.fast_solution hl hT hθ hN c hg
  obtain ⟨w⟩ := hw hfast
  exact ⟨hs, hs.ode hT hθ, hslow, hfast, fun _ ht =>
    D.fast_estimate hC hK hH hX hf ha hgap ht hn hB hN w⟩

/-- Lemma 2.3. The projection is constructed before the fast
spectral hypothesis is used. The constant M is chosen before the window,
damping, data and source. The linear PDE inputs are explicit in UniformPropagation. -/
theorem lemma_2_3 [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (H : L.Estimates q m) (e : Module.Basis ι ℝ E) (I : Lift q m L) (hq : 0 ≤ q)
    {a b C K : ℝ} (ha : H.a < a) (hgap : a < b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hf : I.Decay b K) :
    Representation (split H e I) e H.starC ∧
      ∃ M : ℝ, 0 ≤ M ∧ UniformPropagation (split H e I) a C M :=
  ⟨representation H e I, (split H e I).uniform hq (H.pos.trans ha).le hgap hC hK hf⟩

end ExactFluid.SplitProjection
end
