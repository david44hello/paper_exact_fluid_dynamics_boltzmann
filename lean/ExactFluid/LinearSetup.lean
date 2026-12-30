-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearMild

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Weighted L∞ statements of Lemma 2.2 -/

variable {θ : ℝ → ℝ} {f g n : Rep} {x : Gas} {S : Set Velocity}
  {N F : ℝ → Gas} {B : ℝ}

/-- A source stores the starred coordinate N ⟨v⟩^q / ν in Gas. -/
structure Source (q : ℝ) (m : Maxwell) (T : ℝ) (N : ℝ → Gas) (n : Rep) (b : ℝ) : Prop where
  meas : Measurable n
  nn : 0 ≤ b
  bd : ∀ t ∈ Icc 0 T, ‖N t‖ ≤ b
  rep : ∀ t ∈ Icc 0 T, ∀ᵐ z : Phase, n (t,z) = density q (N t) z * nu m z.2

theorem Source.le (hn : Source q m T N n b) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z : Phase, |n (t,z)| * poly q z.2 ≤ nu m z.2 * ‖N t‖ := by
  filter_upwards [hn.rep t ht, gas_le (N t)] with z hz hw
  have hp := poly_pos q z.2
  have hv := (frequency m).nu_pos z.2
  change |n (t,z)| * poly q z.2 ≤ _
  rw [hz, abs_mul, abs_of_pos hv, mul_comm _ (nu _ _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv.le
  change |N t z / poly q z.2| * poly q z.2 ≤ _
  rwa [abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']

theorem Source.star (hn : Source q m T N n b) : Star q m T n b :=
  ⟨hn.meas, hn.nn, fun t ht => (hn.le ht).mono fun _ hz =>
    hz.trans (mul_le_mul_of_nonneg_left (hn.bd t ht) ((frequency m).nu_pos _).le)⟩

def past (β t : ℝ) (N : ℝ → Gas) := sSup (insert 0 ((fun s => weight β t s * ‖N s‖) '' Ioo 0 t))

@[simp] theorem past_zero (β : ℝ) (N : ℝ → Gas) : past β 0 N = 0 := by simp [past]

theorem Source.budget (hn : Source q m T N n b) (hβ : 0 ≤ β) {t : ℝ} (ht : t ≤ T) :
    Budget q m β t n (past β t N) := by
  have bd : BddAbove (insert 0 ((fun s => weight β t s * ‖N s‖) '' Ioo 0 t)) := by
    refine ⟨b, ?_⟩
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    · exact hn.nn
    · exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one hβ hs.2.le)).trans
        (hn.bd s ⟨hs.1.le, hs.2.le.trans ht⟩)
  refine ⟨hn.meas, le_csSup bd (mem_insert _ _), fun s hs => ?_⟩
  filter_upwards [hn.le (show s ∈ Icc 0 T from ⟨hs.1.le, hs.2.le.trans ht⟩)] with z hz
  refine (mul_le_mul_of_nonneg_left hz (weight_pos _ _ _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_csSup bd (mem_insert_of_mem _ ⟨s, hs, rfl⟩))
    ((frequency m).nu_pos _).le

def Represents (q T : ℝ) (F : ℝ → Gas) (f : Rep) :=
  ∀ t ∈ Icc 0 T, ∀ᵐ z, f (t,z) = density q (F t) z

theorem Bound.pack (hf : Bound q 0 T f a) :
    ∃ F : ℝ → Gas, Represents q T F f ∧ ∀ t ∈ Icc 0 T, ‖F t‖ ≤ a := by
  let u := fun t (z : Phase) => f (t,z) * poly q z.2
  have ha (t) (ht : t ∈ Icc 0 T) : ∀ᵐ z, ‖u t z‖ ≤ a := by
    filter_upwards [hf.le t ht] with z hz
    simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hz
    simpa only [u, Real.norm_eq_abs, abs_mul, abs_of_pos (poly_pos _ _)] using hz
  have hm (t) (ht : t ∈ Icc 0 T) : MemLp (u t) ∞ volume :=
    memLp_top_of_bound (((hf.meas.comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_poly q).comp measurable_snd)).aestronglyMeasurable) a (ha t ht)
  let F := fun t => if ht : t ∈ Icc 0 T then (hm t ht).toLp _ else (0 : Gas)
  have he (t) (ht : t ∈ Icc 0 T) : ⇑(F t) =ᵐ[volume] u t := by
    simp only [F, dite_eq_left ht]
    exact (hm t ht).coeFn_toLp
  refine ⟨F, fun t ht => ?_, fun t ht => ?_⟩
  · filter_upwards [he t ht] with z hz
    change f (t,z) = F t z / poly q z.2
    rw [hz, show u t z = _ from rfl, mul_div_cancel_right₀ _ (poly_pos q z.2).ne']
  · apply Lp.norm_le_of_ae_bound_top hf.nn
    filter_upwards [he t ht, ha t ht] with z hz hw
    rwa [hz]

theorem Represents.bound (hF : Represents q T F f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ha : 0 ≤ a) (hb : ∀ᵐ z : Phase, |f (t,z)| * poly q z.2 ≤ a) : ‖F t‖ ≤ a := by
  apply Lp.norm_le_of_ae_bound_top ha
  filter_upwards [hF t ht, hb] with z hz hw
  change f (t,z) = F t z / poly q z.2 at hz
  rwa [hz, abs_div, abs_of_pos (poly_pos _ _), div_mul_cancel₀ _ (poly_pos _ _).ne',
    ← Real.norm_eq_abs] at hw

theorem W_estimate (H : Control q m (tailSet V) β η) (hβ : 0 ≤ β)
    (h : Damping T θ) (hn : Source q m T N n b)
    (hF : Represents q T F (solve q m θ (tailSet V) x n)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖F t‖ ≤ (weight β t 0 * ‖x‖ + past β t N) / η :=
  hF.bound ht (div_nonneg (add_nonneg (mul_nonneg (weight_pos _ _ _).le (norm_nonneg x))
    (hn.budget hβ ht.2).nn) H.pos.le)
    (solve_at H (h.restrict ht.2) ht.1 x (hn.budget hβ ht.2))


theorem Represents.control (hF : Represents q T F f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z : Phase, |f (t,z)| * poly q z.2 ≤ ‖F t‖ := by
  filter_upwards [hF t ht, gas_le (F t)] with z hz hw
  change f (t,z) = F t z / poly q z.2 at hz
  rwa [hz, abs_div, abs_of_pos (poly_pos _ _), div_mul_cancel₀ _ (poly_pos _ _).ne']

theorem Represents.unique {G : ℝ → Gas} (hF : Represents q T F f) (hG : Represents q T G g)
    (e : EqAt T f g) {t : ℝ} (ht : t ∈ Icc 0 T) : F t = G t := by
  apply Lp.ext
  filter_upwards [hF t ht, hG t ht, e t ht] with z hz hw he
  exact (div_left_inj₀ (poly_pos q z.2).ne').mp (hz.symm.trans (he.trans hw))

/-- All constants and cutoff choices may be made before choosing the window. -/
structure Setup (q : ℝ) (m : Maxwell) (V η : ℝ) where
  R : R1 q
  G : GainLarge q m
  cutoff : G.V < V
  pos : 0 < η
  small : η < 1 / 4
  le : η ≤ G.η

def setup (R : R1 q) (G : GainLarge q m) (hV : G.V < V) : Setup q m V (min G.η (1/8)) :=
  ⟨R, G, hV, lt_min G.pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    min_le_left _ _⟩

namespace Setup
variable (A : Setup q m V η)
include A

def tail (hr : ∀ v, β ≤ η * nu m v) : Control q m (tailSet V) β η :=
  tailControl A.R A.G A.cutoff A.pos A.small A.le hr

theorem both :
    ∃ l : ℝ, l ≤ 0 ∧ Nonempty (Control q m univ l η) ∧
      Nonempty (Control q m (tailSet V) l η) := by
  obtain ⟨l, hl, ⟨H⟩⟩ := fullControl A.R A.G A.pos A.small A.le
  exact ⟨l, hl, ⟨H⟩, ⟨A.tail H.rate⟩⟩

theorem core_X :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ} {F : ℝ → Gas} {f : Rep},
      Measurable f → Represents q T F f → ∀ t ∈ Icc 0 T, ∀ᵐ z : Phase,
        |core m V f (t,z)| * Xweight m z.2 ≤ C * ‖F t‖ := by
  obtain ⟨C, hc, he⟩ := core_bound A.R m V
  exact ⟨C, hc, fun {_ _ _} hf hF _ ht =>
    (he hf (norm_nonneg _) (hF.control ht)).mono fun _ h => h.2⟩

/-- Existence, W + Z, uniqueness in the bounded class, and all decay rates
on the same solution. Z is also identified with the full forced series. -/
theorem lemma22 (h : Damping T θ) (x : Gas) (hn : Source q m T N n b) :
    let W := solve q m θ (tailSet V) x n
    let u := solve q m θ univ x n
    let Z := solve q m θ univ 0 (core m V W)
    Mild q m T θ univ x n u ∧
    (∀ g, Mild q m T θ univ x n g → EqAt T g u) ∧
    Mild q m T θ (tailSet V) x n W ∧
    Mild q m T θ univ 0 (core m V W) Z ∧
    EqAt T u (W + Z) ∧
    (∃ U : ℝ → Gas, Represents q T U u ∧ ∃ M, ∀ t ∈ Icc 0 T, ‖U t‖ ≤ M) ∧
    (∃ P : ℝ → Gas, Represents q T P W ∧
      ∀ β : ℝ, 0 ≤ β → (∀ v, β ≤ η * nu m v) → ∀ t ∈ Icc 0 T,
        ‖P t‖ ≤ (weight β t 0 * ‖x‖ + past β t N) / η) := by
  intro W u Z
  obtain ⟨l, _, ⟨H⟩, ⟨L⟩⟩ := A.both
  have hu := solve_mild H h x hn.star
  have hw := solve_mild L h x hn.star
  obtain ⟨a, ha⟩ := hw.1
  obtain ⟨d, hd⟩ := core_star A.R m V ha
  have hz := solve_mild H h 0 hd
  refine ⟨hu, fun _ hg => hg.unique hu H h, hw, hz, ?_, ?_, ?_⟩
  · have he := (correction H L h hu hw).unique hz H h
    intro t ht
    filter_upwards [he t ht] with z hZ
    exact sub_eq_iff_eq_add'.mp hZ
  · obtain ⟨M, hm⟩ := hu.1
    obtain ⟨U, hU, hM⟩ := hm.pack
    exact ⟨U, hU, M, hM⟩
  · obtain ⟨P, hP, _⟩ := ha.pack
    exact ⟨P, hP, fun _ hβ hr _ ht => W_estimate (A.tail hr) hβ h hn hP ht⟩

/-- A common bound and a.e. convergence at each time, for the whole sequence.
The time-dependent subsequence in (iii) may therefore be chosen as the identity. -/
theorem convergence {X : ℕ → Gas} {p : ℕ → Rep}
    (h : Damping T θ) (hx : ‖x‖ ≤ a) (hX : ∀ i, ‖X i‖ ≤ a)
    (hn : Star q m T n b) (hp : ∀ i, Star q m T (p i) b)
    (ex : ∀ᵐ z, Tendsto (fun i => density q (X i) z) atTop (𝓝 (density q x z)))
    (en : Lim T p n) :
    let W := fun i => solve q m θ (tailSet V) (X i) (p i)
    let u := fun i => solve q m θ univ (X i) (p i)
    Lim T W (solve q m θ (tailSet V) x n) ∧ Lim T u (solve q m θ univ x n) ∧
      ∃ M, ∀ i, Bound q 0 T (W i) M ∧ Bound q 0 T (u i) M := by
  obtain ⟨l, _, ⟨H⟩, ⟨L⟩⟩ := A.both
  exact ⟨solve_limit L h hX hx hp hn ex en, solve_limit H h hX hx hp hn ex en,
    _, fun i => ⟨(solve_bound L h (hX i) ((hp i).budget l)).reweight 0,
      (solve_bound H h (hX i) ((hp i).budget l)).reweight 0⟩⟩

end Setup

end ExactFluid.LinearSource
end
