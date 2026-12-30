-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearIteration

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Data, sources and construction of the mild solution -/

variable {θ : ℝ → ℝ} {f g n : Rep} {x : Gas} {S : Set Velocity} {B : ℝ}

theorem gas_le (x : Gas) : ∀ᵐ z : Phase, |x z| ≤ ‖x‖ := by
  rw [Lp.norm_def, toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top (Lp.memLp x)

/-- A common starred bound for the source, in physical coordinates. -/
structure Star (q : ℝ) (m : Maxwell) (T : ℝ) (n : Rep) (b : ℝ) : Prop where
  meas : Measurable n
  nn : 0 ≤ b
  le : ∀ s ∈ Icc 0 T, ∀ᵐ z : Phase, |n (s,z)| * poly q z.2 ≤ nu m z.2 * b

/-- The bound needed at one terminal time. In particular B can be zero at t=0. -/
structure Budget (q : ℝ) (m : Maxwell) (β T : ℝ) (n : Rep) (B : ℝ) : Prop where
  meas : Measurable n
  nn : 0 ≤ B
  le : ∀ s ∈ Ioo 0 T, ∀ᵐ z : Phase,
    weight β T s * (|n (s,z)| * poly q z.2) ≤ nu m z.2 * B

theorem Damping.restrict (h : Damping T θ) {t : ℝ} (ht : t ≤ T) : Damping t θ :=
  ⟨h.meas, fun s hs => h.nn s ⟨hs.1, hs.2.trans ht⟩,
    h.bounded.imp fun _ hM s hs => hM s ⟨hs.1, hs.2.trans ht⟩⟩

theorem Star.budget (hn : Star q m T n b) (β : ℝ) :
    Budget q m β T n (Real.exp (|β| * T) * b) := by
  refine ⟨hn.meas, mul_nonneg (Real.exp_pos _).le hn.nn, fun s hs => ?_⟩
  filter_upwards [hn.le s ⟨hs.1.le,hs.2.le⟩] with z hz
  have hw : weight β T s ≤ Real.exp (|β| * T) :=
    Real.exp_le_exp.mpr (mul_le_mul (neg_le_abs β) (sub_le_self _ hs.1.le)
      (sub_nonneg.mpr hs.2.le) (abs_nonneg _))
  rw [mul_left_comm (nu _ _)]
  exact mul_le_mul hw hz (mul_nonneg (abs_nonneg _) (poly_pos _ _).le) (Real.exp_pos _).le

theorem Budget.force (hn : Budget q m β T n B) (H : Control q m S β η) :
    Force q m β T n (B / (1-η)) := by
  have hd : 0 < 1-η := by linarith [H.small]
  refine ⟨hn.meas, div_nonneg hn.nn hd.le, fun s hs => ?_⟩
  filter_upwards [hn.le s hs] with z hz
  apply hz.trans
  rw [← mul_div_assoc, le_div_iff₀ hd]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [H.rate z.2]) hn.nn

def initial (q : ℝ) (m : Maxwell) (θ : ℝ → ℝ) (x : Gas) : Rep := fun u =>
  damp θ u.1 0 * weight (nu m u.2.2) u.1 0 * density q x (SlowGas.flow (-u.1) u.2)

def free (q : ℝ) (m : Maxwell) (θ : ℝ → ℝ) (x : Gas) (n : Rep) :=
  initial q m θ x + D m θ n

/-- No choice of cutoff-dependent representative is used in the series. -/
def solve (q : ℝ) (m : Maxwell) (θ : ℝ → ℝ) (S : Set Velocity) (x : Gas) (n : Rep) :=
  series m θ S (free q m θ x n)

def Mild (q : ℝ) (m : Maxwell) (T : ℝ) (θ : ℝ → ℝ) (S : Set Velocity)
    (x : Gas) (n f : Rep) : Prop :=
  (∃ a, Bound q 0 T f a) ∧ EqAt T f (free q m θ x n + step m θ S f)

theorem initial_bound (H : Control q m S β η) (h : Damping T θ) (hx : ‖x‖ ≤ a) :
    Bound q β T (initial q m θ x) (weight β T 0 * a) := by
  have ha := (norm_nonneg x).trans hx
  refine ⟨?_, mul_nonneg (weight_pos _ _ _).le ha, fun t ht => ?_⟩
  · exact (((damp_meas h.meas).comp (measurable_fst.prodMk measurable_const)).mul
      (show Measurable (fun p : ℝ × Phase => weight (nu m p.2.2) p.1 0) by
        unfold weight; fun_prop)).mul
      ((SlowGas.measurable_density q x).comp (flow_meas.comp (measurable_fst.neg.prodMk measurable_snd)))
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae (gas_le x)] with z hz
  have hr : β ≤ nu m z.2 := (H.rate z.2).trans
    (mul_le_of_le_one_left ((frequency m).nu_pos _).le (by linarith [H.small]))
  let y := SlowGas.flow (-t) z
  have hd : |density q x y| * poly q z.2 ≤ a := by
    change |x y / poly q z.2| * poly q z.2 ≤ a
    rw [abs_div, abs_of_pos (poly_pos _ _), div_mul_cancel₀ _ (poly_pos _ _).ne']
    exact hz.trans hx
  simp only [initial, abs_mul, abs_of_pos (show 0 < damp θ t 0 from Real.exp_pos _),
    abs_of_pos (weight_pos _ _ _)]
  rw [mul_assoc (_ * _) (|density _ _ _|), ← mul_assoc (weight β T t),
    mul_left_comm (weight β T t) (damp θ t 0), weight_shift]
  exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (show 0 ≤ damp θ t 0 from (Real.exp_pos _).le)
    (mul_nonneg (weight_pos _ _ _).le (weight_pos _ _ _).le))).trans
    (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left
      (mul_nonneg (weight_pos _ _ _).le (weight_pos _ _ _).le)
      (h.le_one le_rfl ht.2)).trans (mul_le_of_le_one_left (weight_pos _ _ _).le
      (weight_le_one (sub_nonneg.mpr hr) ht.1))) ha)

theorem free_bound (H : Control q m S β η) (h : Damping T θ)
    (hx : ‖x‖ ≤ a) (hn : Budget q m β T n B) :
    Bound q β T (free q m θ x n) ((weight β T 0 * a + B) / (1-η)) := by
  refine ((initial_bound H h hx).add ((hn.force H).transport h)).mono ?_
  rw [add_div]
  exact add_le_add_left (le_div_iff₀ (by linarith [H.small] : 0 < 1-η) |>.mpr
    (mul_le_of_le_one_right (mul_nonneg (weight_pos _ _ _).le ((norm_nonneg _).trans hx))
      (sub_le_self _ H.pos.le))) _

theorem solve_bound (H : Control q m S β η) (h : Damping T θ)
    (hx : ‖x‖ ≤ a) (hn : Budget q m β T n B) :
    Bound q β T (solve q m θ S x n) ((weight β T 0 * a + B) / η) :=
  H.series_bound h (add_nonneg (mul_nonneg (weight_pos _ _ _).le
    ((norm_nonneg _).trans hx)) hn.nn) (free_bound H h hx hn)

theorem solve_mild (H : Control q m S β η) (h : Damping T θ) (x : Gas)
    (hn : Star q m T n b) : Mild q m T θ S x n (solve q m θ S x n) := by
  have hb := hn.budget β
  exact ⟨⟨_, (solve_bound H h (le_refl ‖x‖) hb).reweight 0⟩,
    H.fixed h (add_nonneg (mul_nonneg (weight_pos _ _ _).le (norm_nonneg x)) hb.nn)
      (free_bound H h (le_refl ‖x‖) hb)⟩

theorem Mild.unique (hf : Mild q m T θ S x n f) (hg : Mild q m T θ S x n g)
    (H : Control q m S β η) (h : Damping T θ) : EqAt T f g := by
  obtain ⟨⟨_, hF⟩, ef⟩ := hf
  obtain ⟨⟨_, hG⟩, eg⟩ := hg
  exact H.unique h (hF.reweight β) (hG.reweight β) ef eg


theorem solve_initial (hf : Mild q m T θ S x n f) (hT : 0 ≤ T) :
    ∀ᵐ z, f (0,z) = density q x z := by
  filter_upwards [hf.2 0 ⟨le_rfl,hT⟩] with z hz
  simpa [free, initial, step, D, damp, SlowGas.flow, travel_zero] using hz

theorem solve_limit (H : Control q m S β η) (h : Damping T θ)
    {X : ℕ → Gas} {N : ℕ → Rep}
    (hX : ∀ i, ‖X i‖ ≤ a) (hx : ‖x‖ ≤ a)
    (hN : ∀ i, Star q m T (N i) b) (hn : Star q m T n b)
    (ex : ∀ᵐ z, Tendsto (fun i => density q (X i) z) atTop (𝓝 (density q x z)))
    (en : Lim T N n) :
    Lim T (fun i => solve q m θ S (X i) (N i)) (solve q m θ S x n) := by
  have hb := hn.budget β
  refine H.series_limit h (add_nonneg (mul_nonneg (weight_pos _ _ _).le
    ((norm_nonneg _).trans hx)) hb.nn)
    (fun i => free_bound H h (hX i) ((hN i).budget β)) (free_bound H h hx hb) ?_
  intro t ht
  filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae ex,
    D_limit h (fun i => ((hN i).budget β).force H) hn.meas en t ht] with z hz hw
  exact (hz.const_mul _).add hw

/-- The pointwise-in-time W estimate, valid for any upper bound on the
discounted source over the strict past. -/
theorem solve_at (H : Control q m S β η) (h : Damping T θ)
    (hT : 0 ≤ T) (x : Gas) (hn : Budget q m β T n B) :
    ∀ᵐ z : Phase, |solve q m θ S x n (T,z)| * poly q z.2 ≤ (weight β T 0 * ‖x‖ + B) / η
    := by
  simpa only [weight_self, one_mul] using
    (solve_bound H h (le_refl ‖x‖) hn).le T ⟨hT, le_rfl⟩


/-- Kc vanishes at and above the chosen cutoff, including the boundary. -/
def core (m : Maxwell) (V : ℝ) (W : Rep) :=
  applyK m univ W - applyK m (tailSet V) W

theorem core_meas (m : Maxwell) (V : ℝ) (hf : Measurable f) : Measurable (core m V f) :=
  (applyK_meas m MeasurableSet.univ hf).sub (applyK_meas m (tail_meas V) hf)

theorem core_eq (m : Maxwell) (V : ℝ) (W : Rep) (t : ℝ) (z : Phase) :
    core m V W (t,z) =
      if ‖z.2‖ < V then K m (fun w => W (t,z.1,w)) z.2 else 0 := by
  by_cases hv : V ≤ ‖z.2‖
  · simp [core, applyK, tailSet, hv, not_lt.mpr hv]
  · simp [core, applyK, tailSet, hv, lt_of_not_ge hv]

theorem core_bound (R : R1 q) (m : Maxwell) (V : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Rep} {a t : ℝ}, Measurable f → 0 ≤ a →
      (∀ᵐ z : Phase, |f (t,z)| * poly q z.2 ≤ a) →
      ∀ᵐ z : Phase, |core m V f (t,z)| * poly q z.2 ≤ C * a ∧
        |core m V f (t,z)| * Xweight m z.2 ≤ C * a := by
  obtain ⟨d, hd, hD⟩ := low R m V
  obtain ⟨c, hc, hC⟩ := Xweight_compact m V
  refine ⟨d * max 1 c, mul_nonneg hd (le_max_of_le_left zero_le_one), ?_⟩
  intro f a t hf ha he
  have hm : Measurable (fun z => |core m V f (t,z)|) :=
    ((core_meas m V hf).comp (measurable_const.prodMk measurable_id)).abs
  have hp : ∀ᵐ z : Phase, |core m V f (t,z)| * poly q z.2 ≤ d * a := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
      |core m V f (t,z)| * poly q z.2 ≤ d * a) (measurableSet_le
        (hm.mul ((measurable_poly q).comp measurable_snd)) measurable_const)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
    have hw : Weighted q a (fun w => f (t,x,w)) :=
      ⟨hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)), hx⟩
    filter_upwards [hD ha hw] with v hv
    rw [core_eq]
    split
    · exact hv (by assumption : ‖v‖ < V).le
    · rw [abs_zero, zero_mul]
      exact mul_nonneg hd ha
  filter_upwards [hp] with z hz
  rw [mul_right_comm d]
  refine ⟨hz.trans (le_mul_of_one_le_right (mul_nonneg hd ha) (le_max_left _ _)), ?_⟩
  by_cases h : ‖z.2‖ < V
  · have hp' : 1 ≤ poly q z.2 := Real.one_le_rpow
      (Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖z.2‖])) (by linarith [R.exponent])
    exact mul_le_mul ((le_mul_of_one_le_right (abs_nonneg _) hp').trans hz)
      ((hC z.2 h.le).trans (le_max_right _ _)) (Xweight_pos _ _).le (mul_nonneg hd ha)
  · rw [core_eq, ite_eq_right h, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hd ha) (le_max_of_le_left zero_le_one)

theorem Star.of_bound (hf : Bound q 0 T f a) (m : Maxwell) :
    Star q m T f (a / (frequency m).c) := by
  have hc := (frequency m).pos
  refine ⟨hf.meas, div_nonneg hf.nn hc.le, fun t ht => ?_⟩
  filter_upwards [hf.le t ht] with z hz
  simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hz
  exact hz.trans (by rw [← mul_div_assoc, le_div_iff₀' hc]; exact
    mul_le_mul_of_nonneg_right ((frequency m).min_rate _) hf.nn)

theorem core_star (R : R1 q) (m : Maxwell) (V : ℝ) (hf : Bound q 0 T f a) :
    ∃ b, Star q m T (core m V f) b := by
  obtain ⟨C, hc, he⟩ := core_bound R m V
  have hb : Bound q 0 T (core m V f) (C * a) := by
    refine ⟨core_meas m V hf.meas, mul_nonneg hc hf.nn, fun t ht => ?_⟩
    have hw := hf.le t ht
    simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hw ⊢
    exact (he hf.meas hf.nn hw).mono fun _ h => h.1
  exact ⟨_, Star.of_bound hb m⟩

/-- Decompose any two solutions with common datum and source. The correction
solves the full equation with the compact source, without any decay assumption. -/
theorem correction (H : Control q m univ β η) (L : Control q m (tailSet V) β η)
    (h : Damping T θ) (hg : Mild q m T θ univ x n g)
    (hf : Mild q m T θ (tailSet V) x n f) :
    Mild q m T θ univ 0 (core m V f) (g - f) := by
  obtain ⟨⟨a, hG⟩, eg⟩ := hg
  obtain ⟨⟨b, hF⟩, ef⟩ := hf
  refine ⟨⟨_, hG.sub hF⟩, fun t ht => ?_⟩
  have hF' := hF.reweight β
  have hk : EqAt T (D m θ (core m V f)) (step m θ univ f - step m θ (tailSet V) f) :=
    D_sub h (H.force hF') (L.force hF')
  filter_upwards [eg t ht, ef t ht, hk t ht, H.step_sub h (hG.reweight β) hF' t ht,
    (flow_preserves (-t)).quasiMeasurePreserving.ae
      (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Phase)))] with z hz hw he hd h0
  simp only [Pi.sub_apply, Pi.add_apply] at *
  rw [hz, hw, hd]
  simp only [free, Pi.add_apply, he]
  have hi : initial q m θ 0 (t,z) = 0 := by
    unfold initial density
    simp only [h0, Pi.zero_apply, zero_div, mul_zero]
  rw [hi]
  ring

end ExactFluid.LinearSource
end
