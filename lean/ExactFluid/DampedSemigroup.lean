-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedGrad
public import ExactFluid.DampedSeries

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Restart, uniqueness and independence of the chosen Borel versions. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {s t T A B M : ℝ} {g : Density}

theorem flow_comp (a b : ℝ) (z : Point) : flow a (flow b z) = flow (a+b) z := by
  simp only [flow, add_smul]
  congr 1
  abel

theorem Evolution.initial (E : Evolution K) (hg : Measurable g)
    (h : ∀ z, |g z| ≤ A) (z : Point) : E.S g 0 z = g z := by
  simp [E.duhamel g hg ⟨A,h⟩ 0 le_rfl z, flow, weight]

theorem box_bound (E : Evolution K) (hg : Measurable g)
    (h : ∀ z, |g z| ≤ A) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∃ D ≥ (0:ℝ), ∀ r ∈ Icc 0 t, ∀ z, |E.S g (r+s) z| ≤ D := by
  obtain ⟨D,hD⟩ := E.bounded g hg ⟨A,h⟩ (t+s) (by positivity)
  refine ⟨D,(abs_nonneg _).trans (hD 0 ⟨le_rfl,by positivity⟩ (0,0)),fun r hr =>
    hD (r+s) ⟨add_nonneg hr.1 hs,add_le_add_left hr.2 s⟩⟩

def gainTerm (K : Kernel m) (f : ℝ → Density) (t : ℝ) (z : Point) (r : ℝ) :=
  weight (nu m z.2) t r * gainX K (f r) (flow (r-t) z)

theorem term_int (K : Kernel m) {f : ℝ → Density}
    (hf : Measurable (Function.uncurry f)) (ht : 0 ≤ t)
    (hb : ∀ r ∈ Icc 0 t, ∀ z, |f r z| ≤ B) (z : Point) :
    IntervalIntegrable (gainTerm K f t z) volume 0 t := by
  have hp := (abs_nonneg _).trans (hb t ⟨ht,le_rfl⟩ z)
  apply interval_bounded (A := K.L*B) ht
  · exact (show Measurable (weight (nu m z.2) t) by unfold weight; fun_prop).mul
      (gain_meas K hf (by unfold flow; fun_prop))
  · intro r hr
    rw [gainTerm, abs_mul, abs_of_pos (weight_pos _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one
      ((frequency m).nu_pos _).le hr.2)).trans (gain_bound _ hp (hb r hr) _)

/-- Split the original Duhamel integral at s, before changing variables. -/
theorem Evolution.restart (E : Evolution K) (hg : Measurable g) (h : ∀ z, |g z| ≤ A)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (z : Point) :
    E.S g (t+s) z = weight (nu m z.2) t 0 * E.S g s (flow (-t) z) +
      ∫ r in (0:ℝ)..t, gainTerm K (fun r => E.S g (r+s)) t z r := by
  let F := gainTerm K (E.S g) (t+s) z
  obtain ⟨D,hD⟩ := E.bounded g hg ⟨A,h⟩ (t+s) (by positivity)
  have hi : IntervalIntegrable F volume 0 (t+s) :=
    term_int K (E.measurable _ hg ⟨A,h⟩) (add_nonneg ht hs) hD z
  have st : s ≤ t+s := le_add_of_nonneg_left ht
  have ht' := add_nonneg ht hs
  have i₁ : IntervalIntegrable F volume 0 s := hi.mono_set (by
    rw [uIcc_of_le hs, uIcc_of_le ht']; exact Icc_subset_Icc_right st)
  have i₂ : IntervalIntegrable F volume s (t+s) := hi.mono_set (by
    rw [uIcc_of_le st,uIcc_of_le ht']; exact Icc_subset_Icc_left hs)
  have hw (r : ℝ) : weight (nu m z.2) (t+s) r =
      weight (nu m z.2) t 0 * weight (nu m (flow (-t) z).2) s r := by
    simp only [weight,flow,← Real.exp_add]
    ring_nf
  have hF (r : ℝ) : F r = weight (nu m z.2) t 0 * gainTerm K (E.S g) s (flow (-t) z) r := by
    unfold F gainTerm
    rw [hw, flow_comp, show r-s + -t = r-(t+s) by ring, mul_assoc]
  have hu : (∫ r in s..t+s, F r) =
      ∫ r in (0:ℝ)..t, gainTerm K (fun u => E.S g (u+s)) t z r := by
    have he := intervalIntegral.integral_comp_add_right (a := 0) (b := t) F s
    rw [zero_add] at he
    rw [← he]
    simp only [F, gainTerm, weight, add_sub_add_right_eq_sub]
  rw [E.duhamel g hg ⟨A,h⟩ (t+s) ht' z, E.duhamel g hg ⟨A,h⟩ s hs (flow (-t) z)]
  change weight _ _ _ * g _ + (∫ r in (0:ℝ)..t+s, F r) =
    weight _ _ _ * (weight _ _ _ * g _ +
      (∫ r in (0:ℝ)..s, gainTerm K (E.S g) s (flow (-t) z) r)) + _
  rw [← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,hu,
    flow_comp,show -s + -t = -(t+s) by ring,hw 0,mul_add, ← mul_assoc,
    ← intervalIntegral.integral_const_mul,← add_assoc]
  simp_rw [hF]

theorem gain_diff (K : Kernel m) {f g : Density} (hf : Measurable f) (hg : Measurable g)
    (ha : ∀ p, |f p| ≤ A) (hb : ∀ p, |g p| ≤ B)
    (hM : 0 ≤ M) (h : ∀ p, |f p-g p| ≤ M) (z : Point) :
    |gainX K f z - gainX K g z| ≤ K.L * M := by
  have hi := integrable_product (K.integrable z.2) (K.meas_row z.2)
    (show Measurable (fun w => f (z.1,w)) from hf.comp (measurable_const.prodMk measurable_id))
    (fun w => ha (z.1,w))
  have hj := integrable_product (K.integrable z.2) (K.meas_row z.2)
    (show Measurable (fun w => g (z.1,w)) from hg.comp (measurable_const.prodMk measurable_id))
    (fun w => hb (z.1,w))
  unfold gainX
  rw [← integral_sub hi hj]
  simp_rw [← mul_sub]
  exact row_bound (K.integrable _) (K.row _) hM (fun w => h _)

theorem gainTerm_diff (K : Kernel m) {f h : ℝ → Density}
    (hf : Measurable (Function.uncurry f)) (hh : Measurable (Function.uncurry h))
    (ht : 0 ≤ t)
    (ha : ∀ r ∈ Icc 0 t, ∀ z, |f r z| ≤ A) (hb : ∀ r ∈ Icc 0 t, ∀ z, |h r z| ≤ B)
    (hM : 0 ≤ M)
    (hm : ∀ r ∈ Icc 0 t, ∀ z, Real.exp (-(2*K.L)*r) * |f r z - h r z| ≤ M) (z : Point) :
    Real.exp (-(2*K.L)*t) *
      |(∫ r in (0:ℝ)..t, gainTerm K f t z r) - ∫ r in (0:ℝ)..t, gainTerm K h t z r| ≤ M/2 := by
  have hL := K.pos
  rw [← intervalIntegral.integral_sub (term_int _ hf ht ha _) (term_int _ hh ht hb _)]
  refine (time_single ht (by positivity : 0 < 2*K.L)
    (by positivity : 0 ≤ K.L*M) ?_).trans_eq (by field_simp)
  intro r hr
  unfold gainTerm
  rw [← mul_sub,abs_mul,abs_of_pos (weight_pos _ _ _)]
  have hd := gain_diff K (f := f r) (g := h r)
    (hf.comp (measurable_const.prodMk measurable_id)) (hh.comp (measurable_const.prodMk measurable_id))
    (ha r hr) (hb r hr) (by positivity : 0 ≤ Real.exp (- -(2*K.L)*r) * M)
    (fun p => unboost (hm r hr p)) (flow (r-t) z)
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
    (weight_le_one ((frequency m).nu_pos _).le hr.2)).trans hd) (Real.exp_pos _).le).trans_eq
  rw [weight,show -(2*K.L)*(t-r) = -(2*K.L)*t + - -(2*K.L)*r by ring,Real.exp_add]
  ring

theorem Evolution.add (E : Evolution K) (hg : Measurable g) (h : ∀ z, |g z| ≤ A)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (z : Point) :
    E.S g (t+s) z = E.S (E.S g s) t z := by
  let f := fun r => E.S g (r+s)
  let u := E.S (E.S g s)
  obtain ⟨C,hC⟩ := E.bounded g hg ⟨A,h⟩ s hs
  have hc := hC s ⟨hs,le_rfl⟩
  have mg := meas_orbit E hg h s
  have mf : Measurable (Function.uncurry f) :=
    (E.measurable _ hg ⟨A,h⟩).comp ((measurable_fst.add_const s).prodMk measurable_snd)
  have mu : Measurable (Function.uncurry u) := E.measurable _ mg ⟨C,hc⟩
  obtain ⟨B,_,hf⟩ := box_bound E hg h ht hs
  obtain ⟨D,hu⟩ := E.bounded _ mg ⟨C,hc⟩ t ht
  let q := fun r p => Real.exp (-(2*K.L)*r) * |f r p - u r p|
  let S := {a | ∃ r ∈ Icc 0 t, ∃ p, q r p = a}
  let M := sSup S
  have hbd : BddAbove S := by
    refine ⟨B+D,?_⟩
    rintro _ ⟨r,hr,p,rfl⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by have := K.pos; linarith) hr.1))).trans
      ((abs_sub _ _).trans (add_le_add (hf r hr p) (hu r hr p)))
  have hle (r : ℝ) (hr : r ∈ Icc 0 t) (p : Point) : q r p ≤ M :=
    le_csSup hbd ⟨r,hr,p,rfl⟩
  have ht' := hle t ⟨ht,le_rfl⟩ z
  have hM := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans ht'
  have hhalf : M ≤ M/2 := by
    apply csSup_le (show S.Nonempty from ⟨q t z,t,⟨ht,le_rfl⟩,z,rfl⟩)
    rintro _ ⟨r,hr,p,rfl⟩
    unfold q f u
    rw [E.restart hg h hr.1 hs p,E.duhamel _ mg ⟨C,hc⟩ r hr.1 p,add_sub_add_left_eq_sub]
    exact gainTerm_diff K mf mu hr.1 (fun a ha => hf _ ⟨ha.1,ha.2.trans hr.2⟩)
      (fun a ha => hu _ ⟨ha.1,ha.2.trans hr.2⟩) hM
      (fun a ha => hle _ ⟨ha.1,ha.2.trans hr.2⟩) p
  have hn : q t z ≤ 0 := ht'.trans (by linarith)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hn (Real.exp_pos _)))

theorem gain_congr (K : Kernel m) {g h : Density} (hg : Measurable g) (hh : Measurable h)
    (he : g =ᵐ[volume] h) : gainX K g =ᵐ[volume] gainX K h := by
  have hm {u : Density} (hu : Measurable u) : Measurable (gainX K u) :=
    gain_meas K (g := fun _ : Point => u) (hu.comp measurable_snd) measurable_id
  apply ae_eq_of_slices (hm hg) (hm hh)
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  filter_upwards with v
  unfold gainX
  apply integral_congr_ae
  filter_upwards [hx] with w hw
  exact congrArg (K.k v w * ·) hw

theorem term_congr (K : Kernel m) {g h : Density} (hg : Measurable g) (hh : Measurable h)
    (he : g =ᵐ[volume] h) (n : ℕ) (t : ℝ) :
    term K g n t =ᵐ[volume] term K h n t := by
  induction n generalizing t with
  | zero =>
    filter_upwards [ae_flow hg hh he (-t)] with z hz
    exact congrArg (weight (nu m z.2) t 0 * ·) hz
  | succ n ih =>
    have hm {u : Density} (hu : Measurable u) :
        Measurable (fun a : ℝ × Point => gainX K (term K u n a.1) (flow (a.1-t) a.2)) :=
      gain_meas K (g := fun a : ℝ × Point => term K u n a.1)
        ((term_slice K hu n).comp (measurable_fst.fst.prodMk measurable_snd))
        (by unfold flow; fun_prop)
    have hy {u : Density} (hu : Measurable u) (r : ℝ) : Measurable (term K u n r) :=
      (term_slice K hu n).comp (measurable_const.prodMk measurable_id)
    have hx {u : Density} (hu : Measurable u) (r : ℝ) : Measurable (gainX K (term K u n r)) :=
      gain_meas K (g := fun _ : Point => term K u n r)
        ((hy hu r).comp measurable_snd) measurable_id
    have hs : ∀ᵐ z : Point, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) t),
        gainX K (term K g n r) (flow (r-t) z) =
          gainX K (term K h n r) (flow (r-t) z) := by
      apply (Measure.ae_ae_comm (p := fun r z => gainX K (term K g n r) (flow (r-t) z) =
        gainX K (term K h n r) (flow (r-t) z)) (measurableSet_eq_fun (hm hg) (hm hh))).mp
      filter_upwards with r
      exact ae_flow (hx hg r) (hx hh r) (gain_congr _ (hy hg r) (hy hh r) (ih r)) (r-t)
    filter_upwards [hs] with z hz
    simp only [term]
    apply integral_congr_ae
    filter_upwards [hz] with r hr
    rw [hr]

theorem solution_congr (K : Kernel m) {g h : Density} (hg : Measurable g) (hh : Measurable h)
    (he : g =ᵐ[volume] h) (t : ℝ) :
    solution K g t =ᵐ[volume] solution K h t := by
  filter_upwards [ae_all_iff.mpr (fun n => term_congr K hg hh he n (max 0 t))] with z hz
  exact tsum_congr hz

/-- The canonical propagator. Its input and output are physical densities. -/
def S₁ (K : Kernel m) : Propagator := propagator (evolution K)

theorem S₁_zero (K : Kernel m) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᵐ z : Point, |g z| * Xweight m z.2 ≤ D) : S₁ K 0 g =ᵐ[volume] g := by
  filter_upwards [datum_ae m g] with z hz
  rw [S₁,propagator,(evolution K).initial (measurable_datum _ hg) (datum_bound hD h)]
  exact hz

theorem S₁_congr (K : Kernel m) {h : Density} (hg : Measurable g) (hh : Measurable h)
    (he : g =ᵐ[volume] h) (t : ℝ) : S₁ K t g =ᵐ[volume] S₁ K t h := by
  have hd : datum m g =ᵐ[volume] datum m h := by
    filter_upwards [datum_ae m g, datum_ae m h, he] with z hu hv hz
    exact mul_left_cancel₀ (gaussian_pos _ _).ne' (hu.trans (hz.trans hv.symm))
  filter_upwards [solution_congr K (measurable_datum m hg) (measurable_datum m hh) hd t] with z hz
  exact congrArg (gaussian m z.2 * ·) hz

theorem S₁_add (K : Kernel m) (hg : Measurable g) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᵐ z : Point, |g z| * Xweight m z.2 ≤ D) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    S₁ K (t+s) g =ᵐ[volume] S₁ K t (S₁ K s g) := by
  have mg := measurable_datum m hg
  have hb := datum_bound hD h
  have mu := meas_orbit (evolution K) mg hb s
  have mh : Measurable (S₁ K s g) := ((gaussian_meas m).comp measurable_snd).mul mu
  have he : (evolution K).S (datum m g) s =ᵐ[volume] datum m (S₁ K s g) := by
    filter_upwards [datum_ae m (S₁ K s g)] with z hz
    exact mul_left_cancel₀ (gaussian_pos m z.2).ne' hz.symm
  filter_upwards [solution_congr K mu (measurable_datum _ mh) he t] with z hz
  rw [S₁,propagator,(evolution K).add mg hb ht hs]
  exact congrArg (gaussian m z.2 * ·) hz

end
end ExactFluid.DampedCore
