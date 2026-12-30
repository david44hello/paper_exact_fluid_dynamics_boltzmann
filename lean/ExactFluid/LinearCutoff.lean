-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearTransport

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! ## Contraction for the torus and a velocity cutoff -/

variable {θ : ℝ → ℝ} {f g n : Rep} {S : Set Velocity}

def applyK (m : Maxwell) (S : Set Velocity) (f : Rep) : Rep := fun u =>
  S.indicator (K m (fun w => f (u.1,u.2.1,w))) u.2.2

theorem applyK_meas (m : Maxwell) (hs : MeasurableSet S) (hf : Measurable f) :
    Measurable (applyK m S f) := by
  let : SFinite uniformSphere := sphere_sfinite
  have hr : Measurable (fun u : ℝ × Phase =>
      collisionRate (fun w => f (u.1,u.2.1,w)) u.2.2) := by
    unfold collisionRate
    apply integral_meas
    unfold Function.uncurry
    exact (by fun_prop : Measurable (fun a : (ℝ × Phase) × Velocity => ‖a.1.2.2 - a.2‖)).mul
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  have hg : Measurable (fun u : ℝ × Phase =>
      gain m.value (fun w => f (u.1,u.2.1,w)) u.2.2) := by
    unfold gain
    apply Measurable.const_mul
    apply integral_meas
    unfold Function.uncurry
    apply integral_meas
    unfold Function.uncurry
    change Measurable (fun u : ((ℝ × Phase) × Velocity) × Direction =>
      kernel m.value (fun w => f (u.1.1.1,u.1.1.2.1,w)) u.1.1.2.2 u.1.2 u.2)
    unfold Rep at f
    unfold kernel
    fun_prop
  unfold applyK
  simp only [indicator, K_eq]
  exact Measurable.ite (hs.preimage measurable_snd.snd)
    ((hg.const_mul 2).sub (((measurable_maxwell m).comp measurable_snd.snd).mul hr)) measurable_const

def ratio (η : ℝ) := (1 - 2*η) / (1 - η)

/-- β may also be negative. This permits the full kernel on finite windows. -/
structure Control (q : ℝ) (m : Maxwell) (S : Set Velocity) (β η : ℝ) where
  R : R1 q
  set : MeasurableSet S
  pos : 0 < η
  small : η < 1 / 4
  rate : ∀ v, β ≤ η * nu m v
  estimate : ∀ {g a}, 0 ≤ a → Weighted q a g → ∀ᵐ v : Velocity,
    |S.indicator (K m g) v| * poly q v ≤ (nu m v - β) * (ratio η * a)

namespace Control
variable (H : Control q m S β η)
include H

theorem nonneg : 0 ≤ ratio η := by
  unfold ratio
  exact div_nonneg (by linarith [H.small]) (by linarith [H.small])

theorem lt_one : ratio η < 1 := by
  unfold ratio
  exact (div_lt_iff₀ (by linarith [H.small] : 0 < 1-η)).mpr (by linarith [H.pos])

theorem force (hf : Bound q β T f a) : Force q m β T (applyK m S f) (ratio η * a) := by
  have hm := applyK_meas m H.set hf.meas
  refine ⟨hm, mul_nonneg H.nonneg hf.nn, fun t ht => ?_⟩
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    weight β T t * (|applyK m S f (t,z)| * poly q z.2) ≤ (nu m z.2 - β) * (ratio η * a))
    (measurableSet_le
      (((hm.comp (measurable_const.prodMk measurable_id)).abs.mul
        ((measurable_poly q).comp measurable_snd)).const_mul _)
      ((((measurable_nu m).comp measurable_snd).sub_const β).mul_const _))).mpr
  filter_upwards [hf.slice (show t ∈ Icc 0 T from ⟨ht.1.le,ht.2.le⟩)] with x hx
  have hw := weight_pos β T t
  filter_upwards [H.estimate (div_nonneg hf.nn hw.le) hx] with v hv
  refine (mul_le_mul_of_nonneg_left hv hw.le).trans_eq ?_
  field_simp

theorem sub (hf : Bound q β T f a) (hg : Bound q β T g b) :
    EqAt T (applyK m S (f-g)) (applyK m S f - applyK m S g) := by
  intro t ht
  have hm := applyK_meas m H.set (hf.sub hg).meas
  have hm' := (applyK_meas m H.set hf.meas).sub (applyK_meas m H.set hg.meas)
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    applyK m S (f-g) (t,z) = (applyK m S f - applyK m S g) (t,z))
    (measurableSet_eq_fun (hm.comp (measurable_const.prodMk measurable_id))
      (hm'.comp (measurable_const.prodMk measurable_id)))).mpr
  filter_upwards [hf.slice ht, hg.slice ht] with x hx hy
  filter_upwards [K_sub (m := m) H.R hx hy] with v hv
  by_cases h : v ∈ S
  · simp only [applyK, indicator_of_mem h, Pi.sub_apply]
    exact hv
  · simp [applyK, h]

theorem limit {F : ℕ → Rep} (hf : ∀ i, Bound q β T (F i) a)
    (hg : Bound q β T g a) (he : Lim T F g) :
    Lim T (fun i => applyK m S (F i)) (applyK m S g) := by
  intro t ht
  have hm {u : Rep} (hu : Measurable u) : Measurable (fun z => applyK m S u (t,z)) :=
    (applyK_meas m H.set hu).comp (measurable_const.prodMk measurable_id)
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase => Tendsto
    (fun i => applyK m S (F i) (t,z)) atTop (𝓝 (applyK m S g (t,z))))
    (measurableSet_tendsto_fun (fun i => hm (hf i).meas) (hm hg.meas))).mpr
  filter_upwards [ae_all_iff.mpr fun i => (hf i).slice ht, hg.slice ht,
    Measure.ae_ae_of_ae_prod (he t ht)] with x hx hy hl
  filter_upwards [K_limit (m := m) H.R (div_nonneg hg.nn (weight_pos _ _ _).le) hx hy hl]
    with v hv
  by_cases h : v ∈ S
  · simp only [applyK, indicator_of_mem h]
    exact hv
  · simp [applyK, h]

end Control


theorem high_ratio (hη : 0 < η) (hs : η < 1/4) (hr : ∀ v, β ≤ η * nu m v)
    (v : Velocity) (ha : 0 ≤ a) :
    (1 - 2*η) * nu m v * a ≤ (nu m v - β) * (ratio η * a) := by
  have h : (1 - η) * nu m v ≤ nu m v - β := by linarith [hr v]
  have hd : 0 < 1-η := by linarith
  have hp : 0 ≤ ratio η := div_nonneg (by linarith) hd.le
  apply le_trans _ (mul_le_mul_of_nonneg_right h (mul_nonneg hp ha))
  unfold ratio
  exact le_of_eq (by field_simp)

def tailSet (V : ℝ) : Set Velocity := {v | V ≤ ‖v‖}

theorem tail_meas (V : ℝ) : MeasurableSet (tailSet V) :=
  measurableSet_le measurable_const measurable_id.norm

def tailControl (R : R1 q) (G : GainLarge q m) (hV : G.V < V)
    (hp : 0 < η) (hs : η < 1/4) (hη : η ≤ G.η) (hr : ∀ v, β ≤ η * nu m v) :
    Control q m (tailSet V) β η where
  R := R
  set := tail_meas V
  pos := hp
  small := hs
  rate := hr
  estimate := by
    intro g a ha hg
    filter_upwards [high R G ha hg] with v hv
    refine le_trans ?_ (high_ratio hp hs hr v ha)
    have hn := (frequency m).nu_pos v
    by_cases h : v ∈ tailSet V
    · rw [indicator_of_mem h]
      exact (hv (hV.trans_le h)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hn.le) ha)
    · rw [indicator_of_notMem h, abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by linarith) hn.le) ha

/-- Absorb Kc in a growing exponential. This proves uniqueness on an arbitrary
finite window in one step, even if the X decay estimate is unavailable. -/
theorem fullControl (R : R1 q) (G : GainLarge q m)
    (hp : 0 < η) (hs : η < 1/4) (hη : η ≤ G.η) :
    ∃ l : ℝ, l ≤ 0 ∧ Nonempty (Control q m univ l η) := by
  obtain ⟨d, hd, hD⟩ := low R m G.V
  have hρ : 0 < ratio η := div_pos (by linarith) (by linarith)
  let l := -(d / ratio η)
  have hl : l ≤ 0 := neg_nonpos.mpr (div_nonneg hd hρ.le)
  have hr (v) := hl.trans (mul_nonneg hp.le ((frequency m).nu_pos v).le)
  refine ⟨l, hl, ⟨R, MeasurableSet.univ, hp, hs, hr, ?_⟩⟩
  intro g a ha hg
  filter_upwards [high R G ha hg, hD ha hg] with v hv hw
  rw [indicator_of_mem (mem_univ v)]
  rcases le_or_gt ‖v‖ G.V with h | h
  · refine (hw h).trans ?_
    calc
      _ = (-l) * (ratio η * a) := by unfold l; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [(frequency m).nu_pos v])
        (mul_nonneg hρ.le ha)
  · refine (hv h).trans (le_trans ?_ (high_ratio hp hs hr v ha))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ((frequency m).nu_pos v).le) ha


def step (m : Maxwell) (θ : ℝ → ℝ) (S : Set Velocity) (f : Rep) := D m θ (applyK m S f)

namespace Control
variable (H : Control q m S β η) (h : Damping T θ)
include H h

theorem step_bound (hf : Bound q β T f a) : Bound q β T (step m θ S f) (ratio η * a) :=
  (H.force hf).transport h

theorem step_lim {F : ℕ → Rep} (hf : ∀ i, Bound q β T (F i) a)
    (hg : Bound q β T g a) (he : Lim T F g) :
    Lim T (fun i => step m θ S (F i)) (step m θ S g) :=
  D_limit h (fun i => H.force (hf i)) (H.force hg).meas (H.limit hf hg he)

theorem step_sub (hf : Bound q β T f a) (hg : Bound q β T g b) :
    EqAt T (step m θ S (f-g)) (step m θ S f - step m θ S g) := by
  have e := D_congr (m := m) (θ := θ) (H.sub hf hg) (H.force (hf.sub hg)).meas
    ((H.force hf).meas.sub (H.force hg).meas)
  intro t ht
  filter_upwards [e t ht, D_sub h (H.force hf) (H.force hg) t ht] with z hz hw
  exact hz.trans hw

theorem step_add (hf : Bound q β T f a) (hg : Bound q β T g b) :
    EqAt T (step m θ S (f+g)) (step m θ S f + step m θ S g) := by
  have e := H.step_sub h (hf.add hg) hg
  rw [add_sub_cancel_right] at e
  intro t ht
  filter_upwards [e t ht] with z hz
  exact (sub_eq_iff_eq_add.mp hz.symm)

theorem unique (hf : Bound q β T f a) (hg : Bound q β T g b)
    (ef : EqAt T f (n + step m θ S f)) (eg : EqAt T g (n + step m θ S g)) :
    EqAt T f g := by
  have e : EqAt T (step m θ S (f-g)) (f-g) := by
    intro t ht
    filter_upwards [H.step_sub h hf hg t ht, ef t ht, eg t ht] with z hz hv hw
    simp only [hz, Pi.sub_apply, hv, hw, Pi.add_apply, add_sub_add_left_eq_sub]
  have hb (i : ℕ) : Bound q β T (f-g) (ratio η ^ i * (a+b)) := by
    induction i with
    | zero => simpa using hf.sub hg
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (H.step_bound h ih).congr (hf.sub hg).meas e
  intro t ht
  filter_upwards [ae_all_iff.mpr fun i => (hb i).le t ht] with z hz
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one H.nonneg H.lt_one).mul_const (a+b)
  have h0 := ge_of_tendsto' lim hz
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left
    (nonpos_of_mul_nonpos_right h0 (weight_pos _ _ _)) (poly_pos _ _)))

end Control

end ExactFluid.LinearSource
end
