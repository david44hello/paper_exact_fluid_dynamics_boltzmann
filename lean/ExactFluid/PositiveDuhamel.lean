-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveKernel

@[expose] public section

noncomputable section
namespace ExactFluid.PositiveFlow

open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold
open scoped NNReal ENNReal RealInnerProductSpace
open SlowGas (flow Rep flow_preserves)

variable {q a b c s t : ℝ} {m : Maxwell} {M : Gas}
variable {u v w H K : ℝ → Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {r : Rates} {R d τ T : ℝ}
variable {L : Dynamics r P Gas}

namespace Model
variable {A : Model q m M i P r}


/-! ## The auxiliary constant damping transport
The coefficient depends on velocity but is constant
on each characteristic. The short-time gain for the bounded core comes
from integrating the weight over the actual interval. -/

open Memory (weight weight_pos weight_self weight_le_one)
open MemoryPDE (nu frequency poly poly_pos)
variable (A)

def coeff (R : ℝ) (v : Velocity) := (1 + ‖A.D‖*R) * nu m v + A.κ

theorem coeff_le (hR : 0 ≤ R) (v : Velocity) : nu m v ≤ A.coeff R v := by
  unfold coeff
  have hn := (frequency m).nu_pos v
  rw [add_mul,one_mul]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right A.κnn)

def Damped (R a b : ℝ) (u H : ℝ → Gas) :=
  Transport q m a b u (fun t => H t - A.damp R (u t))

theorem rhs_sub (q : ℝ) (m : Maxwell) (x y : Gas) :
    ∀ᵐ z, rhs q m (x-y) z = rhs q m x z - rhs q m y z := by
  filter_upwards [Lp.coeFn_sub x y] with z hz
  simp only [rhs,density,hz,Pi.sub_apply,sub_div,mul_sub]

theorem damp_eq (R : ℝ) (x : Gas) :
    ∀ᵐ z, rhs q m (A.damp R x) z = A.coeff R z.2 * density q x z := by
  filter_upwards [A.incl x, Lp.coeFn_add ((1 + ‖A.D‖*R) • x) (A.κ • A.J x),
    Lp.coeFn_smul (1 + ‖A.D‖*R) x,Lp.coeFn_smul A.κ (A.J x)] with z hj h₁ h₂ h₃
  simp only [rhs,damp,coeff,density,h₁,h₂,h₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hj ⊢
  linear_combination A.κ * hj



section Scalar
variable {Y j : ℝ → ℝ} {x k p X B C : ℝ}

theorem factor_formula (k : ℝ) (hi : IntervalIntegrable j volume a b)
    (hy : ∀ t ∈ uIcc a b, Y t = x + ∫ s in a..t, j s) :
    Y b = weight k b a * x + ∫ s in a..b, weight k b s * (j s + k * Y s) := by
  let y (s : ℝ) := x + ∫ t in a..s, j t
  have hw : AbsolutelyContinuousOnInterval (weight k b) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold weight; fun_prop)
  have hc : AbsolutelyContinuousOnInterval (fun _ => x) a b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have ha : AbsolutelyContinuousOnInterval y a b :=
    hc.add (hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have he : (∫ s in a..b, weight k b s * (j s + k * Y s)) =
      weight k b b * y b - weight k b a * y a := by
    rw [← hw.integral_deriv_mul_eq_sub ha]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hmem
    have hs' := uIoc_subset_uIcc hmem
    have hd : deriv y s = j s := ((hs hs' a left_mem_uIcc).const_add x).deriv
    rw [hd, (MemoryPDE.exp_derivative k b s).deriv, show Y s = y s from hy s hs']
    ring
  rw [he,weight_self,one_mul,show Y b = y b from hy b right_mem_uIcc,
    show y a = x by simp [y],add_sub_cancel]

theorem scalar_bound (hab : a ≤ b) (hk : 0 ≤ k) (hp : 0 < p)
    (_hB : 0 ≤ B) (hC : 0 ≤ C) (hx : |x| * p ≤ X)
    (hi : IntervalIntegrable j volume a b)
    (hy : ∀ t ∈ Icc a b, Y t = x + ∫ s in a..t, j s)
    (hb : ∀ᵐ s ∂volume.restrict (Icc a b), |j s + k*Y s| * p ≤ k*B+C) :
    |Y b| * p ≤ max X B + (b-a)*C := by
  let f := fun s => weight k b s * (j s + k * Y s)
  have hc : Continuous (fun s => weight k b s * k) := by unfold weight; fun_prop
  have ha : Continuous (fun s => weight k b s * k * B + C) := by unfold weight; fun_prop
  have hI : |∫ s in a..b, f s| * p ≤ (1 - weight k b a)*B + (b-a)*C := by
    rw [← abs_of_pos hp, ← abs_mul, ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ (ha.intervalIntegrable a b)).trans ?_
    · filter_upwards [ae_imp_of_ae_restrict hb] with s hs ht
      unfold f
      rw [Real.norm_eq_abs, abs_mul,abs_mul,abs_of_pos (weight_pos ..),abs_of_pos hp,mul_assoc]
      refine (mul_le_mul_of_nonneg_left (hs (Ioc_subset_Icc_self ht)) (weight_pos ..).le).trans ?_
      rw [mul_add,← mul_assoc]
      exact add_le_add le_rfl (mul_le_of_le_one_left hC (weight_le_one hk ht.2))
    · rw [intervalIntegral.integral_add (show IntervalIntegrable (fun s => weight k b s * k * B) volume a b from (hc.mul continuous_const).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => MemoryPDE.exp_derivative k b s)
          (hc.intervalIntegrable a b), weight_self, intervalIntegral.integral_const,smul_eq_mul]
  rw [factor_formula (Y := Y) (x := x) k hi (by rw [uIcc_of_le hab]; exact hy)]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le).trans
  rw [add_mul,abs_mul,abs_of_pos (weight_pos ..),mul_assoc]
  have h₁ := mul_le_mul_of_nonneg_left (hx.trans (le_max_left X B)) (weight_pos k b a).le
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right X B)
    (sub_nonneg.mpr (weight_le_one hk hab))
  change weight k b a * (|x| * p) + |∫ s in a..b, f s| * p ≤ _
  linarith only [h₁,h₂,hI]

end Scalar

theorem budget_point {A : Model q m M i P r} {x : Gas} {B C : ℝ} (hR : 0 ≤ R)
    (hb : 0 ≤ B) (hx : A.Budget x B C) :
    ∀ᵐ z, |rhs q m x z| * poly q z.2 ≤ A.coeff R z.2 * B + C := by
  obtain ⟨g,hg,he⟩ := hx
  filter_upwards [gas_le g,gas_le (x - A.J g),rhs_sub q m x (A.J g),A.incl g]
    with z h₁ h₂ h₃ h₄
  have eq : rhs q m x z = rhs q m (x-A.J g) z + density q g z := by rw [h₃,h₄,sub_add_cancel]
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos _ _).le).trans
  rw [add_mul]
  have hν := (frequency m).nu_pos z.2
  unfold rhs density poly
  have hp := Real.rpow_pos_of_pos (bracket_pos z.2) q
  rw [abs_mul,abs_of_pos hν,abs_div,abs_div,abs_of_pos hp, mul_assoc,div_mul_cancel₀ _ hp.ne',
    div_mul_cancel₀ _ hp.ne']
  exact add_le_add ((mul_le_mul_of_nonneg_left (h₂.trans he) hν.le).trans
    (mul_le_mul_of_nonneg_right (A.coeff_le hR _) hb)) (h₁.trans hg)

theorem flow_inverse (s : ℝ) (z : Phase) : flow s (flow (-s) z) = z := by
  simp only [flow, SlowGas.travel_time, neg_add_cancel, SlowGas.travel_zero]

theorem field_bound {g : Gas} {f : Phase → ℝ} {b B : ℝ} (hn : 0 ≤ B)
    (he : ∀ᵐ z, f z = density q g z)
    (hb : ∀ᵐ z : Phase, |f (flow b z)| * poly q z.2 ≤ B) : ‖g‖ ≤ B := by
  apply Lp.norm_le_of_ae_bound_top hn
  filter_upwards [(flow_preserves (-b)).quasiMeasurePreserving.ae hb, he] with z hz hw
  change |f (flow b (flow (-b) z))| * poly q z.2 ≤ B at hz
  rw [flow_inverse,hw] at hz
  change |g z / poly q z.2| * poly q z.2 ≤ B at hz
  rw [abs_div,abs_of_pos (poly_pos _ _),
    div_mul_cancel₀ _ (poly_pos _ _).ne'] at hz
  exact hz

def tr (f : Rep) (z : Phase) (s : ℝ) := f s (flow s z)

theorem tr_meas {f : Rep} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × Phase => tr f p.2 p.1) :=
  hf.comp (measurable_fst.prodMk SlowGas.measurable_flow)

theorem along {A : Model q m M i P r} {f j : Rep} {B C : ℝ}
    (hR : 0 ≤ R) (hb : 0 ≤ B) (hf : Measurable (Function.uncurry f))
    (hj : Measurable (Function.uncurry j))
    (hu : ∀ t ∈ Icc a b, ∀ᵐ z, f t z = density q (u t) z)
    (hh : ∀ t ∈ Icc a b, ∀ᵐ z, j t z = rhs q m (H t - A.damp R (u t)) z)
    (he : ∀ t ∈ Icc a b, A.Budget (H t) B C) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Icc a b),
      |tr j z s + A.coeff R z.2 * tr f z s| * poly q z.2 ≤ A.coeff R z.2 * B + C := by
  have hm : MeasurableSet {p : ℝ × Phase |
      |tr j p.2 p.1 + A.coeff R p.2.2 * tr f p.2 p.1| * poly q p.2.2 ≤ A.coeff R p.2.2 * B + C} := by
    have hx := tr_meas hf
    have hy := tr_meas hj
    have hc : Measurable (fun p : ℝ × Phase => A.coeff R p.2.2) := by unfold coeff; fun_prop
    exact measurableSet_le ((hy.add (hc.mul hx)).abs.mul
      ((MemoryPDE.measurable_poly q).comp measurable_snd.snd))
      ((hc.mul measurable_const).add measurable_const)
  refine (Measure.ae_ae_comm (p := fun s (z : Phase) =>
    |tr j z s + A.coeff R z.2 * tr f z s| * poly q z.2 ≤ A.coeff R z.2 * B + C) hm).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hil : ∀ᵐ z, |j s z + A.coeff R z.2 * f s z| * poly q z.2 ≤ A.coeff R z.2 * B + C := by
    filter_upwards [hu s hs,hh s hs,rhs_sub q m (H s) (A.damp R (u s)),
      A.damp_eq R (u s),budget_point hR hb (he s hs)] with z hz hw hr hd hn
    rwa [hw,hr,hd,hz,sub_add_cancel]
  exact (flow_preserves s).quasiMeasurePreserving.ae hil


namespace Damped
variable {A}

theorem sub (h : A.Damped R a b u H) (k : A.Damped R a b v K) :
    A.Damped R a b (u-v) (H-K) := by
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  obtain ⟨g,l,hg,hl,hv,hk,hd⟩ := k
  refine ⟨f-g,j-l,hf.sub hg,hj.sub hl,fun t ht => ?_,fun t ht => ?_,?_⟩
  · filter_upwards [hu t ht,hv t ht,Lp.coeFn_sub (u t) (v t)] with z hz hw hs
    simp only [Pi.sub_apply,density] at *
    rw [hz,hw,hs,sub_div]
  · have heq : (H-K) t - A.damp R ((u-v) t) =
        (H t-A.damp R (u t)) - (K t-A.damp R (v t)) := by
      simp only [Pi.sub_apply,damp,map_sub,smul_sub]
      abel
    dsimp only
    rw [heq]
    filter_upwards [hh t ht,hk t ht,rhs_sub q m (H t-A.damp R (u t)) (K t-A.damp R (v t))]
      with z hz hw hs
    exact (congrArg₂ (· - ·) hz hw).trans hs.symm
  filter_upwards [he,hd] with z hz hw
  intro t ht
  refine ⟨(hz t ht).1.sub (hw t ht).1,?_⟩
  simp only [Pi.sub_apply]
  rw [(hz t ht).2,(hw t ht).2,intervalIntegral.integral_sub (hz t ht).1 (hw t ht).1]
  abel

theorem bound {B C : ℝ} (h : A.Damped R a b u H)
    (hR : 0 ≤ R) (hab : a ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (he : ∀ t ∈ Icc a b, A.Budget (H t) B C) :
    ‖u b‖ ≤ max ‖u a‖ B + (b-a) * C := by
  obtain ⟨f,j,hf,hj,hu,hh,hd⟩ := h
  apply field_bound (b := b) (add_nonneg (le_max_of_le_left (norm_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hab) hC)) (hu b ⟨hab,le_rfl⟩)
  filter_upwards [hd,along hR hB hf hj hu hh he,
    (flow_preserves a).quasiMeasurePreserving.ae (hu a ⟨le_rfl,hab⟩),
    (flow_preserves a).quasiMeasurePreserving.ae (gas_le (u a))] with z hz hw hx hy
  have hx' : |f a (flow a z)| * poly q z.2 ≤ ‖u a‖ := by
    rw [hx]
    change |u a (flow a z) / poly q z.2| * poly q z.2 ≤ _
    rw [abs_div,abs_of_pos (poly_pos _ _),div_mul_cancel₀ _ (poly_pos _ _).ne']
    exact hy
  exact scalar_bound (Y := tr f z) hab
    (((frequency m).nu_pos _).le.trans (A.coeff_le hR z.2))
    (poly_pos _ _) hB hC hx' (hz b ⟨hab,le_rfl⟩).1 (fun t ht => (hz t ht).2) hw

theorem compare {B C : ℝ} (h : A.Damped R a b u H) (k : A.Damped R a b v K)
    (hR : 0 ≤ R) (_hab : a ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (he : ∀ t ∈ Icc a b, A.Budget (H t-K t) B C)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖u t-v t‖ ≤ max ‖u a-v a‖ B + (t-a) * C := by
  have hs : A.Damped R a t (u-v) (H-K) :=
    Transport.restrict (h.sub k) le_rfl ht.1 ht.2 (fun _ _ => rfl) (fun _ _ => rfl)
  exact hs.bound hR ht.1 hB hC (fun s hs' => he s ⟨hs'.1,hs'.2.trans ht.2⟩)
end Damped


open MemoryPDE (primitive primitive_spec)

def evolve (k a x : ℝ) (j : ℝ → ℝ) (t : ℝ) :=
  primitive k x (fun s => j (s+a)) (t-a)

theorem evolve_spec {j : ℝ → ℝ} (k x : ℝ) (hi : IntervalIntegrable j volume a b) :
    let d := fun t => -(k * evolve k a x j t) + j t
    IntervalIntegrable d volume a b ∧ evolve k a x j b = x + ∫ s in a..b, d s := by
  have h := hi.comp_add_right a
  rw [sub_self] at h
  obtain ⟨h₁,h₂⟩ := primitive_spec k x h
  let d := fun t => -(k * evolve k a x j t) + j t
  have hd : (fun s => d (s+a)) = fun s => -(k * primitive k x (fun t => j (t+a)) s) + j (s+a) :=
    by funext s; simp [d,evolve]
  rw [← hd, IntervalIntegrable.comp_add_right_iff, zero_add,sub_add_cancel] at h₁
  rw [← show (∫ s in (0:ℝ)..b-a, d (s+a)) =
      ∫ s in (0:ℝ)..b-a, -(k * primitive k x (fun t => j (t+a)) s) + j (s+a) by
        exact intervalIntegral.integral_congr (fun s _ => congrFun hd s),
    intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel] at h₂
  exact ⟨h₁,h₂⟩

theorem evolve_nn {j : ℝ → ℝ} (k : ℝ) {x : ℝ} (hx : 0 ≤ x) (ht : a ≤ t)
    (hj : ∀ᵐ s ∂volume.restrict (Icc a t), 0 ≤ j s) : 0 ≤ evolve k a x j t := by
  unfold evolve primitive
  apply mul_nonneg (Real.exp_pos _).le
  apply add_nonneg hx
  let f := fun s => Real.exp (k * (s-a)) * j s
  have he : (fun s => Real.exp (k*s)*j (s+a)) = fun s => f (s+a) := by
    funext s
    simp [f]
  change 0 ≤ ∫ s in (0:ℝ)..t-a, (fun s => Real.exp (k*s)*j (s+a)) s
  simp_rw [he]
  rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel]
  apply intervalIntegral.integral_nonneg_of_ae_restrict ht
  filter_upwards [hj] with s hs using mul_nonneg (Real.exp_pos _).le hs

def rep (A : Model q m M i P r) (R a : ℝ) (x : Gas) (j : Rep) : Rep :=
  fun t z =>
    let w := flow (-t) z
    let k := A.coeff R z.2
    Real.exp (-k * (t-a)) * (density q x (flow a w) +
      ∫ s, (Ioc (0:ℝ) (t-a)).indicator (fun s => Real.exp (k*s) * tr j w (s+a)) s)

theorem rep_trace (R a : ℝ) (x : Gas) (j : Rep) (z : Phase) {t : ℝ} (ht : a ≤ t) :
    tr (A.rep R a x j) z t =
      evolve (A.coeff R z.2) a (density q x (flow a z)) (tr j z) t := by
  have he : flow (-t) (flow t z) = z := by simpa using flow_inverse (-t) z
  unfold tr rep
  simp only [he, evolve, primitive, intervalIntegral.integral_of_le (sub_nonneg.mpr ht),
    integral_indicator measurableSet_Ioc]
  rfl

theorem rep_meas (R a : ℝ) (x : Gas) {j : Rep} (hj : Measurable (Function.uncurry j)) :
    Measurable (Function.uncurry (A.rep R a x j)) := by
  have hflow : Measurable (fun p : ℝ × Phase => flow (-p.1) p.2) :=
    SlowGas.measurable_flow.comp (measurable_fst.neg.prodMk measurable_snd)
  have hc : Measurable (fun p : ℝ × Phase => A.coeff R p.2.2) := by unfold coeff; fun_prop
  unfold Function.uncurry rep
  dsimp only
  apply Measurable.mul ((hc.neg.mul (measurable_fst.sub measurable_const)).exp)
  apply Measurable.add ((SlowGas.measurable_density q x).comp
    ((flow_preserves a).measurable.comp hflow))
  apply MemoryPDE.integral_meas
  unfold Function.uncurry
  simp only [Set.indicator,mem_Ioc]
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.fst.sub measurable_const))
  · exact (((hc.comp measurable_fst).mul measurable_snd).exp).mul
      ((tr_meas hj).comp ((measurable_snd.add measurable_const).prodMk (hflow.comp measurable_fst)))
  · exact measurable_const


theorem Joint.rhs_rep {D : ℝ} (h : Joint a b H)
    (hp : ∀ t ∈ Icc a b, 0 ≤ H t) (hb : ∀ t ∈ Icc a b, ‖H t‖ ≤ D)
    (q : ℝ) (m : Maxwell) :
    ∃ j : Rep, Measurable (Function.uncurry j) ∧
      (∀ t ∈ Icc a b, ∀ᵐ z, j t z = rhs q m (H t) z) ∧
      ∀ᵐ z : Phase, ∀ᵐ t ∂volume.restrict (Icc a b),
        0 ≤ tr j z t ∧ |tr j z t| * poly q z.2 ≤ nu m z.2 * D := by
  obtain ⟨f,hf,he⟩ := h
  let j : Rep := fun t z => nu m z.2 * (f t z / poly q z.2)
  have hj : Measurable (Function.uncurry j) :=
    ((MemoryPDE.measurable_nu m).comp measurable_snd.snd).mul
      (hf.div ((MemoryPDE.measurable_poly q).comp measurable_snd.snd))
  have hr (t) (ht : t ∈ Icc a b) : ∀ᵐ z, j t z = rhs q m (H t) z := by
    filter_upwards [he t ht] with z hz
    simp only [j,hz,rhs,density,poly]
  refine ⟨j,hj,hr,?_⟩
  have hm : MeasurableSet {p : ℝ × Phase |
      0 ≤ tr j p.2 p.1 ∧ |tr j p.2 p.1| * poly q p.2.2 ≤ nu m p.2.2 * D} :=
    (measurableSet_le measurable_const (tr_meas hj)).inter (measurableSet_le
      ((tr_meas hj).abs.mul ((MemoryPDE.measurable_poly q).comp measurable_snd.snd))
      (((MemoryPDE.measurable_nu m).comp measurable_snd.snd).mul measurable_const))
  refine (Measure.ae_ae_comm (p := fun t (z : Phase) =>
    0 ≤ tr j z t ∧ |tr j z t| * poly q z.2 ≤ nu m z.2 * D) hm).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hq : ∀ᵐ z : Phase, 0 ≤ j t z ∧ |j t z| * poly q z.2 ≤ nu m z.2 * D := by
    filter_upwards [hr t ht,(rhs_nn (q := q) (m := m)).mp (hp t ht), gas_le (H t)] with z hz hn hw
    rw [hz]
    refine ⟨hn,?_⟩
    change |nu m z.2 * (H t z / poly q z.2)| * poly q z.2 ≤ _
    have hν := (frequency m).nu_pos z.2
    rw [abs_mul,abs_of_pos hν,abs_div,abs_of_pos (poly_pos _ _),mul_assoc,
      div_mul_cancel₀ _ (poly_pos _ _).ne']
    exact mul_le_mul_of_nonneg_left (hw.trans (hb t ht)) hν.le
  exact (flow_preserves t).quasiMeasurePreserving.ae hq

theorem pack {f : Rep} {D : ℝ} (hf : Measurable (Function.uncurry f))
    (hb : ∀ t ∈ Icc a b, ∀ᵐ z : Phase, 0 ≤ f t z ∧ |f t z| * poly q z.2 ≤ D) :
    ∃ u : ℝ → Gas, (∀ t ∈ Icc a b, ∀ᵐ z, f t z = density q (u t) z) ∧
      ∀ t ∈ Icc a b, 0 ≤ u t := by
  let g := fun t z => f t z * poly q z.2
  have hg (t) (ht : t ∈ Icc a b) : MemLp (g t) ∞ volume := by
    have hm : Measurable (g t) :=
      (hf.comp (measurable_const.prodMk measurable_id)).mul
        ((MemoryPDE.measurable_poly q).comp measurable_snd)
    apply memLp_top_of_bound hm.aestronglyMeasurable D
    filter_upwards [hb t ht] with z hz
    rw [Real.norm_eq_abs,show g t z = f t z * poly q z.2 from rfl,abs_mul,abs_of_pos (poly_pos _ _)]
    exact hz.2
  let u : ℝ → Gas := fun t => if ht : t ∈ Icc a b then (hg t ht).toLp _ else 0
  have hu (t) (ht : t ∈ Icc a b) : ∀ᵐ z, u t z = g t z := by
    simp only [u,dite_eq_left ht]
    exact (hg t ht).coeFn_toLp
  refine ⟨u,fun t ht => ?_,fun t ht => ?_⟩
  · filter_upwards [hu t ht] with z hz
    change f t z = u t z / poly q z.2
    unfold g at hz
    rw [hz,mul_div_cancel_right₀ _ (poly_pos _ _).ne']
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [hu t ht,hb t ht] with z hz hn
  rw [hz]
  exact mul_nonneg hn.1 (poly_pos _ _).le


theorem damped_exists {x : Gas} {D : ℝ} (hR : 0 ≤ R) (hab : a ≤ b) (hx : 0 ≤ x)
    (h : Joint a b H) (hp : ∀ t ∈ Icc a b, 0 ≤ H t) (hb : ∀ t ∈ Icc a b, ‖H t‖ ≤ D) :
    ∃ u, A.Damped R a b u H ∧ u a = x ∧ ∀ t ∈ Icc a b, 0 ≤ u t := by
  obtain ⟨j,hj,hr,ht⟩ := Joint.rhs_rep h hp hb q m
  have hD := (norm_nonneg _).trans (hb a ⟨le_rfl,hab⟩)
  let f := A.rep R a x j
  let d : Rep := fun t z => -(A.coeff R z.2 * f t z) + j t z
  have hf : Measurable (Function.uncurry f) := A.rep_meas R a x hj
  have hd : Measurable (Function.uncurry d) := by
    have hc : Measurable (fun p : ℝ × Phase => A.coeff R p.2.2) := by unfold coeff; fun_prop
    exact (hc.mul hf).neg.add hj
  have htrace (z : Phase) (t : ℝ) (hs : a ≤ t) :
      tr f z t = evolve (A.coeff R z.2) a (density q x (flow a z)) (tr j z) t :=
    A.rep_trace R a x j z hs
  have he : ∀ᵐ z : Phase, ∀ t ∈ Icc a b, IntervalIntegrable (tr d z) volume a t ∧
      tr f z t = density q x (flow a z) + ∫ s in a..t, tr d z s := by
    filter_upwards [ht] with z hz
    intro t ht'
    have hs : uIoc a t ⊆ Icc a b := by
      rw [uIoc_of_le ht'.1]
      exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht'.2)
    have hi : IntervalIntegrable (tr j z) volume a t := by
      apply (intervalIntegrable_const (c := nu m z.2 * D / poly q z.2)).mono_fun'
      · exact ((tr_meas hj).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hz] with s hsz
      exact (le_div_iff₀ (poly_pos _ _)).mpr hsz.2
    have eq : tr d z =ᵐ[volume.restrict (uIoc a t)]
        fun s => -(A.coeff R z.2 *
          evolve (A.coeff R z.2) a (density q x (flow a z)) (tr j z) s) + tr j z s := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hsm
      change -(A.coeff R z.2 * tr f z s) + tr j z s = _
      rw [htrace z s (hs hsm).1]
    obtain ⟨h₁,h₂⟩ := evolve_spec (A.coeff R z.2) (density q x (flow a z)) hi
    refine ⟨h₁.congr_ae eq.symm,?_⟩
    rw [htrace z t ht'.1,intervalIntegral.integral_congr_ae_restrict eq]
    exact h₂
  have hh (t : ℝ) (hs : t ∈ Icc a b) :
      ∀ᵐ z : Phase, 0 ≤ tr f z t ∧ |tr f z t| * poly q z.2 ≤ max ‖x‖ D := by
    filter_upwards [ht,he,(flow_preserves a).quasiMeasurePreserving.ae (gas_le x),
      (flow_preserves a).quasiMeasurePreserving.ae ((Lp.coeFn_nonneg _).mpr hx)]
      with z hz hw h₁ h₂
    have hj' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hz
    constructor
    · rw [htrace _ _ hs.1]
      exact evolve_nn _ (div_nonneg h₂ (poly_pos q z.2).le) hs.1
        (hj'.mono fun _ h' => h'.1)
    have hx' : |density q x (flow a z)| * poly q z.2 ≤ ‖x‖ := by
      change |x (flow a z) / poly q z.2| * poly q z.2 ≤ _
      rw [abs_div,abs_of_pos (poly_pos _ _),div_mul_cancel₀ _ (poly_pos _ _).ne']
      exact h₁
    have hk := A.coeff_le hR z.2
    have hb' : ∀ᵐ s ∂volume.restrict (Icc a t),
        |tr d z s + A.coeff R z.2 * tr f z s| * poly q z.2 ≤ A.coeff R z.2 * D + 0 := by
      filter_upwards [hj'] with s h'
      change |-(A.coeff R z.2 * tr f z s) + tr j z s + A.coeff R z.2 * tr f z s| *
        poly q z.2 ≤ _
      rw [show -(A.coeff R z.2 * tr f z s) + tr j z s + A.coeff R z.2 * tr f z s = tr j z s by ring, add_zero]
      exact h'.2.trans (mul_le_mul_of_nonneg_right hk hD)
    simpa only [mul_zero,add_zero] using scalar_bound (Y := tr f z) hs.1
      (((frequency m).nu_pos _).le.trans hk) (poly_pos _ _) hD le_rfl hx' (hw t hs).1
        (fun s h' => (hw s ⟨h'.1,h'.2.trans hs.2⟩).2) hb'
  obtain ⟨u,hu,hp'⟩ := pack (q := q) (a := a) (b := b) (D := max ‖x‖ D) hf (by
    intro t hs
    filter_upwards [(flow_preserves (-t)).quasiMeasurePreserving.ae (hh t hs)] with z hz
    unfold tr at hz
    rw [flow_inverse] at hz
    exact hz)
  refine ⟨u,⟨f,d,hf,hd,hu,?_,?_⟩,?_,hp'⟩
  · intro t hs
    filter_upwards [hr t hs,hu t hs,rhs_sub q m (H t) (A.damp R (u t)),A.damp_eq R (u t)]
      with z hz hw h₁ h₂
    change -(A.coeff R z.2 * f t z) + j t z = rhs q m (H t - A.damp R (u t)) z
    rw [hz,hw,h₁,h₂]
    ring
  · filter_upwards [he] with z hz
    intro t hs
    have ha : f a (flow a z) = density q x (flow a z) := by
      simpa only [tr,intervalIntegral.integral_same,add_zero] using (hz a ⟨le_rfl,hab⟩).2
    rw [ha]
    exact hz t hs
  · apply SlowGas.density_ext q
    filter_upwards [(flow_preserves (-a)).quasiMeasurePreserving.ae he,hu a ⟨le_rfl,hab⟩] with z hz hw
    have ha := (hz a ⟨le_rfl,hab⟩).2
    unfold tr at ha
    rw [flow_inverse, intervalIntegral.integral_same, add_zero,hw] at ha
    exact ha


def Update (R a b : ℝ) (k y u : ℝ → Gas) :=
  A.Damped R a b u (fun t => A.feed R (k t) (y t))

theorem baseline (R a b : ℝ) :
    A.Update R a b (fun _ => M) (fun _ => M) (fun _ => M) := by
  have hf : A.force M = 0 := by
    have ht : A.θ (P (M-M)) = 0 := A.off _ (by simp [r.δpos.le])
    rw [force,ht,A.equilibrium_zero,zero_smul,add_zero]
  refine ⟨fun _ z => m.value z.2,fun _ _ => 0,
    (SlowGas.maxwell_measurable m).comp measurable_snd.snd,measurable_const,
    fun _ _ => ?_,fun _ _ => ?_,?_⟩
  · filter_upwards [A.eq] with z hz using hz.symm
  · simp [feed,hf,rhs,density]
  filter_upwards with z
  intro t _
  simp [flow]

variable {A}

theorem step_iff (R : ℝ) :
    A.Step a b u v ↔ A.Update R a b u v v := by
  simp only [Step,Update,Damped,feed,add_sub_cancel_right]

theorem solves_update (R : ℝ) :
    A.Solves a b u ↔ A.Update R a b u u u := by
  rw [← step_iff]
  simp only [Solves,Step,diagonal,Function.comp_def]

namespace Kernel
variable (W : A.Kernel)
variable {k l y z : ℝ → Gas} {e : ℝ}

theorem update_le (hR : 0 ≤ R) (hab : a ≤ b) (ht : b ≤ a+τ)
    (hu : A.Update R a b k y u) (hv : A.Update R a b l z v)
    (hk : ∀ t ∈ Icc a b, ‖k t-M‖ ≤ R) (hl : ∀ t ∈ Icc a b, ‖l t-M‖ ≤ R)
    (hz : ∀ t ∈ Icc a b, ‖z t-M‖ ≤ R)
    (he : 0 ≤ e) (hd : ∀ t ∈ Icc a b, ‖k t-l t‖ ≤ e) (hf : ∀ t ∈ Icc a b, ‖y t-z t‖ ≤ e)
    (t : ℝ) (hm : t ∈ Icc a b) :
    ‖u t-v t‖ ≤ max ‖u a-v a‖ (W.big R*e) + τ * (W.little R*e) := by
  have hb := mul_nonneg (W.big_nn hR) he
  have hc := mul_nonneg (W.little_nn hR) he
  exact (Damped.compare hu hv hR hab hb hc
    (fun s hs => W.feed_bound (hk s hs) (hl s hs) (hz s hs) (hd s hs) (hf s hs)) t hm).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [hm.2]) hc))

theorem contract (hR : 0 ≤ R) (hab : a ≤ b) (ht : b ≤ a+τ)
    (hu : A.Update R a b k y u) (hv : A.Update R a b l z v)
    (hk : ∀ t ∈ Icc a b, ‖k t-M‖ ≤ R) (hl : ∀ t ∈ Icc a b, ‖l t-M‖ ≤ R)
    (hz : ∀ t ∈ Icc a b, ‖z t-M‖ ≤ R)
    (he : 0 ≤ e) (hd : ∀ t ∈ Icc a b, ‖k t-l t‖ ≤ e) (hf : ∀ t ∈ Icc a b, ‖y t-z t‖ ≤ e)
    (hx : ‖u a-v a‖ ≤ e/2) (t : ℝ) (hm : t ∈ Icc a b) :
    ‖u t-v t‖ ≤ W.factor R τ * e := by
  apply (W.update_le hR hab ht hu hv hk hl hz he hd hf t hm).trans
  unfold factor
  rw [add_mul,mul_assoc τ, max_mul_of_nonneg _ _ he]
  exact add_le_add (max_le_max (by linarith) le_rfl) le_rfl

/-- Supremum over a closed interval with no time continuity assumption. -/
theorem stable (hR : 0 ≤ R) (hs : W.factor R τ < 1)
    (hab : a ≤ b) (ht : b ≤ a+τ) (hu : A.Solves a b u) (hv : A.Solves a b v)
    (bu : ∀ t ∈ Icc a b, ‖u t-M‖ ≤ R) (bv : ∀ t ∈ Icc a b, ‖v t-M‖ ≤ R) :
    dist (u b) (v b) ≤ 2 * dist (u a) (v a) := by
  let S := (fun t => ‖u t-v t‖) '' Icc a b
  let e := sSup S
  have hb : BddAbove S := by
    refine ⟨R+R,?_⟩
    rintro _ ⟨t,hm,rfl⟩
    dsimp only
    rw [← sub_sub_sub_cancel_right (u t) (v t) M]
    exact (norm_sub_le _ _).trans (add_le_add (bu t hm) (bv t hm))
  have hd (t) (hm : t ∈ Icc a b) : ‖u t-v t‖ ≤ e := le_csSup hb ⟨t,hm,rfl⟩
  rw [dist_eq_norm,dist_eq_norm]
  apply (hd b ⟨hab,le_rfl⟩).trans
  by_contra! h
  have he : 0 < e := lt_of_le_of_lt (by positivity) h
  have hh : e ≤ W.factor R τ * e := by
    refine csSup_le ⟨_,a,⟨le_rfl,hab⟩,rfl⟩ ?_
    rintro _ ⟨t,hm,rfl⟩
    exact W.contract hR hab ht ((solves_update R).mp hu) ((solves_update R).mp hv)
      bu bv bv he.le hd hd (by linarith) t hm
  exact (mul_lt_of_lt_one_left he hs).not_ge hh

end Kernel

end Model
end ExactFluid.PositiveFlow
end
