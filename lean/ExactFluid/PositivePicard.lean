-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveDuhamel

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


/-! ## Jointly measurable paths and the short-time iteration
The slow part alone is norm continuous.
We never impose a norm continuity or a separability hypothesis on the
full trajectory in the weighted essential supremum space. -/

end Model
namespace Joint

theorem seq {w : ℕ → ℝ → Gas} (hw : ∀ n, Joint a b (w n))
    (he : ∀ t ∈ Icc a b, Tendsto (fun n => w n t) atTop (𝓝 (u t))) : Joint a b u := by
  choose f hf hh using hw
  refine ⟨fun t z => limsup (fun n => f n t z) atTop,
    Measurable.limsup hf, fun t ht => ?_⟩
  have ha : ∀ n, ∀ᵐ z : Phase, dist (w n t z) (u t z) ≤ dist (w n t) (u t) := by
    intro n
    filter_upwards [Model.gas_le (w n t-u t), Lp.coeFn_sub (w n t) (u t)] with z hz hs
    rw [dist_eq_norm,dist_eq_norm]
    rw [hs] at hz
    exact hz
  filter_upwards [ae_all_iff.mpr (fun n => hh n t ht),ae_all_iff.mpr ha] with z hz hw'
  have hd : Tendsto (fun n => w n t z) atTop (𝓝 (u t z)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) hw' (tendsto_iff_dist_tendsto_zero.mp (he t ht)))
  simpa only [hz] using hd.limsup_eq

theorem congr (hu : Joint a b u) (he : EqOn u v (Icc a b)) : Joint a b v := by
  obtain ⟨f,hf,hh⟩ := hu
  exact ⟨f,hf,fun t ht => by rw [← he ht]; exact hh t ht⟩

theorem strong (hu : StronglyMeasurable u) : Joint a b u := by
  apply seq (w := fun n => hu.approx n) _ (fun t _ => hu.tendsto_approx t)
  intro n
  let g := hu.approx n
  refine ⟨fun t z => g t z, ?_,fun t _ => Eventually.of_forall fun _ => rfl⟩
  intro s hs
  exact SimpleFunc.measurableSet_cut (fun p : ℝ × Phase => fun y : Gas => y p.2 ∈ s)
    (g.comp Prod.fst measurable_fst)
    (fun y => ((Lp.stronglyMeasurable y).measurable.comp measurable_snd) hs)

theorem add (hu : Joint a b u) (hv : Joint a b v) : Joint a b (fun t => u t + v t) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hh⟩ := hv
  refine ⟨fun t z => f t z + g t z,hf.add hg,fun t ht => ?_⟩
  filter_upwards [he t ht,hh t ht,Lp.coeFn_add (u t) (v t)] with z hz hw ha
  exact (congrArg₂ (· + ·) hz hw).trans ha.symm

theorem sub (hu : Joint a b u) (hv : Joint a b v) : Joint a b (fun t => u t - v t) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hh⟩ := hv
  refine ⟨fun t z => f t z - g t z,hf.sub hg,fun t ht => ?_⟩
  filter_upwards [he t ht,hh t ht,Lp.coeFn_sub (u t) (v t)] with z hz hw ha
  exact (congrArg₂ (· - ·) hz hw).trans ha.symm

theorem smul {k : ℝ → ℝ} (hk : Measurable k) (hu : Joint a b u) :
    Joint a b (fun t => k t • u t) := by
  obtain ⟨f,hf,he⟩ := hu
  refine ⟨fun t z => k t * f t z,(hk.comp measurable_fst).mul hf,fun t ht => ?_⟩
  filter_upwards [he t ht,Lp.coeFn_smul (k t) (u t)] with z hz ha
  exact (congrArg (k t * ·) hz).trans ha.symm

theorem physical (hu : Joint a b u) (q : ℝ) :
    ∃ f : Rep, Measurable (Function.uncurry f) ∧
      ∀ t ∈ Icc a b, ∀ᵐ z, f t z = density q (u t) z := by
  obtain ⟨f,hf,he⟩ := hu
  refine ⟨fun t z => f t z / MemoryPDE.poly q z.2,
    hf.div ((MemoryPDE.measurable_poly q).comp measurable_snd.snd), fun t ht => ?_⟩
  filter_upwards [he t ht] with z hz
  rw [hz]
  rfl

open MemoryPDE (nu poly frequency poly_pos)

theorem of_rhs {j : Rep} (hj : Measurable (Function.uncurry j))
    (he : ∀ t ∈ Icc a b, ∀ᵐ z, rhs q m (u t) z = j t z) : Joint a b u := by
  refine ⟨fun t z => j t z / nu m z.2 * poly q z.2,
    (hj.div ((MemoryPDE.measurable_nu m).comp measurable_snd.snd)).mul
      ((MemoryPDE.measurable_poly q).comp measurable_snd.snd), fun t ht => ?_⟩
  filter_upwards [he t ht] with z hz
  rw [← hz,rhs,mul_div_cancel_left₀ _ ((frequency m).nu_pos _).ne']
  exact div_mul_cancel₀ _ (poly_pos q z.2).ne'

variable (A : Model q m M i P r)

theorem incl (hu : Joint a b u) : Joint a b (fun t => A.J (u t)) := by
  obtain ⟨f,hf,he⟩ := hu.physical q
  apply of_rhs (q := q) (m := m) hf
  intro t ht
  filter_upwards [A.incl (u t),he t ht] with z hz hw using hz.trans hw.symm

theorem quad (hu : Joint a b u) : Joint a b (fun t => A.Q (u t) (u t)) := by
  obtain ⟨f,hf,he⟩ := hu.physical q
  let j : Rep := fun t z =>
    collision (fun w => f t (z.1,w)) (fun w => f t (z.1,w)) z.2
  have hj : Measurable (Function.uncurry j) :=
    SlowGas.collision_measurable (fun p : ℝ × Phase => fun w => f p.1 (p.2.1,w))
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
      (fun p => p.2.2) measurable_snd.snd
  exact of_rhs (q := q) (m := m) hj (fun t ht =>
    A.collisionLaw _ _ (hf.comp (measurable_const.prodMk measurable_id)) (he t ht))

theorem loss (hu : Joint a b u) (hv : Joint a b v) : Joint a b (fun t => A.D (u t) (v t)) := by
  obtain ⟨f,hf,he⟩ := hu.physical q
  obtain ⟨g,hg,hh⟩ := hv.physical q
  let j : Rep := fun t z => collisionRate (fun w => f t (z.1,w)) z.2 * g t z
  have hj : Measurable (Function.uncurry j) := by
    apply Measurable.mul _ hg
    apply MemoryPDE.integral_meas
    exact (measurable_fst.snd.snd.sub measurable_snd).norm.mul
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  apply of_rhs (q := q) (m := m) hj
  intro t ht
  filter_upwards [A.lossLaw (u t) (v t),Model.rate_congr (he t ht),hh t ht] with z hz hw hs
  exact hz.trans (congrArg₂ (· * ·) hw.symm hs.symm)

theorem feed (R : ℝ) (hab : a ≤ b) (hu : Joint a b u) (hv : Joint a b v)
    (hc : ContinuousOn (slow M P u) (Icc a b)) :
    Joint a b (fun t => A.feed R (u t) (v t)) := by
  let x := IccExtend hab ((Icc a b).domRestrict (slow M P u))
  have hx : Continuous x := (continuousOn_iff_continuous_domRestrict.mp hc).Icc_extend'
  have ht : Continuous A.θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K,r.Knn⟩) A.lip).continuous
  have hg : Continuous (fun t => target M i (x t)) :=
    continuous_posPart.comp (show Continuous (fun t => M + (2:ℝ) • i (x t)) by fun_prop)
  have hG : Joint a b (fun t => target M i (x t)) := strong hg.stronglyMeasurable
  have h₁ := (quad A hu).add (loss A hu (hu.sub hv))
  have h₂ := smul (ht.comp hx).measurable (incl A (hG.sub hv))
  have h₃ := (smul (measurable_const (a := 1 + ‖A.D‖*R)) hv).add
    (smul (measurable_const (a := A.κ)) (incl A hv))
  apply ((h₁.add h₂).add h₃).congr
  intro t hmem
  have eq : x t = slow M P u t := IccExtend_of_mem hab _ hmem
  dsimp only [Function.comp_apply]
  rw [eq]
  rfl

theorem neg (hu : Joint a b u) : Joint a b (fun t => (u t)⁻) := by
  obtain ⟨f,hf,he⟩ := hu
  refine ⟨fun t z => (f t z)⁻, continuous_negPart.measurable.comp hf,fun t ht => ?_⟩
  filter_upwards [he t ht,ae_negPart (u t)] with z hz hw
  rw [hz,hw]

end Joint

namespace Model
variable {A : Model q m M i P r}

/-- Linear superposition for signed sources. In the nonnegative branch
the explicit positive response is used throughout the iteration. -/
theorem signed_damped (A : Model q m M i P r) {x : Gas} {D : ℝ}
    (hR : 0 ≤ R) (hab : a ≤ b) (h : Joint a b H)
    (hp : 0 ≤ x → ∀ t ∈ Icc a b, 0 ≤ H t) (hb : ∀ t ∈ Icc a b, ‖H t‖ ≤ D) :
    ∃ u, A.Damped R a b u H ∧ u a = x ∧ (0 ≤ x → ∀ t ∈ Icc a b, 0 ≤ u t) := by
  by_cases hx : 0 ≤ x
  · obtain ⟨u,hu,he,hn⟩ := A.damped_exists hR hab hx h (hp hx) hb
    exact ⟨u,hu,he,fun _ => hn⟩
  let K := fun t => (H t)⁻
  have hk : Joint a b K := h.neg
  have h₁ (t) (ht : t ∈ Icc a b) : ‖K t‖ ≤ D := by
    have hn := (lipschitzWith_negPart (α := Gas)).dist_le_mul (H t) 0
    simpa only [negPart_zero,dist_zero_right,NNReal.coe_one,one_mul] using
      (show dist (H t)⁻ (0:Gas)⁻ ≤ (1:ℝ) * D from hn.trans (by simpa using hb t ht))
  have h₂ (t) (ht : t ∈ Icc a b) : ‖H t + K t‖ ≤ D+D :=
    (norm_add_le _ _).trans (add_le_add (hb t ht) (h₁ t ht))
  have h₃ (y : Gas) : 0 ≤ y + y⁻ := by
    rw [← sub_eq_iff_eq_add.mp (posPart_sub_negPart y)]
    exact posPart_nonneg _
  obtain ⟨u,hu,hu₀,_⟩ := A.damped_exists hR hab (h₃ x) (h.add hk) (fun _ _ => h₃ _) h₂
  obtain ⟨v,hv,hv₀,_⟩ := A.damped_exists hR hab (negPart_nonneg x) hk
    (fun _ _ => negPart_nonneg _) h₁
  have he : (fun t => H t + K t) - K = H := by funext t; simp
  have hs := hu.sub hv
  rw [he] at hs
  exact ⟨u-v,hs,by rw [Pi.sub_apply,hu₀,hv₀,add_sub_cancel_right],fun hp => (hx hp).elim⟩

theorem Kernel.feed_norm (W : A.Kernel) (hR : 0 ≤ R) {k y : Gas} (hk : ‖k-M‖ ≤ R)
    (hy : ‖y-M‖ ≤ R) :
    ‖A.feed R k y‖ ≤ W.big R*R + ‖A.J‖ * (W.little R*R) + ‖A.feed R M M‖ := by
  have hM : ‖M-M‖ ≤ R := by simpa
  obtain ⟨g,hg,hb⟩ := W.feed_bound hk hM hM hk hy
  have aux (x y : Gas) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := norm_le_norm_sub_add x y
  exact (aux _ (A.feed R M M)).trans (add_le_add ((aux _ (A.J g)).trans (add_le_add hb
    ((A.J.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg A.J))))) le_rfl)

theorem Split.update_continuous (D : A.Split L) (hT : 0 ≤ T)
    (hu : A.Damped R 0 T u H) (bu : ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ R)
    {C : ℝ} (bh : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ C) :
    ContinuousOn (slow M P u) (Icc 0 T) := by
  let n := fun t => H t - A.damp R (u t) - A.linear (u t-M)
  have he : Transport q m 0 T u (A.drive u 0 n) := by
    have eq : A.drive u 0 n = fun t => H t - A.damp R (u t) := by
      funext t
      simp [drive,driven,n]
    rw [eq]
    exact hu
  have hn : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ B ∧ ‖n t‖ ≤ B := by
    let Y := R + ‖M‖
    let Z := ‖(1:ℝ)+‖A.D‖*R‖*Y + ‖A.κ‖*(‖A.J‖*Y)
    refine ⟨max R (C+Z+(‖A.Q‖*‖M‖*R+‖A.Q‖*R*‖M‖)),fun t ht =>
      ⟨(bu t ht).trans (le_max_left _ _),le_max_of_le_right ?_⟩⟩
    have hy : ‖u t‖ ≤ Y := (norm_le_norm_sub_add _ M).trans (add_le_add (bu t ht) le_rfl)
    have hz : ‖A.damp R (u t)‖ ≤ Z := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ((A.J.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hy (norm_nonneg A.J))) (norm_nonneg _))
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (bh t ht) hz)) ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · exact (A.Q.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (bu t ht) (by positivity))
    · exact (A.Q.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bu t ht) (norm_nonneg A.Q))
          (norm_nonneg M))
  have eq := (D.project hT (fun _ _ => ⟨le_rfl,A.κnn⟩) continuousOn_const hn he).1
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (eq T ⟨hT,le_rfl⟩).1 (a := 0) left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => (eq t ht).2

end Model

abbrev Paths := lp (fun _ : ℝ => Gas) ∞

variable {x₀ : Gas}

structure Admissible (x₀ M : Gas) (P : Gas →L[ℝ] E) (R T : ℝ) (u : ℝ → Gas) : Prop where
  joint : Joint 0 T u
  slow : ContinuousOn (slow M P u) (Icc 0 T)
  bound : ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ R
  pos : 0 ≤ x₀ → ∀ t ∈ Icc 0 T, 0 ≤ u t

def tubeSet (x₀ M : Gas) (P : Gas →L[ℝ] E) (R T : ℝ) : Set Paths :=
  {u | Admissible x₀ M P R T u ∧ ∀ t ∉ Icc 0 T, u t = M}

abbrev Tube (x₀ M : Gas) (P : Gas →L[ℝ] E) (R T : ℝ) := ↥(tubeSet x₀ M P R T)

theorem paths_dist (x y : Paths) (t : ℝ) : dist (x t) (y t) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x-y) t

theorem tube_closed (x₀ M : Gas) (P : Gas →L[ℝ] E) (R T : ℝ) :
    IsClosed (tubeSet x₀ M P R T) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy
  have h (n) : Admissible x₀ M P R T (x n) := (hx n).1
  have ht (t : ℝ) : Tendsto (fun n => x n t) atTop (𝓝 (y t)) :=
    ((lp.evalCLM ℝ (fun _ : ℝ => Gas) ∞ t).continuous.tendsto y).comp hy
  refine ⟨⟨Joint.seq (w := fun n => (x n : ℝ → Gas)) (fun n => (h n).joint) (fun t _ => ht t),
    ?_,?_,?_⟩,?_⟩
  · have hu : TendstoUniformlyOn (fun n => slow M P (x n)) (slow M P y) atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hd := (tendsto_iff_dist_tendsto_zero.mp hy).const_mul ‖P‖
      rw [mul_zero] at hd
      filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
      intro t _
      rw [dist_comm]
      refine lt_of_le_of_lt ?_ hn
      unfold slow
      rw [dist_eq_norm,← map_sub,sub_sub_sub_cancel_right,dist_eq_norm]
      exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero (x n-y) t) (norm_nonneg P))
    exact hu.continuousOn (Eventually.of_forall (fun n => (h n).slow)).frequently
  · intro t hm
    exact le_of_tendsto ((ht t).sub_const M).norm (Eventually.of_forall fun n => (h n).bound t hm)
  · intro hx₀ t hm
    exact ge_of_tendsto (ht t) (Eventually.of_forall fun n => (h n).pos hx₀ t hm)
  · intro t hm
    exact tendsto_nhds_unique (ht t)
      (tendsto_const_nhds.congr (fun n => ((hx n).2 t hm).symm))

instance tubeComplete (x₀ M : Gas) (P : Gas →L[ℝ] E) (R T : ℝ) : CompleteSpace (Tube x₀ M P R T) :=
  (tube_closed x₀ M P R T).isComplete.completeSpace_coe


theorem Admissible.pack (h : Admissible x₀ M P R T u) :
    ∃ y : Tube x₀ M P R T, EqOn u y.val (Icc 0 T) := by
  let w t := if t ∈ Icc 0 T then u t else M
  have hw : Memℓp w ∞ := by
    apply memℓp_infty_iff.mpr
    refine ⟨max (R+‖M‖) ‖M‖,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases ht : t ∈ Icc 0 T
    · simp only [w,ite_eq_left ht]
      exact le_max_of_le_left ((norm_le_norm_sub_add _ M).trans (add_le_add (h.bound t ht) le_rfl))
    · simp only [w,ite_eq_right ht]
      exact le_max_right _ _
  have he : EqOn u w (Icc 0 T) := fun _ ht => (ite_eq_left ht).symm
  refine ⟨⟨⟨w,hw⟩,⟨h.joint.congr he,?_,?_,?_⟩,fun t ht => ite_eq_right ht⟩,he⟩
  · apply h.slow.congr
    intro t ht
    change P (w t-M) = _
    rw [← he ht]
    rfl
  · intro t ht
    change ‖w t-M‖ ≤ R
    rw [← he ht]
    exact h.bound t ht
  · intro hx₀ t ht
    change 0 ≤ w t
    rw [← he ht]
    exact h.pos hx₀ t ht

namespace Tube
variable {x y : Tube x₀ M P R T}

theorem test {e : ℝ} (he : 0 ≤ e)
    (h : ∀ t ∈ Icc 0 T, ‖x.val t - y.val t‖ ≤ e) : dist x y ≤ e := by
  change dist x.val y.val ≤ e
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le'
  intro t
  change ‖x.val t - y.val t‖ ≤ e
  by_cases ht : t ∈ Icc 0 T
  · exact h t ht
  · rw [x.property.2 t ht, y.property.2 t ht, sub_self, norm_zero]
    exact he

theorem point (x y : Tube x₀ M P R T) (t : ℝ) : ‖x.val t - y.val t‖ ≤ dist x y := by
  rw [← dist_eq_norm]
  exact paths_dist _ _ _

theorem seed (x₀ : Gas) (hM : 0 ≤ M) (P : Gas →L[ℝ] E) (hR : 0 ≤ R) (T : ℝ) :
    ∃ x : Tube x₀ M P R T, ∀ t ∈ Icc 0 T, x.val t = M := by
  have ha : Admissible x₀ M P R T (fun _ => M) := by
    refine ⟨Joint.strong stronglyMeasurable_const, continuousOn_const, fun _ _ => ?_,fun _ _ _ => hM⟩
    simpa
  obtain ⟨x,hx⟩ := ha.pack
  exact ⟨x,fun _ ht => (hx ht).symm⟩
end Tube


namespace Model
variable {A : Model q m M i P r}

/- The prepared map has two inputs. Keeping the first one fixed solves
the linear equation with loss frozen at that input. -/
namespace Kernel
variable (W : A.Kernel)
variable {x₀ : Gas} (hR : 0 ≤ R) (hs : W.factor R τ < 1) (hT : 0 ≤ T) (ht : T ≤ τ)
  (hb : ‖x₀-M‖ ≤ R/2)

include hR hs hT ht hb in
theorem update (D : A.Split L) (k y : Tube x₀ M P R T) :
    ∃ v : Tube x₀ M P R T, A.Update R 0 T k.val y.val v.val ∧ v.val 0 = x₀ := by
  let f t := A.feed R (k.val t) (y.val t)
  have hk := k.property.1
  have hy := y.property.1
  have hj : Joint 0 T f := Joint.feed A R hT hk.joint hy.joint hk.slow
  have hp (hx : 0 ≤ x₀) (t) (hm : t ∈ Icc 0 T) : 0 ≤ f t :=
    A.feed_nn (hk.bound t hm) (hk.pos hx t hm) (hy.pos hx t hm)
  have hn := fun t hm => W.feed_norm hR (hk.bound t hm) (hy.bound t hm)
  obtain ⟨u,hu,h₀,hp'⟩ := A.signed_damped hR hT hj hp hn
  have hM (t : ℝ) (_ : t ∈ Icc 0 T) : ‖M-M‖ ≤ R := by simpa
  have hh (t : ℝ) (hm : t ∈ Icc 0 T) : ‖u t-M‖ ≤ R := by
    have he : A.Update R 0 T k.val y.val u := hu
    exact (W.contract hR hT (by simpa using ht) he (A.baseline R 0 T) hk.bound hM hM
      hR hk.bound hy.bound (by rw [h₀]; exact hb) t hm).trans (mul_le_of_le_one_left hR hs.le)
  have ha : Admissible x₀ M P R T u :=
    ⟨Transport.joint hu,D.update_continuous hT hu hh hn,hh,hp'⟩
  obtain ⟨v,hv⟩ := ha.pack
  refine ⟨v,?_,(hv ⟨le_rfl,hT⟩).symm.trans h₀⟩
  exact Transport.restrict hu le_rfl hT le_rfl hv
    (fun t hm => congrArg (fun w => f t - A.damp R w) (hv hm))

include hR hs hT ht hb in
theorem frozen (D : A.Split L) (k : Tube x₀ M P R T) :
    ∃ v : Tube x₀ M P R T, A.Step 0 T k.val v.val ∧ v.val 0 = x₀ := by
  choose F hF h₀ using W.update hR hs hT ht hb D k
  let c : ℝ≥0 := ⟨W.factor R τ,W.factor_nn hR (hT.trans ht)⟩
  have hc : ContractingWith c F := by
    refine ⟨hs,LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    apply Tube.test (mul_nonneg c.coe_nonneg dist_nonneg)
    have hh : ‖(F y).val 0 - (F z).val 0‖ ≤ dist y z/2 := by
      rw [h₀,h₀,sub_self,norm_zero]
      positivity
    exact W.contract hR hT (by simpa using ht) (hF y) (hF z)
      k.property.1.bound k.property.1.bound z.property.1.bound dist_nonneg
      (fun _ _ => by simp) (fun t _ => y.point z t) hh
  let _ : Nonempty (Tube x₀ M P R T) := ⟨k⟩
  let v := hc.fixedPoint F
  have he : F v = v := hc.fixedPoint_isFixedPt
  refine ⟨v,(step_iff R).mpr ?_,?_⟩
  · have hh := hF v
    rw [he] at hh
    exact hh
  · rw [← he]
    exact h₀ v

include hR hs hT ht in
theorem step_lip {k l y z : Tube x₀ M P R T} (hu : A.Step 0 T k.val y.val)
    (hv : A.Step 0 T l.val z.val) (he : y.val 0 = z.val 0) :
    dist y z ≤ W.factor R τ * dist k l := by
  let e := max (dist k l) (dist y z)
  have hn : 0 ≤ e := le_max_of_le_left dist_nonneg
  have hb' : dist y z ≤ W.factor R τ * e := by
    apply Tube.test (mul_nonneg (W.factor_nn hR (hT.trans ht)) hn)
    exact W.contract hR hT (by simpa using ht) ((step_iff R).mp hu) ((step_iff R).mp hv)
      k.property.1.bound l.property.1.bound z.property.1.bound hn
      (fun t _ => (k.point l t).trans (le_max_left _ _))
      (fun t _ => (y.point z t).trans (le_max_right _ _))
      (by rw [he,sub_self,norm_zero]; positivity)
  have hle : dist y z ≤ dist k l := by
    by_contra! h
    have hl : e = dist y z := max_eq_right h.le
    rw [hl] at hb'
    exact (mul_lt_of_lt_one_left (dist_nonneg.trans_lt h) hs).not_ge hb'
  rwa [show e = dist k l from max_eq_left hle] at hb'


include hR hs hT ht hb in
/-- The original implicit-loss iteration, including its uniform convergence.
The zeroth iterate is M, and every subsequent iterate starts at x. -/
theorem picard (D : A.Split L) :
    ∃ (u : ℝ → Gas) (v : ℕ → ℝ → Gas),
      A.Piece R 0 T u ∧ u 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, v 0 t = M) ∧
      (∀ n, Admissible x₀ M P R T (v n) ∧ A.Step 0 T (v n) (v (n+1)) ∧ v (n+1) 0 = x₀) ∧
      TendstoUniformlyOn v u atTop (Icc 0 T) := by
  choose F hF he using W.frozen hR hs hT ht hb D
  let c : ℝ≥0 := ⟨W.factor R τ,W.factor_nn hR (hT.trans ht)⟩
  obtain ⟨seed,hsd⟩ := Tube.seed x₀ (equilibrium_nonneg A.eq) P hR T
  let _ : Nonempty (Tube x₀ M P R T) := ⟨seed⟩
  have hc : ContractingWith c F := by
    refine ⟨hs,LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    exact W.step_lip hR hs hT ht (hF y) (hF z) ((he y).trans (he z).symm)
  let g := hc.fixedPoint F
  have hfix : F g = g := hc.fixedPoint_isFixedPt
  have hsol := hF g
  rw [hfix] at hsol
  have hv : A.Solves 0 T g.val := by
    simpa only [Step,diagonal,Solves,Function.comp_def] using hsol
  let v (n : ℕ) : ℝ → Gas := (F^[n] seed).val
  have hg₀ : g.val 0 = x₀ := hfix ▸ he g
  refine ⟨g.val,v,⟨hv,g.property.1.bound,fun hx => g.property.1.pos (hg₀ ▸ hx)⟩,hg₀,hsd,?_,?_⟩
  · intro n
    have hn : v (n+1) = (F (F^[n] seed)).val := by simp only [v,Function.iterate_succ_apply']
    rw [hn]
    exact ⟨(F^[n] seed).property.1,hF _,he _⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (hc.tendsto_iterate_fixedPoint seed) ε hε)]
    with n hn
  intro t _
  rw [dist_comm,dist_eq_norm]
  exact ((F^[n] seed).point g t).trans_lt hn

end Kernel
end Model

theorem Transport.delay (h : Transport q m 0 (b-a) u H) :
    Transport q m a b (fun t => u (t-a)) (fun t => H (t-a)) := by
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  have hm (t : ℝ) (ht : t ∈ Icc a b) : t-a ∈ Icc 0 (b-a) :=
    ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  refine ⟨fun t => f (t-a),fun t => j (t-a),
    hf.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd),
    hj.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd),
    fun t ht => hu _ (hm t ht),fun t ht => hh _ (hm t ht),?_⟩
  filter_upwards [(flow_preserves a).quasiMeasurePreserving.ae he] with z hz
  intro t ht
  have eq (s : ℝ) : flow (s-a) (flow a z) = flow s z := by
    simp only [flow,SlowGas.travel_time,add_sub_cancel]
  have hzero : flow 0 (flow a z) = flow a z := by simp [flow,SlowGas.travel_zero]
  have hv := hz (t-a) (hm t ht)
  let j' := fun s => j s (flow s (flow a z))
  have hi : IntervalIntegrable (fun s => j' (s-a)) volume a t := by
    simpa only [zero_add,sub_add_cancel] using hv.1.comp_sub_right a
  have htmp : (fun s => j (s-a) (flow s z)) = fun s => j' (s-a) := by
    funext s
    simp only [j',eq]
  rw [htmp,intervalIntegral.integral_comp_sub_right,sub_self]
  refine ⟨hi,?_⟩
  simpa only [eq,hzero] using hv.2

namespace Model
variable {A : Model q m M i P r}

def Kernel.short (W : A.Kernel) (D : A.Split L) (hR : 0 ≤ R)
    (hτ : 0 < τ) (hs : W.factor R τ < 1) : A.Short R τ where
  pos := hτ
  K := 2
  one := by norm_num
  solve := by
    intro a b hab ht x hb
    obtain ⟨u,_,hu,he,_⟩ := W.picard hR hs (sub_nonneg.mpr hab) (by linarith) hb D
    have hh (t) (ht' : t ∈ Icc a b) : t-a ∈ Icc 0 (b-a) :=
      ⟨sub_nonneg.mpr ht'.1,by linarith [ht'.2]⟩
    exact ⟨fun t => u (t-a),⟨Transport.delay hu.solves,fun t h => hu.bound _ (hh t h),
      fun h₀ t h => hu.positive (by simpa using h₀) _ (hh t h)⟩,by simpa using he⟩
  stable := fun hab ht hu hv bu bv => W.stable hR hs hab ht hu hv bu bv


end Model

/-- The time step is chosen before the initial state and horizon.
The conclusion retains the physical modified PDE even off the disk. -/
theorem lemma_2_4_i [CompleteSpace E] {A : Model q m M i P r} (D : A.Split L)
    (W : A.Kernel) (h : A.Sizes D.πs R d) (hs : W.big R < 1) :
    Reduction q M A.retract L ∧ Lifespans L M A.retract d ∧
      ∃ τ > 0, W.factor R τ < 1 ∧ Nonempty (A.Short R τ) ∧
      ∀ {S : Set Gas} (z : Positive.Data M i P S (3*r.δ) d), ∀ T ≥ (0:ℝ), ∃ t u,
        A.Piece R 0 (t+τ) u ∧ u 0 = z.val ∧ Positive.IsStop (3*r.δ) T (slow M P u) t ∧
        ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ := by
  obtain ⟨τ,hτ,hw⟩ := W.duration h.Rpos.le hs
  let F := W.short D h.Rpos.le hτ hw
  exact ⟨D.reduction,F.lifespans D h,τ,hτ,hw,⟨F⟩,fun z _ => F.through_exit D h z⟩

end ExactFluid.PositiveFlow
end
