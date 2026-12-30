-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveOperators
public import ExactFluid.StarChartGroup

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart
open MeasureTheory Set Filter Topology PositiveFlow PositiveFlow.Model
open scoped NNReal RealInnerProductSpace

variable {q σ : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : SlowGas.Chart E} {D : Slow.Projected σ Gas E}
variable {G : Model q m M A.i A.π A.r} (H : Spectral G A.sys)

/-- The concrete quadratic operator used as the Q field of Model.gas. -/
theorem collisionLaw (R : MemoryPDE.R1 q) (m : Maxwell) :
    SlowGas.CollisionLaw q m ((Model.quadratic R).lift m) :=
  fun _ _ hf he => (Model.quadratic R).lift_law hf hf he he

/-- Specialize physical-time transport without changing representatives. -/
theorem transport {T : ℝ≥0} {u v : ℝ → Gas} (h : Transport q m 0 T u v) :
    SlowGas.Transport q m T (fun t => u t) (fun t => v t) := by
  obtain ⟨f,j,hf,hj,hu,hv,he⟩ := h
  exact ⟨f,j,hf,hj,fun t ht => hu t ⟨t.coe_nonneg,ht⟩,
    fun t ht => hv t ⟨t.coe_nonneg,ht⟩,he⟩

theorem background (hM : equilibrium q m M) (T : ℝ) :
    Transport q m 0 T (fun _ => M) 0 := by
  refine ⟨fun _ z => m.value z.2,fun _ _ => 0,
    (SlowGas.maxwell_measurable m).comp measurable_snd.snd,measurable_const,
    fun _ _ => ?_,fun _ _ => ?_,?_⟩
  · filter_upwards [hM] with z hz using hz.symm
  · simp [rhs,density]
  exact Eventually.of_forall fun z t _ => by simp [SlowGas.flow]

include H in
theorem inner : A.Inner G.Q where
  theta b hb := (H.θ_eq b).trans (G.off _ hb.le)
  source b hb w hw := by
    have hp : A.π (A.i b.val + w.val) = b.val := by
      rw [map_add,A.left,show A.π w.val = 0 from w.property,add_zero]
    rw [H.N_eq b w hw,source,hp,G.off _ hb.le,zero_smul,add_zero]
    rfl

theorem reflect_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem reverse_reverse (T : ℝ) (n : ℝ → Gas) :
    reverse T (reverse T n) = n := by funext t; simp [reverse]

/-- On the inner disk the damping term in the slow equation vanishes. -/
theorem slow_iff {T : ℝ≥0} {x : ℝ → SlowGas.Base A.r E} {n : ℝ → Gas}
    (hx : ∀ s ∈ Icc (0:ℝ) T, ‖(x s).val‖ < A.r.δ)
    (hn : ∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ) :
    A.sys.Slow T x n ↔
      IntegralCurve T (fun t => (x (T-t)).val)
        (fun t => H.B (x (T-t)).val + H.πs (n (T-t))) := by
  have he := H.slow_eq (x := x) (n := reverse T n) T.coe_nonneg
    (fun t ht => hn _ (reflect_mem ht))
  rw [reverse_reverse] at he
  have hv : EqOn (fun t => H.B (x (T-t)).val + A.sys.θ (x (T-t)) • (x (T-t)).val +
      H.πs (n (T-t))) (fun t => H.B (x (T-t)).val + H.πs (n (T-t))) (Icc (0:ℝ) T) := by
    intro t ht
    dsimp only
    rw [(inner H).theta _ (hx _ (reflect_mem ht)),zero_smul,add_zero]
  exact he.trans ⟨Spectral.integral_congr T.coe_nonneg (fun _ _ => rfl) hv,
    Spectral.integral_congr T.coe_nonneg (fun _ _ => rfl) hv.symm⟩

theorem slow_formula [CompleteSpace E] (hG : Generates D H.B)
    (T : ℝ≥0) (x : ℝ≥0 → E) (hx : ∀ t, ‖x t‖ < A.r.δ) (n : ℝ → Gas)
    (cx : Continuous x) (cn : ContinuousOn n (Icc 0 T))
    (hn : ∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ)
    (he : ∀ t ≤ T, x t = D.S t (x 0) +
      ∫ s in Ioc (0:ℝ) t, D.S (t - s) (H.πs (n ((T:ℝ)-s)))) :
    A.sys.Slow T (A.reverse x hx T) n := by
  apply (slow_iff H (T := T) (x := A.reverse x hx T) (fun _ _ => hx _) hn).mpr
  simp only [SlowGas.Chart.reverse, SlowGas.Chart.pt, sub_sub_cancel]
  apply hG.integralCurve
  · exact (cx.comp continuous_real_toNNReal).continuousOn
  · exact H.πs.continuous.comp_continuousOn
      (cn.comp (continuous_const.sub continuous_id').continuousOn (fun _ ht => reflect_mem ht))
  · intro t ht
    simpa only [Real.coe_toNNReal _ ht.1,Real.toNNReal_zero] using
      he t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

/-- The inclusion J turns the projected slow state into precisely the
starred source needed on the right side of the lifted equation. -/
theorem slow_lift (T : ℝ≥0) (x : ℝ → SlowGas.Base A.r E) (n : ℝ → Gas)
    (hx : ∀ s ∈ Icc (0:ℝ) T, ‖(x s).val‖ < A.r.δ)
    (cn : ContinuousOn n (Icc 0 T))
    (hn : ∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ) (he : A.sys.Slow T x n) :
    ∃ R : Orbit, A.projectedSource q m H.πs T n R ∧
      SlowGas.Transport q m T (A.slowField T x)
        (fun t => SlowGas.linearized G.Q M (A.slowField T x t) + R t) := by
  let w := fun s : ℝ => H.πs (n ((T:ℝ)-s))
  refine ⟨fun t => G.J (A.i (w t)), fun _ _ => G.incl _, ?_⟩
  exact transport (T := T) (H.lift (x := fun t => (x (T-t)).val) (w := w)
    T.coe_nonneg ((slow_iff H (T := T) hx hn).mp he) (by
      have hw : ContinuousOn w (Icc 0 T) := H.πs.continuous.comp_continuousOn
        (cn.comp (continuous_const.sub continuous_id').continuousOn (fun _ ht => reflect_mem ht))
      let y := IccExtend T.coe_nonneg ((Icc (0:ℝ) T).domRestrict w)
      have hy : Continuous y := (continuousOn_iff_continuous_domRestrict.mp hw).Icc_extend'
      have eq : EqOn w y (Icc 0 T) := by
        intro t ht
        exact (IccExtend_of_mem T.coe_nonneg ((Icc (0:ℝ) T).domRestrict w) ht).symm
      rw [Set.indicator_congr eq]
      exact hy.stronglyMeasurable.indicator measurableSet_Icc))

/-- Subtract the stationary Maxwellian from the physical fast equation.
Injectivity of the starred weight identifies any representative R supplied
by the slow lift with the source in the complementary equation. -/
theorem fast_lift (T : ℝ≥0) (a : ℝ → ℝ) (n : ℝ → Gas) (z : ℝ → ↥A.π.ker) (R : Orbit)
    (ha : ∀ s ∈ Icc (0:ℝ) T, a s = 0)
    (hn : ∀ s ∈ Icc (0:ℝ) T, ‖n s‖ ≤ A.r.ε * A.r.δ)
    (hz : ∀ s ∈ Icc (0:ℝ) T, ‖z s‖ ≤ A.r.δ)
    (he : A.sys.Fast T a n z) (hr : A.projectedSource q m H.πs T n R) :
    SlowGas.Transport q m T (A.fastField T z)
      (fun t => SlowGas.linearized G.Q M (A.fastField T z t) + (n ((T:ℝ)-t) - R t)) := by
  have hi := H.fast_eq (z := z) (n := reverse T n) (a := a) (k := fun _ => 0)
    T.coe_nonneg (fun _ _ => ⟨le_rfl,G.κnn⟩) continuousOn_const
    (fun _ ht => ha _ (reflect_mem ht))
    ⟨max A.r.δ (A.r.ε * A.r.δ),fun t ht =>
      ⟨(hz _ (reflect_mem ht)).trans (le_max_left _ _),
       (hn _ (reflect_mem ht)).trans (le_max_right _ _)⟩⟩
  rw [reverse_reverse] at hi
  have h := transport (T := T) ((hi.mp he).sub (background G.eq T))
  refine h.congr (fun t _ => add_sub_cancel_left M _) ?_
  intro t ht
  have eq : R t = G.J (A.i (H.πs (n ((T:ℝ)-t)))) := by
    apply SlowGas.starRhs_ext q m
    filter_upwards [hr t ht,G.incl (A.i (H.πs (n ((T:ℝ)-t))))] with p hp hp'
    exact hp.trans hp'.symm
  rw [eq]
  simp only [Pi.sub_apply, Pi.zero_apply, fastForce, zero_smul, sub_zero]
  rfl

end ExactFluid.StarChart
end
