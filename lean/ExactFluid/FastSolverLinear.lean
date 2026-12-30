-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveFlow
public import ExactFluid.LinearSource
public import ExactFluid.SplitProjection

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver
open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph
open MemoryPDE hiding flow
open Memory (weight)
open SlowGas (flow)
open scoped ENNReal

variable {q T b : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {r : Rates}
variable {k : ℝ → ℝ} {x : Gas} {g N : ℝ → Gas}

/-- The normalization in both modules is division by the same collision frequency. -/
theorem inclusion_eq (A : Model q m M i P r) : A.J = SplitProjection.J m := by
  ext1 u
  apply Lp.ext
  filter_upwards [A.incl u, SplitProjection.Jfield_eq m u] with z hz hw
  change (A.J u) z = SplitProjection.Jfield m u z
  rw [hw, eq_div_iff ((frequency m).nu_pos _).ne', mul_comm]
  apply (div_left_inj₀ (poly_pos q z.2).ne').mp
  rw [mul_div_assoc]
  exact hz

/-- An intrinsic representative is enough, even if the path in Gas is not
strongly measurable. The bound is on each time slice, including endpoints. -/
theorem source_rep (q : ℝ) (m : Maxwell) (hn : Joint 0 T N)
    (hb : 0 ≤ b) (hN : ∀ t ∈ Icc 0 T, ‖N t‖ ≤ b) :
    ∃ n, LinearSource.Source q m T N n b := by
  obtain ⟨f,hf,he⟩ := hn.physical q
  refine ⟨fun p => f p.1 p.2 * nu m p.2.2,
    hf.mul ((measurable_nu m).comp measurable_snd.snd),hb,hN,fun t ht => ?_⟩
  filter_upwards [he t ht] with z hz
  rw [hz]

def force (A : Model q m M i P r) (k : ℝ → ℝ) (N g : ℝ → Gas) (s : ℝ) :=
  A.linear (g s) + N s - k s • A.J (g s)

open LinearSource (applyK applyK_meas line Represents Bound Equation)

variable {f n : LinearSource.Rep} {A : Model q m M i P r}

/-- In physical units K already includes the frequency term. -/
def drift (m : Maxwell) (k : ℝ → ℝ) (f : LinearSource.Rep) : LinearSource.Rep :=
  fun p => applyK m univ f p - (nu m p.2.2 + k p.1) * f p

theorem meas_drift (m : Maxwell) (hk : Measurable k) (hf : Measurable f) :
    Measurable (drift m k f) :=
  (applyK_meas m MeasurableSet.univ hf).sub
    ((((measurable_nu m).comp measurable_snd.snd).add (hk.comp measurable_fst)).mul hf)

theorem drift_line (m : Maxwell) (k : ℝ → ℝ) (f n : LinearSource.Rep) (z : Phase) :
    LinearSource.rhs m k univ f n z = fun s => n (s,flow s z) + drift m k f (s,flow s z) := by
  funext s
  simp only [LinearSource.rhs,line,Pi.add_apply,drift,flow,add_sub_assoc]

theorem expand (A : Model q m M i P r) (u : Gas) :
    A.Q (M+u) (M+u) = A.linear u + A.Q u u := by
  unfold Model.linear
  rw [map_add A.Q]
  change A.Q M (M+u) + A.Q u (M+u) = _
  rw [map_add,map_add,A.equilibrium_zero,zero_add,add_assoc]

theorem drift_rep (A : Model q m M i P r) (R : R1 q) (k : ℝ → ℝ)
    (hf : Bound q 0 T f b) (he : Represents q T g f) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ᵐ z : Phase, drift m k f (s,z) =
      PositiveFlow.rhs q m (A.linear (g s)) z - k s * density q (g s) z := by
  let v := fun z : Phase => f (s,z)
  have hv : Measurable v := hf.meas.comp (measurable_const.prodMk measurable_id)
  have hv' : ∀ᵐ z, m.value z.2 + v z = density q (M+g s) z := by
    filter_upwards [A.eq,he s hs,SlowGas.density_add q M (g s)] with z hz hw hu
    exact (congrArg₂ (· + ·) hz.symm hw).trans hu.symm
  have hsum := A.collisionLaw _ _ (((SlowGas.maxwell_measurable m).comp measurable_snd).add hv) hv'
  rw [expand] at hsum
  have hm : Measurable (fun z => PositiveFlow.rhs q m (A.linear (g s)) z) :=
    ((measurable_nu m).comp measurable_snd).mul (SlowGas.measurable_density _ _)
  have hleft : Measurable (fun z : Phase => drift m k f (s,z)) :=
    ((applyK_meas m MeasurableSet.univ hf.meas).comp
      (measurable_const.prodMk measurable_id)).sub
        ((((measurable_nu m).comp measurable_snd).add (measurable_const (a := k s))).mul hv)
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun hleft (hm.sub ((measurable_const (a := k s)).mul
      (SlowGas.measurable_density q (g s)))))).mpr
  filter_upwards [hf.slice hs, Measure.ae_ae_of_ae_prod hsum,
    Measure.ae_ae_of_ae_prod (A.collisionLaw _ v hv (he s hs)),
    Measure.ae_ae_of_ae_prod (Model.rhs_add q m (A.linear (g s)) (A.Q (g s) (g s))),
    Measure.ae_ae_of_ae_prod (he s hs)] with y hy h₁ h₂ h₃ h₄
  filter_upwards [h₁,h₂,h₃,h₄,collision_expand R hy m] with w hw hw' hadd hvw hex
  let l := fun u => f (s,y,u)
  change _ = collision (m.value+l) (m.value+l) w at hw
  change _ = collision l l w at hw'
  rw [hadd,hw',hex] at hw
  simp only [drift,applyK,indicator_of_mem (mem_univ _),LinearSource.K, Pi.sub_apply, Pi.mul_apply,
    add_right_cancel hw,← hvw]
  ring

theorem force_rep (A : Model q m M i P r) (R : R1 q) (k : ℝ → ℝ) (N : ℝ → Gas)
    (hf : Bound q 0 T f b) (he : Represents q T g f) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ᵐ z : Phase, PositiveFlow.rhs q m (force A k N g s) z =
      density q (N s) z * nu m z.2 + drift m k f (s,z) := by
  filter_upwards [drift_rep A R k hf he hs,
    Model.density_sub q (A.linear (g s) + N s) (k s • A.J (g s)),
    Model.rhs_add q m (A.linear (g s)) (N s),
    Model.rhs_smul q m (k s) (A.J (g s)), A.incl (g s)] with z hd hs' ha hk hi
  rw [hd,force,PositiveFlow.rhs,hs',mul_sub]
  unfold PositiveFlow.rhs at ha hk hi ⊢
  rw [ha,hk,hi]
  ring


theorem toTransport (A : Model q m M i P r) (R : R1 q) (hT : 0 ≤ T)
    (h : Equation q m univ T k x N g) :
    Transport q m 0 T g (force A k N g) := by
  have hinit := h.initial hT
  obtain ⟨hk,n,f,a,b,hn,hf,he,hl⟩ := h
  refine ⟨Function.curry f, Function.curry (n + drift m k f),hf.meas,
    hn.meas.add (meas_drift m hk.meas hf.meas),he,fun s hs => ?_,?_⟩
  · filter_upwards [hn.rep s hs,force_rep A R k N hf he hs] with z hnz hz
    exact (congrArg (· + drift m k f (s,z)) hnz).trans hz.symm
  filter_upwards [hl,he 0 ⟨le_rfl,hT⟩] with z hz hez t ht
  have hu := hz t ht
  rw [drift_line,← hinit] at hu
  simp only [Function.curry,Pi.add_apply]
  rw [show flow 0 z = z by simp [flow,SlowGas.travel_zero],hez]
  exact hu

/-- Recover the source by subtracting the measurable drift from the
transport representative. No assumption on a pre-projection representative
is needed here, even at exceptional individual times. -/
theorem ofTransport (A : Model q m M i P r) (R : R1 q) (hT : 0 ≤ T)
    (hk : LinearSource.Damping T k)
    (hg : ∃ b, ∀ t ∈ Icc 0 T, ‖g t‖ ≤ b) (hn : ∃ a, ∀ t ∈ Icc 0 T, ‖N t‖ ≤ a)
    (h : Transport q m 0 T g (force A k N g)) :
    Equation q m univ T k (g 0) N g := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hg
  obtain ⟨u,j,hu,hj,he,hs,hl⟩ := h
  let f := Function.uncurry u
  let n := Function.uncurry j - drift m k f
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hrep : Represents q T g f := he
  have hf : Bound q 0 T f b := by
    refine ⟨hu,(norm_nonneg _).trans (hb 0 h₀),fun t ht => ?_⟩
    filter_upwards [hrep.control ht] with z hz
    simpa [weight] using hz.trans (hb t ht)
  refine ⟨hk,n,f,a,b,⟨hj.sub (meas_drift m hk.meas hu),
    (norm_nonneg _).trans (ha 0 h₀),ha,fun s hst => ?_⟩,hf,hrep,?_⟩
  · filter_upwards [hs s hst,force_rep A R k N hf hrep hst] with z hz hw
    change j s z - drift m k f (s,z) = _
    rw [hz,hw,add_sub_cancel_right]
  filter_upwards [hl,he 0 h₀] with z hz hzero t ht
  rw [drift_line]
  have eq : (fun s => n (s,flow s z) + drift m k f (s,flow s z)) =
      fun s => j s (flow s z) := by
    funext s
    exact sub_add_cancel _ _
  rw [eq]
  have hline := hz t ht
  rw [show flow 0 z = z by simp [flow,SlowGas.travel_zero], hzero] at hline
  exact hline

end ExactFluid.FastSolver
end
