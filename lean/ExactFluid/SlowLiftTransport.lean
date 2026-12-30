-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveOperators
public import ExactFluid.SlowLiftCurve
public import ExactFluid.SplitBridge

@[expose] public section
noncomputable section
namespace ExactFluid.PositiveFlow.Model.SlowLift
open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold SplitProjection SpectralSplit
open SlowGas (Rep)
open scoped NNReal ENNReal RealInnerProductSpace

variable {q T a b γ : ℝ} {m : Maxwell} {M : Gas} {r : Rates}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Flow E} {i : E →L[ℝ] Gas} {p : Gas →L[ℝ] E}
variable {A : Model q m M i p r}

/-! The positive model specifies the diagonal collision law. Polarization
identifies its linearization with the physical cross terms even when its
bilinear extension has not been chosen symmetric. -/

theorem add_rhs (q : ℝ) (m : Maxwell) (x y : Gas) :
    ∀ᵐ z, rhs q m (x+y) z = rhs q m x z + rhs q m y z := by
  filter_upwards [SlowGas.density_add q x y] with z hz
  simp only [rhs,hz,mul_add]

theorem scale_density (q : ℝ) (c : ℝ) (x : Gas) :
    ∀ᵐ z, density q (c • x) z = c * density q x z := by
  filter_upwards [Lp.coeFn_smul c x] with z hz
  simp only [density,hz,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

theorem ext_rhs {x y : Gas} (h : ∀ᵐ z, rhs q m x z = rhs q m y z) : x = y := by
  apply SlowGas.density_ext q
  filter_upwards [h] with z hz
  exact mul_left_cancel₀ ((MemoryPDE.frequency m).nu_pos z.2).ne' hz

theorem linear_eq (A : Model q m M i p r) (B : MemoryPDE.R1 q) (x : Gas) :
    A.linear x = (quadratic B).lift m M x + (quadratic B).lift m x M := by
  let C := (quadratic B).lift m
  have diag (y : Gas) : A.Q y y = C y y := by
    have h := SlowGas.measurable_density q y
    apply ext_rhs (q := q) (m := m)
    filter_upwards [A.collisionLaw y _ h ae_eq_rfl,
      (quadratic B).lift_law (m := m) h h ae_eq_rfl ae_eq_rfl] with z ha hb
    exact ha.trans hb.symm
  have pol (U : SlowGas.Quadratic) :
      U M x + U x M = U (M+x) (M+x) - U M M - U x x := by
    rw [map_add U]
    change _ = U M (M+x) + U x (M+x) - _ - _
    rw [map_add,map_add]
    abel
  exact (pol A.Q).trans (by rw [diag,diag,diag]; exact (pol C).symm)

theorem linear_rhs (A : Model q m M i p r) (B : MemoryPDE.R1 q)
    {x : Gas} {g : Phase → ℝ} (hg : Measurable g) (he : g =ᵐ[volume] density q x) :
    ∀ᵐ z, rhs q m (A.linear x) z =
      2 * collision m.value (fun v => g (z.1,v)) z.2 := by
  have hm : Measurable (fun z : Phase => m.value z.2) :=
    (SlowGas.maxwell_measurable m).comp measurable_snd
  have hM : (fun z : Phase => m.value z.2) =ᵐ[volume] density q M := EventuallyEq.symm A.eq
  rw [linear_eq A B]
  filter_upwards [add_rhs q m ((quadratic B).lift m M x) ((quadratic B).lift m x M),
    (quadratic B).lift_law (m := m) hm hg hM he,
    (quadratic B).lift_law (m := m) hg hm he hM] with z hz h₁ h₂
  rw [hz,h₁,h₂]
  change collision m.value _ _ + collision _ m.value _ = _
  rw [MemoryPDE.collision_symm _ m.value,two_mul]

def cross (m : Maxwell) (f : Rep) : Rep := fun t z =>
  2 * collision m.value (fun v => f t (z.1,v)) z.2

theorem cross_meas (m : Maxwell) {f : Rep} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (cross m f)) := by
  have h := (LinearSource.applyK_meas m MeasurableSet.univ hf).sub
    (((MemoryPDE.measurable_nu m).comp measurable_snd.snd).mul hf)
  convert h using 1
  funext u
  simp [LinearSource.applyK,LinearSource.K,Function.uncurry,cross]

section Actual
variable {P : Evolution Spectrum.Space} {Q : Splitting P.S γ}
    {F : Flow (realSlow P.S γ)} (D : SplitProjection.Split q m F)
    (U : Model q m M D.i D.data r)

/-- Homogeneous characteristic solutions for actual slow vectors. -/
theorem homogeneous (B : MemoryPDE.R1 q) (hL : SplitBridge.Matches Q F)
    (hj : ∀ e, SplitBridge.up (D.j e) = e)
    (hS : Spectrum.linearFlow m (SpectralSplit.flow P.S)) (e : realSlow P.S γ) :
    Transport q m 0 T (fun t => D.i (F.R t e)) (fun t => U.linear (D.i (F.R t e))) := by
  obtain ⟨f,hf,he,hi⟩ := hS.2 e Complex.reCLM
  have rep (t : ℝ) (ht : t ∈ Icc 0 T) :
      f t =ᵐ[volume] density q (D.i (F.R t e)) := by
    filter_upwards [he t ht.1, SplitBridge.slow_actual D hj (F.R t e)] with z hz hz'
    change f t z = (Spectrum.actual m (P.S t e) z).re at hz
    rw [← hL.intertwine ht.1 e,hz',Complex.ofReal_re] at hz
    exact hz
  refine ⟨f,cross m f,hf,cross_meas m hf,rep,fun t ht => ?_,?_⟩
  · exact EventuallyEq.symm (linear_rhs U B (hf.comp measurable_prodMk_left) (rep t ht))
  filter_upwards [hi] with z hz t ht
  have h0 : SlowGas.flow 0 z = z := by simp [SlowGas.flow,SlowGas.travel_zero]
  rw [h0]
  exact hz ⟨t,ht.1⟩

end Actual

/-- Product rule along a characteristic, including the starred inclusion
on the term in which the scalar is differentiated. -/
theorem transport_mul (A : Model q m M i p r) {u H : ℝ → Gas}
    {c d : ℝ → ℝ} (ht : 0 ≤ T) (hc : IntegralCurve T c d)
    (hd : Measurable ((Icc 0 T).indicator d)) (hu : Transport q m 0 T u H) :
    Transport q m 0 T (fun t => c t • u t)
      (fun t => c t • H t + d t • A.J (u t)) := by
  classical
  obtain ⟨f,j,hf,hj,he,hk,hi⟩ := hu
  let C := (Icc 0 T).indicator c
  let V := (Icc 0 T).indicator d
  have hm : Measurable C := by
    rw [show C = (Icc 0 T).piecewise c 0 by
      funext t; by_cases ht : t ∈ Icc 0 T <;> simp [ht,C]]
    exact (Spectral.continuous ht hc).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Icc
  have hC : EqOn C c (Icc 0 T) := fun _ h => indicator_of_mem h _
  have hV : EqOn V d (Icc 0 T) := fun _ h => indicator_of_mem h _
  refine ⟨fun t z => C t * f t z, fun t z => V t * f t z + C t * j t z,
    (hm.comp measurable_fst).mul hf, ((hd.comp measurable_fst).mul hf).add
      ((hm.comp measurable_fst).mul hj),fun t h => ?_,fun t h => ?_,?_⟩
  · filter_upwards [he t h,scale_density q (c t) (u t)] with z hz h'
    rw [hC h,hz,h']
  · filter_upwards [he t h,hk t h,A.incl (u t),
      add_rhs q m (c t • H t) (d t • A.J (u t)),
      scale_density q (c t) (H t),scale_density q (d t) (A.J (u t))]
      with z hz hjz ha hs he' hk'
    rw [hC h,hV h,hz,hjz,← ha,hs]
    simp only [rhs,he',hk']
    ring
  filter_upwards [hi] with z hz
  exact curve_mul ht (Spectral.integral_congr ht hC.symm hV.symm hc)
    (show IntegralCurve T (fun s => f s (SlowGas.flow s z))
      (fun s => j s (SlowGas.flow s z)) from hz)

theorem transport_sum {ι : Type} (s : Finset ι) (u H : ι → ℝ → Gas)
    (h : ∀ j, Transport q m 0 T (u j) (H j)) :
    Transport q m 0 T (fun t => ∑ j ∈ s, u j t) (fun t => ∑ j ∈ s, H j t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨0,0,measurable_const,measurable_const,fun _ _ => ?_,fun _ _ => ?_,?_⟩
    · simp [density]
    · simp [rhs,density]
    · simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end ExactFluid.PositiveFlow.Model.SlowLift
