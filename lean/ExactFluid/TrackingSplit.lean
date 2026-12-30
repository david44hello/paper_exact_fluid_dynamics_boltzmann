-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingLinear
public import ExactFluid.SplitProjection

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. The fast boundary problem from the initial-value and spectral estimates. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


open SplitProjection
open Real (exp)
variable {m : Maxwell} {q γ K B C : ℝ} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {L : Flow E} {D : Split q m L}
  {N u : Orbit}

/-- Extension to real time for the integrals on nonnegative intervals. -/
def realTime (u : Orbit) (r : ℝ) := u r.toNNReal

@[simp] theorem realTime_val (u : Orbit) (t : ℝ≥0) : realTime u t = u t := by
  simp [realTime]

def LocalBound (u : Orbit) : Prop :=
  ∀ T : ℝ≥0, ∃ b, ∀ t ≤ T, ‖u t‖ ≤ b

/-- Just the initial-value existence assertion at θ=0, with arbitrary
initial data. Neither a boundary value at infinity nor a decay estimate
for the homogeneous or forced solution is included. -/
def Cauchy (m : Maxwell) (q : ℝ) : Prop :=
  ∀ N : Orbit, Joint N → (∃ B, ∀ t, ‖N t‖ ≤ B) → ∀ x : Gas,
    ∃ u : Orbit, Mild m q N u ∧ u 0 = x ∧ LocalBound u

/-- Only the integrated slow formula and the fast source estimate on
finite intervals from Lemma 2.3 are used. -/
def Windows (D : Split q m L) (γ K : ℝ) : Prop :=
  ∀ {N u : Orbit}, Mild m q N u → LocalBound u → (∃ B, ∀ t, ‖N t‖ ≤ B) →
    ∀ T ≥ (0:ℝ),
      L.Slow 0 T (D.data (u 0)) (fun s => D.src (realTime N s)) (fun t => D.data (realTime u t)) ∧
      ∀ t ∈ Icc 0 T, ‖D.fast (realTime u t)‖ ≤
        K * (exp (-γ*t)*‖D.fast (u 0)‖ + budget γ t (realTime N))

theorem Bound.decay (h : Bound γ u B) (t : ℝ≥0) :
    ‖u t‖ ≤ exp (-γ*t) * B := by
  rw [neg_mul,Real.exp_neg,← div_eq_inv_mul,le_div_iff₀' (Real.exp_pos _)]
  exact h t

theorem Bound.uniform (h : Bound γ u B) (hγ : 0 ≤ γ) (t : ℝ≥0) : ‖u t‖ ≤ B :=
  (h.decay t).trans (mul_le_of_le_one_left h.nonneg
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) t.coe_nonneg)))

theorem Bound.localBound (h : Bound γ u B) (hγ : 0 ≤ γ) : LocalBound u :=
  fun _ => ⟨B,fun t _ => h.uniform hγ t⟩

theorem Bound.real (h : Bound γ u B) (s : ℝ) (hs : 0 ≤ s) :
    ‖realTime u s‖ ≤ exp (-γ*s)*B := by
  simpa only [realTime,Real.coe_toNNReal _ hs] using h.decay s.toNNReal

theorem Bound.budget (h : Bound γ u B) (t : ℝ) :
    budget γ t (realTime u) ≤ exp (-γ*t) * B := by
  have hb := h.nonneg
  refine csSup_le ⟨0,mem_insert _ _⟩ ?_
  rintro _ (rfl|⟨s,hs,rfl⟩)
  · positivity
  · refine (mul_le_mul_of_nonneg_left (h.real s hs.1.le) (Real.exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,← Real.exp_add]
    ring_nf

def forcing (D : Split q m L) (N : Orbit) (s : ℝ) :=
  L.R (-s) (D.src (realTime N s))

theorem Windows.slow (W : Windows D γ K) (hu : Mild m q N u) (hb : LocalBound u)
    (hN : ∃ B, ∀ t, ‖N t‖ ≤ B) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (forcing D N) volume 0 t ∧
      D.data (realTime u t) = L.R t (D.data (u 0) + ∫ s in (0:ℝ)..t, forcing D N s) := by
  have hh := (W hu hb hN t ht).1 t ⟨ht,le_rfl⟩
  simpa only [Flow.back,Flow.out,phase,Pi.zero_apply,intervalIntegral.integral_zero,
    neg_zero,Real.exp_zero,one_smul,forcing] using! hh

theorem Windows.fast (W : Windows D γ K) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hu : Mild m q N u) (hb : LocalBound u) (hN : Bound γ N B) (t : ℝ≥0) :
    exp (γ*t) * ‖D.fast (u t)‖ ≤ K * (‖D.fast (u 0)‖ + B) := by
  have ht := t.coe_nonneg
  have hh := (W hu hb ⟨B,hN.uniform hγ⟩ t ht).2 t ⟨ht,le_rfl⟩
  rw [realTime_val] at hh
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (hN.budget t) _) hK)) (Real.exp_pos _).le).trans_eq
  rw [← mul_add,mul_left_comm,← mul_assoc (exp _),← Real.exp_add,
    neg_mul,add_neg_cancel,Real.exp_zero,one_mul]

omit [NormedSpace ℝ E] in
theorem locally_measurable {f : ℝ → E}
    (hi : ∀ t ≥ 0, IntervalIntegrable f volume 0 t) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have he : Ioi (0:ℝ) = ⋃ n : ℕ, Ioc (0:ℝ) n := by
    ext s
    simp only [mem_Ioi,mem_iUnion,mem_Ioc]
    exact ⟨fun hs => (exists_nat_gt s).imp (fun _ h => ⟨hs,h.le⟩),fun ⟨_,h,_⟩ => h⟩
  rw [he,aestronglyMeasurable_iUnion_iff]
  intro n
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
    (hi n (by positivity))).aestronglyMeasurable

variable (H : L.Estimates q m)

theorem forcing_bound (D : Split q m L) (hN : Bound γ N B) (s : ℝ) (hs : 0 ≤ s) :
    ‖forcing D N s‖ ≤ (H.C * ‖D.src‖ * B) * exp (-(γ-H.a)*s) := by
  have hc := H.nn
  have hp := hN.nonneg
  apply (H.slow s hs _).trans
  calc
    _ ≤ H.C * exp (H.a*s) * (‖D.src‖ * (exp (-γ*s)*B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (D.src.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN.real s hs) (norm_nonneg _))
    _ = _ := by
      rw [show -(γ-H.a)*s = H.a*s + -γ*s by ring, Real.exp_add]
      ring

theorem forcing_integrable (D : Split q m L) (ha : H.a < γ) (hN : Bound γ N B)
    (hi : ∀ t ≥ 0, IntervalIntegrable (forcing D N) volume 0 t) :
    IntegrableOn (forcing D N) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (sub_pos.mpr ha)) 0).const_mul
    (H.C*‖D.src‖*B)).mono' (locally_measurable hi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact forcing_bound H D hN s hs.le

/-- The slow boundary value obtained by evolving the projected forcing
backwards from infinity. Integration takes place in E only. -/
def terminal (D : Split q m L) (N : Orbit) : E :=
  -(∫ s in Ioi (0:ℝ), forcing D N s)

def slowConstant (D : Split q m L) (γ : ℝ) := H.C * ‖D.src‖ / (γ-H.a)

theorem slowConstant_nonneg (D : Split q m L) (ha : H.a < γ) :
    0 ≤ slowConstant H D γ :=
  div_nonneg (mul_nonneg H.nn (norm_nonneg _)) (sub_pos.mpr ha).le

theorem forcing_shift (D : Split q m L) (hN : Bound γ N B) (s t : ℝ)
    (hs : 0 ≤ s) (hst : t ≤ s) :
    ‖L.R t (forcing D N s)‖ ≤
      (H.C * ‖D.src‖ * B * exp (-H.a*t)) * exp (-(γ-H.a)*s) := by
  have hc := H.nn
  have hp := hN.nonneg
  rw [forcing,← ContinuousLinearMap.comp_apply,← L.group,
    show t + -s = -(s-t) by ring]
  apply (H.slow _ (sub_nonneg.mpr hst) _).trans
  calc
    _ ≤ H.C * exp (H.a*(s-t)) * (‖D.src‖ * (exp (-γ*s)*B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (D.src.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN.real s hs) (norm_nonneg _))
    _ = _ := by
      rw [show -(γ-H.a)*s = H.a*s + -γ*s by ring,
        show H.a*(s-t) = -H.a*t + H.a*s by ring,Real.exp_add,Real.exp_add]
      ring

def Projected (D : Split q m L) (N u : Orbit) : Prop :=
  ∀ t ≥ (0:ℝ), IntervalIntegrable (forcing D N) volume 0 t ∧
    D.data (realTime u t) = L.R t (D.data (u 0) + ∫ s in (0:ℝ)..t, forcing D N s)

variable [CompleteSpace E]

theorem Projected.tail (W : Projected D N u) (ht : D.data (u 0) = terminal D N)
    (hi : IntegrableOn (forcing D N) (Ioi 0)) (t : ℝ≥0) :
    D.data (u t) = -(∫ s in Ioi (t:ℝ), L.R t (forcing D N s)) := by
  have he := (W t t.coe_nonneg).2
  rw [realTime_val,ht,terminal,← intervalIntegral.integral_Ioi_sub_Ioi hi t.coe_nonneg,
    show ∀ a b : E, -a + (a-b) = -b from by intros; abel,map_neg] at he
  rw [he,(L.R t).integral_comp_comm (hi.mono_set (Ioi_subset_Ioi t.coe_nonneg))]

theorem slow_bound (W : Projected D N u) (ha : H.a < γ) (hN : Bound γ N B) (ht : D.data (u 0) = terminal D N)
    (t : ℝ≥0) :
    exp (γ*t) * ‖D.data (u t)‖ ≤ slowConstant H D γ * B := by
  have hi := forcing_integrable H D ha hN (fun r hr => (W r hr).1)
  rw [W.tail ht hi, norm_neg]
  have hneg := neg_lt_zero.mpr (sub_pos.mpr ha)
  let b := H.C * ‖D.src‖ * B * exp (-H.a*t)
  have hnorm : ‖∫ s in Ioi (t:ℝ), L.R t (forcing D N s)‖ ≤
      ∫ s in Ioi (t:ℝ), b * exp (-(γ-H.a)*s) := by
    apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hneg (t:ℝ)).const_mul b)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact forcing_shift H D hN s t (t.coe_nonneg.trans hs.le) hs.le
  refine (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Ioi hneg,neg_div_neg_eq]
  have hexp : exp (γ*t) * exp (-H.a*t) * exp (-(γ-H.a)*t) = 1 := by
    rw [← Real.exp_add,← Real.exp_add,show γ*(t:ℝ)+ -H.a*t + -(γ-H.a)*t = 0 by ring,Real.exp_zero]
  unfold b slowConstant
  calc
    _ = H.C * ‖D.src‖ / (γ-H.a) * B *
        (exp (γ*t) * exp (-H.a*t) * exp (-(γ-H.a)*t)) := by ring
    _ = _ := by rw [hexp,mul_one]

omit [CompleteSpace E] in
theorem slow_zero (W : Projected D 0 u) (ha : H.a < γ)
    (hb : Bound γ u B) : ∀ t, D.data (u t) = 0 := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      D.data (realTime u t) = L.R t (D.data (u 0)) := by
    simpa [forcing,realTime] using
      (W t ht).2
  have h0 : D.data (u 0) = 0 := by
    have hd := Flow.Estimates.decay (sub_pos.mpr ha) (H.C * ‖D.data‖ * B)
    have hz : Tendsto (fun _ : ℝ => ‖D.data (u 0)‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      have hk := H.slow t ht (D.data (realTime u t))
      rw [he t ht,L.inv] at hk
      apply hk.trans
      rw [← he t ht]
      refine (mul_le_mul_of_nonneg_left ((D.data.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb.real t ht) (norm_nonneg _)))
          (mul_nonneg H.nn (Real.exp_pos _).le)).trans_eq ?_
      rw [show -(γ-H.a)*t = H.a*t + -γ*t by ring,Real.exp_add]
      ring
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hz)
  intro t
  have h := he t t.coe_nonneg
  rwa [realTime_val,h0,map_zero] at h

omit [CompleteSpace E] in
theorem boundary_unique (R : R1 q) {M : Gas} (hM : equilibrium q m M)
    (W : Windows D γ K) (ha : H.a < γ) (hK : 0 ≤ K) {v : Orbit}
    (hu : Mild m q N u) (hv : Mild m q N v)
    (hi : Tracking.fast D.i D.data (u 0) = Tracking.fast D.i D.data (v 0))
    (hbu : ∃ A, Bound γ u A) (hbv : ∃ B, Bound γ v B) : u = v := by
  obtain ⟨A,ha'⟩ := hbu
  obtain ⟨B,hb'⟩ := hbv
  have hγ := (H.pos.trans ha).le
  have hlin : Mild m q 0 (u-v) := by
    simpa only [neg_one_smul,← sub_eq_add_neg,sub_self] using
      Mild.add R (MemoryPDE.frequency m) hM hu
        (Mild.smul R (MemoryPDE.frequency m) hM hv (-1))
  have hb : Bound γ (u-v) (A+‖(-1:ℝ)‖*B) := by
    simpa only [neg_one_smul,← sub_eq_add_neg] using ha'.add (hb'.smul (-1))
  have hs := slow_zero H (D := D) (u := u-v) (W.slow hlin (hb.localBound hγ) ⟨0,by simp⟩) ha hb
  have h0 : D.fast ((u-v) 0) = 0 := by
    rw [Pi.sub_apply,map_sub]
    exact sub_eq_zero.mpr hi
  have hzn : Bound γ 0 0 := by intro t; simp
  funext t
  have hf := W.fast hK hγ hlin (hb.localBound hγ) hzn t
  rw [h0,norm_zero,zero_add,mul_zero] at hf
  have hz := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hf (Real.exp_pos _)) (norm_nonneg _))
  change (u-v) t - D.i (D.data ((u-v) t)) = 0 at hz
  rwa [hs t,map_zero,sub_zero,Pi.sub_apply,sub_eq_zero] at hz

def responseConstant (D : Split q m L) (γ K : ℝ) :=
  K * (1 + ‖D.fast‖) + ‖D.i‖ * slowConstant H D γ

theorem combined_estimate (W : Windows D γ K) (ha : H.a < γ) (hK : 0 ≤ K)
    (hu : Mild m q N u) (hb : LocalBound u) (hN : Bound γ N B)
    (ht : D.data (u 0) = terminal D N) {b : Gas} (hx : D.fast (u 0) = D.fast b) :
    Bound γ u (responseConstant H D γ K * (B+‖b‖)) := by
  intro t
  have hγ := (H.pos.trans ha).le
  have hB := hN.nonneg
  have hS := slowConstant_nonneg H D ha
  have hf := W.fast hK hγ hu hb hN t
  rw [hx] at hf
  have he : u t = D.fast (u t) + D.i (D.data (u t)) := (sub_add_cancel _ _).symm
  have hle : ‖u t‖ ≤ ‖D.fast (u t)‖ + ‖D.i‖ * ‖D.data (u t)‖ :=
    (congrArg norm he).trans_le ((norm_add_le _ _).trans
      (add_le_add_right (D.i.le_opNorm _) _))
  refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans ?_
  rw [mul_add,mul_left_comm (exp _) ‖D.i‖]
  refine (add_le_add hf (mul_le_mul_of_nonneg_left (slow_bound H (W.slow hu hb ⟨B,hN.uniform hγ⟩) ha hN ht t)
    (norm_nonneg _))).trans ?_
  unfold responseConstant
  linarith only [mul_le_mul_of_nonneg_left (D.fast.le_opNorm b) hK,
    mul_nonneg (mul_nonneg hK (norm_nonneg D.fast)) hB,
    mul_nonneg hK (norm_nonneg b), mul_nonneg (mul_nonneg (norm_nonneg D.i) hS) (norm_nonneg b)]

/-- Solve the mixed boundary problem by prescribing the fast datum and
computing the missing slow datum from the future projected forcing. -/
theorem solver_of_windows (R : R1 q) {M : Gas} (hM : equilibrium q m M)
    (W : Windows D γ K) (ha : H.a < γ) (hK : 0 ≤ K) (ivp : Cauchy m q) :
    LinearSolver m q γ D.i D.data (responseConstant H D γ K) where
  nonneg := by
    have hs := slowConstant_nonneg H D ha
    unfold responseConstant
    positivity
  unique := boundary_unique H R hM W ha hK
  exists_bound := by
    intro N B hj hN b
    have hnb : ∃ A, ∀ t, ‖N t‖ ≤ A := ⟨B,hN.uniform (H.pos.trans ha).le⟩
    let x := D.fast b + D.i (terminal D N)
    obtain ⟨u,hu,he,hb⟩ := ivp N hj hnb x
    have hp : D.data (u 0) = terminal D N := by rw [he]; simp [x]
    have hf : D.fast (u 0) = D.fast b := by
      change u 0 - D.i (D.data (u 0)) = _
      rw [hp,he]
      exact add_sub_cancel_right _ _
    exact ⟨u,hu,hf,combined_estimate H W ha hK hu hb hN hp hf⟩

/-- Exactly the finite-window compatibility hypotheses consumed by
SplitProjection.lemma_2_3. The same constants work at every endpoint.
For tracking, the damping parameter θ in that lemma is zero. -/
def WindowInputs (q : ℝ) (m : Maxwell) (L : Flow E) (γ C : ℝ) : Prop :=
  ∀ T ≥ (0:ℝ), ∃ Sol : Gas → (ℝ → Gas) → (ℝ → Gas) → Prop,
    LinearLaws q m L 0 T Sol ∧ WZLaw q m L 0 γ C T Sol ∧
    ∀ {N u : Orbit}, Mild m q N u → LocalBound u → (∃ B, ∀ t, ‖N t‖ ≤ B) →
      Nonempty (Cutoffs q m L 0 T (u 0) (realTime N) (realTime u)) ∧
      Sol (u 0) (realTime N) (realTime u)

omit [CompleteSpace E] in
theorem windows_of_propagation (W : WindowInputs q m L γ C)
    (hp : UniformPropagation D γ C K) : Windows D γ K := by
  intro N u hu hb hN T hT
  obtain ⟨Sol,hl,hw,h⟩ := W T hT
  obtain ⟨⟨c⟩,hg⟩ := h hu hb hN
  obtain ⟨B,hb'⟩ := hN
  have hB := (norm_nonneg _).trans (hb' 0)
  have hθ : IntervalIntegrable (0 : ℝ → ℝ) volume 0 T := intervalIntegrable_const
  have he := hp hT hθ (fun _ _ => le_rfl) hB (fun s _ => hb' s.toNNReal) hl hw c hg
  exact ⟨he.integrated,he.estimate⟩

theorem solver_of_propagation (R : R1 q) {M : Gas} (hM : equilibrium q m M)
    (W : WindowInputs q m L γ C) (ha : H.a < γ) (hK : 0 ≤ K)
    (hp : UniformPropagation D γ C K) (ivp : Cauchy m q) :
    LinearSolver m q γ D.i D.data (responseConstant H D γ K) :=
  solver_of_windows H R hM (windows_of_propagation W hp) ha hK ivp

variable [FiniteDimensional ℝ E] {ι : Type} [Fintype ι]

/-- Direct use of Lemma 2.3. The conclusion supplies the linear boundary
solver without postulating weighted solution maps or their uniqueness. -/
theorem solver_of_split (R : R1 q) {M : Gas} (hM : equilibrium q m M)
    (e : Module.Basis ι ℝ E) (I : Lift q m L) {b : ℝ} (ha : H.a < γ) (hgap : γ < b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hf : I.Decay b K) (W : WindowInputs q m L γ C)
    (ivp : Cauchy m q) :
    ∃ C₀, LinearSolver m q γ I.i (split H e I).data C₀ := by
  obtain ⟨_,A,hA,hp⟩ := lemma_2_3 H e I (by linarith [R.exponent]) ha hgap hC hK hf
  exact ⟨_,solver_of_propagation H R hM W ha hA hp ivp⟩

end
end ExactFluid.TrackingSpace
