-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitAssembly
public import ExactFluid.FastSolverLinear

@[expose] public section
noncomputable section
namespace ExactFluid.MeasurablePast

open MeasureTheory Set Filter Topology SplitProjection
open LinearSource (Equation Setup Damping)
open Real (exp)

/-! # Solutions with a past (after Lemma 2.3)

Physical times are arbitrary reals. On [s,T] the elapsed clock is u ↦ s+u.
The coefficient can be extended by zero after T. The finite equation uses a
single exceptional set of characteristics for all terminal times. -/

variable {q V η γ C s t T R B : ℝ} {m : Maxwell}
variable {θ k : ℝ → ℝ} {x : Gas} {N g z w : ℝ → Gas}

section Restriction
open LinearSource (Rep line)
open SlowGas (flow flow_preserves travel_time travel_zero)

private def later (d : ℝ) (f : Rep) : Rep := fun p => f (d+p.1,p.2)

private theorem meas_later (d : ℝ) {f : Rep} (hf : Measurable f) :
    Measurable (later d f) :=
  hf.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

private theorem flow_later (d u : ℝ) (y : Phase) :
    flow (d+u) (flow (-d) y) = flow u y := by
  simp only [flow,travel_time,neg_add_cancel_left]

private theorem rhs_later (d : ℝ) (m : Maxwell) (k : ℝ → ℝ)
    (f n : Rep) (y : Phase) :
    LinearSource.rhs m (fun u => k (d+u)) univ (later d f) (later d n) y =
      fun u => LinearSource.rhs m k univ f n (flow (-d) y) (d+u) := by
  funext u
  simp only [LinearSource.rhs,line,flow_later]
  rfl

/-- Restrict a physical solution to any subinterval and reset its clock.
Pull back the old simultaneous exceptional set by the inverse free flight.
Only one extra time slice (the new datum) needs a representative identity. -/
theorem equation_rebase {d : ℝ}
    (e : Equation q m univ R k x N g) (hd : 0 ≤ d) (hT : 0 ≤ T) (hend : d+T ≤ R) :
    Equation q m univ T (fun u => k (d+u)) (g d)
      (fun u => N (d+u)) (fun u => g (d+u)) := by
  obtain ⟨hk,n,f,a,b,hn,hf,hg,hl⟩ := e
  have mem {u : ℝ} (hu : u ∈ Icc 0 T) : d+u ∈ Icc 0 R :=
    ⟨add_nonneg hd hu.1,(add_le_add le_rfl hu.2).trans hend⟩
  have hd' : d ∈ Icc 0 R := ⟨hd,(le_add_of_nonneg_right hT).trans hend⟩
  refine ⟨⟨hk.meas.comp (measurable_const.add measurable_id),
    fun _ hu => hk.nn _ (mem hu),?_⟩,later d n,later d f,a,b,
    ⟨meas_later d hn.meas,hn.nn,fun _ hu => hn.bd _ (mem hu),
      fun _ hu => hn.rep _ (mem hu)⟩,
    ⟨meas_later d hf.meas,hf.nn,?_⟩,fun _ hu => hg _ (mem hu),?_⟩
  · obtain ⟨M,hM⟩ := hk.bounded
    exact ⟨M, fun _ hu => hM _ (mem hu)⟩
  · intro u hu
    simpa only [later,Memory.weight,neg_zero,zero_mul] using hf.le _ (mem hu)
  filter_upwards [(flow_preserves (-d)).quasiMeasurePreserving.ae hl,
    hg d hd'] with y hy hinit u hu
  have h₀ := hy d hd'
  have h₁ := hy (d+u) (mem hu)
  have hi := h₀.1.symm.trans h₁.1
  rw [rhs_later]
  refine ⟨?_,?_⟩
  · simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left d
  · rw [intervalIntegral.integral_comp_add_left (f := LinearSource.rhs m k univ f n (flow (-d) y)),
      add_zero]
    have hd0 : flow d (flow (-d) y) = y := by
      simp only [flow, travel_time, neg_add_cancel, travel_zero]
    simp only [line, hd0] at h₀
    simp only [line, flow_later] at h₁
    rw [line,later,← hinit,h₁.2,h₀.2,add_assoc,
      intervalIntegral.integral_add_adjacent_intervals h₀.1 hi]

/-- All values of the state outside the solve interval are immaterial. -/
theorem equation_congr (e : Equation q m univ T θ x N g)
    (eg : EqOn g w (Icc 0 T)) : Equation q m univ T θ x N w := by
  obtain ⟨hk,n,f,a,b,hn,hf,hg,hl⟩ := e
  exact ⟨hk,n,f,a,b,hn,hf,fun u hu => by rw [← eg hu]; exact hg u hu,hl⟩

end Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E} {D : Split q m L}

/-- The only extension we use is zero after the terminal time. -/
def coeff (T s : ℝ) (θ : ℝ → ℝ) (u : ℝ) :=
  (Iic T).indicator θ (s+u)

theorem elapsed {u : ℝ} (hu : u ∈ Icc 0 (T-s)) : s+u ∈ Icc s T :=
  ⟨le_add_of_nonneg_right hu.1,by linarith [hu.2]⟩

theorem clock {u : ℝ} (hu : u ∈ Icc s T) : u-s ∈ Icc 0 (T-s) :=
  ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩

theorem coeff_eq (θ : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc 0 (T-s)) :
    coeff T s θ u = θ (s+u) :=
  indicator_of_mem (show s+u ∈ Iic T from (elapsed hu).2) _

/-- Bounded nonnegative measurable damping on the half-line. There is
no prescribed upper bound, and no regularity is imposed after T. -/
structure DampingOn (T : ℝ) (θ : ℝ → ℝ) : Prop where
  meas : Measurable ((Iic T).indicator θ)
  nn : ∀ t ≤ T, 0 ≤ θ t
  bounded : ∃ M, ∀ t ≤ T, θ t ≤ M

theorem DampingOn.window (h : DampingOn T θ) (s : ℝ) :
    Damping (T-s) (coeff T s θ) := by
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨h.meas.comp (measurable_const.add measurable_id),?_,M,?_⟩
  · intro u hu
    rw [coeff_eq θ hu]
    exact h.nn _ (elapsed hu).2
  · intro u hu
    rw [coeff_eq θ hu]
    exact hM _ (elapsed hu).2

/-- N is stored in starred Gas coordinates. Only a joint representative
on each compact time interval is required, with bounds on every slice. -/
structure SourceOn (T : ℝ) (N : ℝ → Gas) (B : ℝ) : Prop where
  joint : ∀ s ≤ T, PositiveFlow.Joint s T N
  bound : ∀ t ≤ T, ‖N t‖ ≤ B

theorem SourceOn.nn (h : SourceOn T N B) : 0 ≤ B :=
  (norm_nonneg _).trans (h.bound T le_rfl)

theorem SourceOn.window (h : SourceOn T N B) (q : ℝ) (m : Maxwell) (hs : s ≤ T) :
    ∃ n, LinearSource.Source q m (T-s) (fun u => N (s+u)) n B := by
  apply FastSolver.source_rep q m _ h.nn (fun _ hu => h.bound _ (elapsed hu).2)
  obtain ⟨f,hf,he⟩ := h.joint s hs
  exact ⟨fun u y => f (s+u) y,
    hf.comp ((measurable_const.add measurable_fst).prodMk measurable_snd),
    fun _ hu => he _ (elapsed hu)⟩

/-- A fast solution on [s,T], stated in the actual characteristic equation
with projected source and physical initial datum. -/
structure Window (D : Split q m L) (s T : ℝ) (θ : ℝ → ℝ) (N z : ℝ → Gas) : Prop where
  time : s ≤ T
  fast : ∀ t ∈ Icc s T, D.data (z t) = 0
  equation : Equation q m univ (T-s) (coeff T s θ) (z s)
    (fun u => D.fastSrc (N (s+u))) (fun u => z (s+u))

/-- Uniqueness refers only to the prescribed past. Values after T need
not be measurable or bounded and are never used. -/
structure BoundedPast (D : Split q m L) (T : ℝ) (θ : ℝ → ℝ) (N z : ℝ → Gas) : Prop where
  bound : ∃ M : ℝ, ∀ t ≤ T, ‖z t‖ ≤ M
  window : ∀ s ≤ T, Window D s T θ N z

theorem Window.restrict (h : Window D s T θ N z) (hst : s ≤ t) (ht : t ≤ T) :
    Window D t T θ N z := by
  refine ⟨ht,fun _ hu => h.fast _ (Icc_subset_Icc hst le_rfl hu),?_⟩
  have he := equation_rebase h.equation (sub_nonneg.mpr hst) (sub_nonneg.mpr ht)
    (by linarith)
  unfold coeff at he ⊢
  simpa only [← add_assoc,show s+(t-s) = t by ring] using he

theorem Window.congr (h : Window D s T θ N z) (e : EqOn z w (Icc s T)) :
    Window D s T θ N w := by
  refine ⟨h.time,fun u hu => by rw [← e hu]; exact h.fast u hu,?_⟩
  rw [← e (left_mem_Icc.mpr h.time)]
  exact equation_congr h.equation (fun _ hu => e (elapsed hu))

private theorem fixes (hx : D.data x = 0) : D.fast x = x := by
  change x - D.i (D.data x) = x
  rw [hx,map_zero,sub_zero]

/-- Solve the full forced problem, then apply the actual fast projection.
This retains the unprojected starred norm on the right of Lemma 2.3. -/
theorem solve (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hs : s ≤ T) (hk : Damping (T-s) (coeff T s θ)) (hN : SourceOn T N B)
    (hx : D.data x = 0) :
    ∃ z, Window D s T θ N z ∧ z s = x ∧ ∀ t ∈ Icc s T,
      ‖z t‖ ≤ C * (exp (-γ * (t-s)) * ‖x‖ +
        budget γ (t-s) (fun u => N (s+u))) := by
  obtain ⟨n,hn⟩ := hN.window q m hs
  obtain ⟨g,e,hi,_⟩ := H.transport (sub_nonneg.mpr hs) hk x hn
  have h := P (sub_nonneg.mpr hs) e
  let z := fun t => D.fast (g (t-s))
  have he : z s = x := by simp only [z,sub_self,hi,fixes hx]
  refine ⟨z,⟨hs,fun _ _ => D.data_fast _,?_⟩,he,fun t ht => ?_⟩
  · rw [he]
    simpa only [z,add_sub_cancel_left,fixes hx] using h.fast
  · simpa only [z,fixes hx] using h.estimate (t-s) (clock ht)

private theorem budget_nil (γ t : ℝ) : budget γ t (fun _ => (0 : Gas)) = 0 := by
  have e : insert (0 : ℝ) ((fun s => exp (-γ*(t-s)) * ‖(0 : Gas)‖) '' Ioo 0 t) =
      {(0 : ℝ)} := by
    ext a
    simp only [mem_insert_iff,mem_image,mem_singleton_iff,norm_zero,mul_zero]
    grind
  rw [budget,e,csSup_singleton]

/-- The genuine homogeneous comparison, with no finite-history axiom.
The forcing in Equation.sub vanishes since both inputs coincide. -/
theorem Window.free (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hz : Window D s T θ N z) (hw : Window D s T θ N w) (ht : t ∈ Icc s T) :
    dist (z t) (w t) ≤ C * (exp (-γ * (t-s)) * dist (z s) (w s)) := by
  obtain ⟨_,_,⟨hfull⟩,_⟩ := H.both
  have hd := hz.equation.sub hw.equation hfull
  have he := (P (sub_nonneg.mpr hz.time) hd).estimate (t-s) (clock ht)
  unfold LinearSource.forcingDiff at he
  have h₀ := left_mem_Icc.mpr hz.time
  simpa only [Pi.sub_apply,show s+(t-s) = t by ring,map_sub,
    fixes (hz.fast t ht), fixes (hw.fast t ht),fixes (hz.fast s h₀),fixes (hw.fast s h₀),
    sub_self,zero_smul,sub_zero,budget_nil,add_zero,
    dist_eq_norm] using he

theorem Window.unique (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hz : Window D s T θ N z) (hw : Window D s T θ N w) (he : z s = w s) :
    EqOn z w (Icc s T) := by
  intro t ht
  exact dist_le_zero.mp (by simpa only [he,dist_self,mul_zero] using hz.free H P hw ht)

/-- Transfer the sharp bound to *any* physical solution with this datum,
including one given independently of the truncation construction. -/
theorem Window.estimate (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hC : 0 ≤ C) (hN : SourceOn T N B)
    (h : Window D s T θ N z) (ht : t ∈ Icc s T)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ u ∈ Ioo s t, exp (-γ*(t-u)) * ‖N u‖ ≤ b) :
    ‖z t‖ ≤ C * (exp (-γ * (t-s)) * ‖z s‖ + b) := by
  obtain ⟨w,hw,hi,hw'⟩ := solve H P h.time h.equation.1 hN
    (h.fast s (left_mem_Icc.mpr h.time))
  rw [h.unique H P hw hi.symm ht]
  refine (hw' t ht).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC)
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨u,hu,rfl⟩)
  · exact hb
  · change exp (-γ*(t-s-u)) * ‖N (s+u)‖ ≤ b
    rw [show t-s-u = t-(s+u) by ring]
    exact he _ ⟨by linarith [hu.1],by linarith [hu.2]⟩

private theorem decay (hγ : 0 < γ) (t : ℝ) :
    Tendsto (fun R : ℝ => exp (-γ * (t - -R))) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ => t - -R) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b-t)] with R hR using by linarith
  simp only [neg_mul]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop hγ)

theorem past_unique (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (hz : BoundedPast D T θ N z) (hw : BoundedPast D T θ N w) :
    EqOn z w (Iic T) := by
  intro t ht
  change t ≤ T at ht
  obtain ⟨M,hM⟩ := hz.bound
  obtain ⟨K,hK⟩ := hw.bound
  have hl : Tendsto (fun R => C * (exp (-γ * (t - -R)) * (M+K))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using ((decay hγ t).mul_const (M+K)).const_mul C
  apply dist_le_zero.mp
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop (-t)] with R hR
  have hs : -R ≤ t := by linarith
  have hs' := hs.trans ht
  have hd := (dist_le_norm_add_norm (z (-R)) (w (-R))).trans
    (add_le_add (hM _ hs') (hK _ hs'))
  exact ((hz.window _ hs').free H P (hw.window _ hs') ⟨hs,ht⟩).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le) hC)

/-- The open-past estimate in majorant form. Neither endpoint t nor
any future source value occurs in the hypothesis on b. -/
theorem past_bound (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hN : SourceOn T N B)
    (hz : BoundedPast D T θ N z) (ht : t ≤ T)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ u < t, exp (-γ*(t-u)) * ‖N u‖ ≤ b) :
    ‖z t‖ ≤ C * b := by
  obtain ⟨M,hM⟩ := hz.bound
  have hl : Tendsto (fun R => C * (exp (-γ * (t - -R)) * M + b)) atTop (𝓝 (C*b)) := by
    simpa only [zero_mul,zero_add] using (((decay hγ t).mul_const M).add_const b).const_mul C
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop (-t)] with R hR
  have hs : -R ≤ t := by linarith
  have hs' := hs.trans ht
  exact ((hz.window _ hs').estimate H P hC hN ⟨hs,ht⟩ hb (fun u hu => he u hu.2)).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hM _ hs') (Real.exp_pos _).le) le_rfl) hC)

/-- The supremum in (past), in absolute physical time. -/
def openPast (γ t : ℝ) (N : ℝ → Gas) :=
  sSup ((fun u => exp (-γ*(t-u)) * ‖N u‖) '' Iio t)

theorem SourceOn.weighted (hN : SourceOn T N B) (hγ : 0 ≤ γ) (ht : t ≤ T)
    {u : ℝ} (hu : u < t) : exp (-γ*(t-u)) * ‖N u‖ ≤ B := by
  have hle : exp (-γ*(t-u)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sub_nonneg.mpr hu.le))
  exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hN.bound _ (hu.le.trans ht))

theorem past_sup (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hN : SourceOn T N B)
    (hz : BoundedPast D T θ N z) (ht : t ≤ T) :
    ‖z t‖ ≤ C * openPast γ t N := by
  have bd : BddAbove ((fun u => exp (-γ*(t-u)) * ‖N u‖) '' Iio t) := by
    refine ⟨B,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hN.weighted hγ.le ht hu
  have he (u) (hu : u < t) : exp (-γ*(t-u)) * ‖N u‖ ≤ openPast γ t N :=
    le_csSup bd (mem_image_of_mem _ (show u ∈ Iio t from hu))
  exact past_bound H P hγ hC hN hz ht
    ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (he (t-1) (by linarith))) he

/-! ## Construction by zero data in the remote past -/

/-- R indexes the start time -R. The family need not be coherent outside
its solve windows, and any choice of solutions gives the same limit. -/
def Truncations (D : Split q m L) (T : ℝ) (θ : ℝ → ℝ) (N : ℝ → Gas)
    (f : ℝ → ℝ → Gas) : Prop :=
  ∀ R : ℝ, -R ≤ T → Window D (-R) T θ N (f R) ∧ f R (-R) = 0

theorem truncations (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hk : DampingOn T θ) (hN : SourceOn T N B) :
    ∃ f, Truncations D T θ N f := by
  have ex (R : ℝ) : ∃ z, -R ≤ T → Window D (-R) T θ N z ∧ z (-R) = 0 := by
    by_cases hs : -R ≤ T
    · obtain ⟨z,hz,hi,_⟩ := solve H P hs (hk.window _) hN (map_zero D.data)
      exact ⟨z,fun _ => ⟨hz,hi⟩⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  exact ⟨fun R => (ex R).choose,fun R => (ex R).choose_spec⟩

variable {f : ℝ → ℝ → Gas}

theorem Truncations.bound (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hN : SourceOn T N B)
    (hf : Truncations D T θ N f) (ht : t ∈ Icc (-R) T) :
    ‖f R t‖ ≤ C * B := by
  obtain ⟨hz,hi⟩ := hf R (ht.1.trans ht.2)
  simpa only [hi,norm_zero,mul_zero,zero_add] using
    hz.estimate H P hC hN ht hN.nn (fun _ hu => hN.weighted hγ ht.2 hu.2)

/-- The comparison stated in the paragraph, for real cutoffs m ≥ n. -/
theorem Truncations.compare (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hN : SourceOn T N B)
    (hf : Truncations D T θ N f) {U : ℝ} (hR : R ≤ U) (ht : t ∈ Icc (-R) T) :
    dist (f U t) (f R t) ≤ C * (exp (-γ * (t+R)) * (C * B)) := by
  have hs := ht.1.trans ht.2
  obtain ⟨hz,hi⟩ := hf R hs
  have hu := neg_le_neg hR
  have hw := (hf U (hu.trans hs)).1.restrict hu hs
  have hd := hw.free H P hz ht
  rw [hi,dist_zero_right,sub_neg_eq_add] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hf.bound H P hγ hC hN ⟨hu,hs⟩) (Real.exp_pos _).le) hC)

theorem Truncations.cauchy (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hN : SourceOn T N B)
    (hf : Truncations D T θ N f) (ht : t ≤ T) :
    CauchySeq (fun R => f R t) := by
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  have hl : Tendsto (fun R => C * (exp (-γ * (t+R)) * (C*B))) atTop (𝓝 0) := by
    simpa only [sub_neg_eq_add,zero_mul,mul_zero] using
      ((decay hγ t).mul_const (C*B)).const_mul C
  obtain ⟨R,hR,he⟩ := ((eventually_ge_atTop (-t)).and (hl.eventually (gt_mem_nhds hε))).exists
  exact ⟨R,fun U hu => (hf.compare H P hγ.le hC hN hu ⟨by linarith,ht⟩).trans_lt he⟩

/-- Passage to the actual equation. For each s solve with the limit datum
z(s), then compare the restrictions of the truncations to that solution.
No interchange of a limit and a collision integral is assumed. -/
theorem Truncations.limit (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hk : DampingOn T θ) (hN : SourceOn T N B)
    (hf : Truncations D T θ N f)
    (hl : ∀ t ≤ T, Tendsto (fun R => f R t) atTop (𝓝 (z t))) :
    BoundedPast D T θ N z := by
  refine ⟨⟨C * B,fun t ht => le_of_tendsto (hl t ht).norm ?_⟩,?_⟩
  · filter_upwards [eventually_ge_atTop (-t)] with R hR
    exact hf.bound H P hγ.le hC hN ⟨by linarith,ht⟩
  intro s hs
  have hx : D.data (z s) = 0 := by
    have hlim := (D.data.continuous.tendsto (z s)).comp (hl s hs)
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (-s)] with R hR
    have hst : -R ≤ s := by linarith
    exact ((hf R (hst.trans hs)).1.fast s ⟨hst,hs⟩).symm
  obtain ⟨w,hw,hi,_⟩ := solve H P hs (hk.window _) hN hx
  apply hw.congr
  intro t ht
  have left := (hl t ht.2).dist (tendsto_const_nhds (x := w t))
  have right := (((hl s hs).dist (tendsto_const_nhds (x := w s))).const_mul
    (exp (-γ*(t-s)))).const_mul C
  have he := le_of_tendsto_of_tendsto left right (by
    filter_upwards [eventually_ge_atTop (-s)] with R hR
    have hst : -R ≤ s := by linarith
    exact ((hf R (hst.trans hs)).1.restrict hst hs).free H P hw ht)
  rw [hi,dist_self,mul_zero,mul_zero] at he
  exact (dist_le_zero.mp he).symm

/-- Every family of zero-datum truncations has a bounded physical limit. -/
theorem Truncations.converges (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hk : DampingOn T θ) (hN : SourceOn T N B)
    (hf : Truncations D T θ N f) :
    ∃ z, BoundedPast D T θ N z ∧
      ∀ t ≤ T, Tendsto (fun R => f R t) atTop (𝓝 (z t)) := by
  let z := fun t => limUnder atTop (fun R => f R t)
  have hl (t) (ht : t ≤ T) : Tendsto (fun R => f R t) atTop (𝓝 (z t)) :=
    (hf.cauchy H P hγ hC hN ht).tendsto_limUnder
  exact ⟨z,hf.limit H P hγ hC hk hN hl,hl⟩

/-- Existence, convergence of the finite physical solves and the rate of
convergence. The same error bound works uniformly on every [t,T] by
using t as the earliest observation time. -/
theorem boundedPast (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hk : DampingOn T θ) (hN : SourceOn T N B) :
    ∃ z, BoundedPast D T θ N z ∧ ∃ f, Truncations D T θ N f ∧
      (∀ t ≤ T, Tendsto (fun R => f R t) atTop (𝓝 (z t))) ∧
      ∀ R : ℝ, ∀ t ∈ Icc (-R) T,
        dist (z t) (f R t) ≤ C * (exp (-γ * (t+R)) * (C*B)) := by
  obtain ⟨f,hf⟩ := truncations H P hk hN
  obtain ⟨z,hz,hl⟩ := hf.converges H P hγ hC hk hN
  refine ⟨z,hz,f,hf,hl,?_⟩
  intro R t ht
  refine le_of_tendsto ((hl t ht.2).dist (tendsto_const_nhds (x := f R t))) ?_
  filter_upwards [eventually_ge_atTop R] with U hu
  exact hf.compare H P hγ.le hC hN hu ht

/-- The paragraph after Lemma 2.3. The solution is unique on (-∞,T].
The finite problems start at -n, and the supremum is over the strictly
earlier physical times. No graph rate, cutoff or nonlinear model enters. -/
theorem solutions_with_a_past (H : Setup q m V η)
    (P : SplitBridge.PhysicalPropagation D γ C) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hk : DampingOn T θ) (hN : SourceOn T N B) :
    ∃ z, BoundedPast D T θ N z ∧
      (∀ w, BoundedPast D T θ N w → EqOn w z (Iic T)) ∧
      (∀ t ≤ T, ‖z t‖ ≤ C * openPast γ t N) ∧
      ∃ f : ℕ → ℝ → Gas,
        (∀ n : ℕ, -(n:ℝ) ≤ T → Window D (-(n:ℝ)) T θ N (f n) ∧ f n (-(n:ℝ)) = 0) ∧
        (∀ t ≤ T, Tendsto (fun n => f n t) atTop (𝓝 (z t))) ∧
        ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc (-(n:ℝ)) T,
          dist (f m t) (f n t) ≤ C * (exp (-γ * (t+n)) * (C*B)) := by
  obtain ⟨z,hz,f,hf,hl,_⟩ := boundedPast H P hγ hC hk hN
  refine ⟨z,hz,fun _ hw => past_unique H P hγ hC hw hz,
    fun _ ht => past_sup H P hγ hC hN hz ht,fun n => f n,fun n => hf n,
    fun t ht => (hl t ht).comp tendsto_natCast_atTop_atTop,?_⟩
  intro n m hnm t ht
  exact hf.compare H P hγ.le hC hN (Nat.cast_le.mpr hnm) ht

/-! ## When only the projected source is jointly measurable

The preceding theorem gives the paper's constant for a jointly measurable
raw source. For comparison with FastSolver, existence itself needs only a
joint representative after projection. This condition is also necessary. -/

theorem Window.joint (h : Window D s T θ N z) :
    PositiveFlow.Joint s T (D.fastSrc ∘ N) := by
  obtain ⟨n,_,_,_,hn,_⟩ := h.equation.2
  apply PositiveFlow.Joint.of_rhs (q := q) (m := m) (j := fun t y => n (t-s,y))
    (hn.meas.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))
  intro t ht
  filter_upwards [hn.rep _ (clock ht)] with y hy
  rw [show s+(t-s) = t by ring] at hy
  exact (mul_comm _ _).trans hy.symm

theorem Window.projected_iff :
    Window D s T θ (D.fastSrc ∘ N) z ↔ Window D s T θ N z := by
  have he : (fun u => D.fastSrc ((D.fastSrc ∘ N) (s+u))) =
      (fun u => D.fastSrc (N (s+u))) := by
    funext u
    change D.fastSrc (N (s+u)) - J m (D.i (D.src (D.fastSrc (N (s+u))))) = _
    rw [D.src_fast,map_zero,map_zero,sub_zero]
  constructor
  · intro h
    exact ⟨h.time,h.fast,by rw [← he]; exact h.equation⟩
  · intro h
    exact ⟨h.time,h.fast,by rw [he]; exact h.equation⟩

theorem BoundedPast.projected_iff :
    BoundedPast D T θ (D.fastSrc ∘ N) z ↔ BoundedPast D T θ N z :=
  ⟨fun h => ⟨h.bound,fun s hs => Window.projected_iff.mp (h.window s hs)⟩,
   fun h => ⟨h.bound,fun s hs => Window.projected_iff.mpr (h.window s hs)⟩⟩

theorem projected_source (hB : ∀ t ≤ T, ‖N t‖ ≤ B)
    (hj : ∀ s ≤ T, PositiveFlow.Joint s T (D.fastSrc ∘ N)) :
    SourceOn T (D.fastSrc ∘ N) (‖D.fastSrc‖ * B) :=
  ⟨hj,fun t ht => (D.fastSrc_bound _).trans
    (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _))⟩

theorem boundedPast_projected (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hk : DampingOn T θ) (hB : ∀ t ≤ T, ‖N t‖ ≤ B)
    (hj : ∀ s ≤ T, PositiveFlow.Joint s T (D.fastSrc ∘ N)) :
    ∃ z, BoundedPast D T θ N z ∧ ∃ f, Truncations D T θ N f ∧
      ∀ t ≤ T, Tendsto (fun R => f R t) atTop (𝓝 (z t)) := by
  obtain ⟨z,hz,f,hf,hl,_⟩ := boundedPast H P hγ hC hk (projected_source hB hj)
  exact ⟨z,BoundedPast.projected_iff.mp hz,f,
    fun R hR => ⟨Window.projected_iff.mp (hf R hR).1,(hf R hR).2⟩,hl⟩

theorem exists_iff_joint (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hk : DampingOn T θ) (hB : ∀ t ≤ T, ‖N t‖ ≤ B) :
    (∃ z, BoundedPast D T θ N z) ↔ ∀ s ≤ T, PositiveFlow.Joint s T (D.fastSrc ∘ N) := by
  constructor
  · rintro ⟨z,hz⟩ s hs
    exact (hz.window s hs).joint
  · intro hj
    obtain ⟨z,hz,_⟩ := boundedPast_projected H P hγ hC hk hB hj
    exact ⟨z,hz⟩

/-- For an arbitrary given physical solution, boundedness of the raw
source suffices. The extra projection norm is independent of damping. -/
theorem past_bound_projected (H : Setup q m V η) (P : SplitBridge.PhysicalPropagation D γ C)
    (hγ : 0 < γ) (hC : 0 ≤ C) (hB : ∀ t ≤ T, ‖N t‖ ≤ B)
    (hz : BoundedPast D T θ N z) (ht : t ≤ T)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ u < t, exp (-γ*(t-u)) * ‖N u‖ ≤ b) :
    ‖z t‖ ≤ C * (‖D.fastSrc‖ * b) := by
  have hj := projected_source hB (fun s hs => (hz.window s hs).joint)
  refine past_bound H P hγ hC hj (BoundedPast.projected_iff.mpr hz) ht
    (mul_nonneg (norm_nonneg _) hb) ?_
  intro u hu
  refine (mul_le_mul_of_nonneg_left (D.fastSrc_bound (N u)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he u hu) (norm_nonneg _)

/-! ## Damping given only up to Lebesgue null sets

LinearSource.Equation takes a measurable representative. All bounded
nonnegative representatives of the same damping give exactly the same
characteristic problem, including the values of the solution at every time. -/

theorem equation_damping_ae (e : Equation q m univ T θ x N g)
    (hk : Damping T k) (he : θ =ᵐ[volume] k) :
    Equation q m univ T k x N g := by
  obtain ⟨_,n,f,a,b,hn,hf,hg,hl⟩ := e
  refine ⟨hk,n,f,a,b,hn,hf,hg,?_⟩
  filter_upwards [hl] with y hy t ht
  have eq : LinearSource.rhs m θ univ f n y =ᵐ[volume.restrict (uIoc 0 t)]
      LinearSource.rhs m k univ f n y := by
    apply ae_restrict_of_ae
    filter_upwards [he] with u hu
    simp only [LinearSource.rhs,hu]
  exact ⟨(hy t ht).1.congr_ae eq,
    (hy t ht).2.trans (congrArg (_ + ·) (intervalIntegral.integral_congr_ae_restrict eq))⟩

theorem Window.damping_ae (h : Window D s T θ N z) (hk : DampingOn T k)
    (he : θ =ᵐ[volume.restrict (Iic T)] k) : Window D s T k N z := by
  have he' : (Iic T).indicator θ =ᵐ[volume] (Iic T).indicator k := by
    filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp he] with u hu
    by_cases hmem : u ∈ Iic T
    · rw [indicator_of_mem hmem,indicator_of_mem hmem,hu hmem]
    · rw [indicator_of_notMem hmem,indicator_of_notMem hmem]
  exact ⟨h.time,h.fast,equation_damping_ae h.equation (hk.window s)
    ((measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae he')⟩

/-- A pointwise bounded representative of an essentially bounded
nonnegative Lebesgue-measurable coefficient on the past. -/
theorem damping_representative {M : ℝ}
    (hm : AEMeasurable θ (volume.restrict (Iic T))) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂volume.restrict (Iic T), θ t ∈ Icc 0 M) :
    ∃ k, DampingOn T k ∧ θ =ᵐ[volume.restrict (Iic T)] k := by
  let k := fun t => max 0 (min M (hm.mk θ t))
  have hk : Measurable k := measurable_const.max (measurable_const.min hm.measurable_mk)
  refine ⟨k,⟨hk.indicator measurableSet_Iic,fun _ _ => le_max_left _ _,
    M,fun _ _ => max_le hM (min_le_left _ _)⟩,?_⟩
  filter_upwards [hb,hm.ae_eq_mk] with t ht he
  rw [show k t = max 0 (min M (hm.mk θ t)) from rfl,← he,min_eq_right ht.2,max_eq_right ht.1]

/-- A single past and a single family of zero-data truncations work for
every bounded nonnegative measurable version of the damping. -/
theorem solutions_with_a_past_ae (H : Setup q m V η)
    (P : SplitBridge.PhysicalPropagation D γ C) (hγ : 0 < γ) (hC : 0 ≤ C)
    {M : ℝ} (hm : AEMeasurable θ (volume.restrict (Iic T))) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂volume.restrict (Iic T), θ t ∈ Icc 0 M) (hN : SourceOn T N B) :
    (∃ k, DampingOn T k ∧ θ =ᵐ[volume.restrict (Iic T)] k) ∧
    ∃ z f, (∀ t ≤ T, ‖z t‖ ≤ C * openPast γ t N) ∧
      (∀ t ≤ T, Tendsto (fun R : ℝ => f R t) atTop (𝓝 (z t))) ∧
      ∀ k, DampingOn T k → θ =ᵐ[volume.restrict (Iic T)] k →
        BoundedPast D T k N z ∧ Truncations D T k N f ∧
        ∀ w, BoundedPast D T k N w → EqOn w z (Iic T) := by
  obtain ⟨k,hk,he⟩ := damping_representative hm hM hb
  obtain ⟨z,hz,f,hf,hl,_⟩ := boundedPast H P hγ hC hk hN
  refine ⟨⟨k,hk,he⟩,z,f,fun _ ht => past_sup H P hγ hC hN hz ht,hl,?_⟩
  intro k' hk' he'
  have eq := he.symm.trans he'
  have hz' : BoundedPast D T k' N z :=
    ⟨hz.bound,fun s hs => (hz.window s hs).damping_ae hk' eq⟩
  exact ⟨hz',fun R hr => ⟨(hf R hr).1.damping_ae hk' eq,(hf R hr).2⟩,
    fun _ hw => past_unique H P hγ hC hw hz'⟩


end ExactFluid.MeasurablePast
end
