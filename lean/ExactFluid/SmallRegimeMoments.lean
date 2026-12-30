-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Linear conservation and the fast kernel for the actual split of Theorem 2.1.
module
public import ExactFluid.MaxwellianRegime
public import ExactFluid.ManifoldTheorem

@[expose] public section
noncomputable section
namespace ExactFluid.SmallRegime
open MeasureTheory Set Filter Topology Spectrum SpectralSplit ModeEnergy
open scoped ENNReal NNReal RealInnerProductSpace

variable {m : Maxwell} {T : Spectrum.Flow} {A B C q bar γ : ℝ}

/-- Symmetry of the velocity collision operator transports its five null
vectors to the adjoint. This step does not use a spectral gap at m. -/
theorem collision_test (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) {x y : H}
    (h : LinearCollision m x y) (j : Fin 5) : inner ℂ (row m j) y = 0 := by
  obtain ⟨K,hK⟩ := Physical.kernel_operator m hA hB
  have hs := KernelAdjoint.symmetric _ G.measurable (Branches.physical_symmetry _ _ _)
    C G.rows K hK
  have hd (u v : H) (hu : LinearCollision m u v) :
      ∀ᵐ w, v w = K u w - (collisionRate m.value w : ℂ) * u w := by
    filter_upwards [decomposes_kernel hA hB hg hK _ _ hu] with w hw
    exact eq_sub_iff_add_eq.mpr hw
  have hz : LinearCollision m 0 0 := by
    refine ⟨0,⟨measurable_zero,?_⟩,?_⟩
    · filter_upwards with v
      simp
    filter_upwards with v
    rw [show ModeEnergy.kernel m 0 v = 0 by ext; simp [ModeEnergy.kernel]]
    simp
  have hr : LinearCollision m (row m j) 0 := by
    have hm : row m j ∈ macroSpace m := Submodule.subset_span ⟨j,rfl⟩
    simpa using hz.add_macro hm
  have he := (PerturbDense.selfadjoint _ (MemoryPDE.measurable_nu m)
    (fun v => (MemoryPDE.frequency m).nu_pos v) K hs x y).mpr (hd x y h)
  exact (he _ _ (hd _ _ hr)).symm.trans (inner_zero_left _)

/-- At wave number zero there is no transport term. -/
theorem generator_test (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    {J : Space →L[ℂ] H} (hJ : Slice 0 J)
    (x : (Semigroup.generator T).domain) (j : Fin 5) :
    inner ℂ (row m j) (J (Semigroup.generator T x)) = 0 := by
  obtain ⟨L,V,hL,hV,he⟩ := (hJ.equation hT hA hB hg (Raw.collisionMap_acts G)
    (characteristic_formula hT hg G) x).2
  have hv : V = 0 := by
    have hw : wave 0 1 = 0 := by ext; simp [wave,frequencyVector]
    rw [hw] at hV
    apply Lp.ext
    filter_upwards [hV] with v ht
    simp [ht]
  rw [he,hv,sub_zero]
  exact collision_test hA hB hg G hL j

/-- Integrating an orbit puts it in the generator domain. The derivative
at zero is the difference of the two endpoint states. -/
private theorem integrated_orbit (S : CFlow) (hs : ∀ t ≥ 0, ∀ x, S t x = T t x)
    (hl : Semigroup.IsContinuousSemigroup T) (x : Space) {u : ℝ} (hu : 0 ≤ u) :
    ∃ y : (Semigroup.generator T).domain, Semigroup.generator T y = T u x - x := by
  let f := fun t : ℝ => T (max t 0) x
  have hf : Continuous f :=
    (hl.continuous x).comp_continuous (continuous_id.max continuous_const)
      (fun s => le_max_right s 0)
  have hfx (s : ℝ) (hs : 0 ≤ s) : f s = T s x := by simp [f,max_eq_left hs]
  let F := fun t => ∫ s in (0:ℝ)..t, f s
  have hF (t : ℝ) : HasDerivAt F (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have ht (t : ℝ) (ht : 0 ≤ t) : T t (F u) = F (t+u) - F t := by
    rw [← hs _ ht]
    unfold F
    rw [← (S t).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
    calc
      _ = ∫ s in (0:ℝ)..u, f (t+s) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hu]
        intro s h
        dsimp only
        rw [hs _ ht,hfx s h.1,hfx _ (add_nonneg ht h.1),hl.add t s ht h.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left,add_zero,
          intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
            (hf.intervalIntegrable _ _)]
  have hd := ((hF (0+u)).comp_add_const 0 u).sub (hF 0)
  rw [zero_add,hfx u hu,hfx 0 le_rfl,hl.zero] at hd
  have hy : HasDerivWithinAt (fun t => T t (F u)) (T u x - x) (Ici 0) 0 :=
    hd.hasDerivWithinAt.congr_of_mem ht le_rfl
  obtain ⟨h,e⟩ := Semigroup.hasDerivWithinAt_iff_generator.mp hy
  exact ⟨⟨_,h⟩,e⟩

/-- Conservation on arbitrary Hilbert data, with no differentiability
assumption on the initial datum. -/
theorem linear_conservation (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    {J : Space →L[ℂ] H} (hJ : Slice 0 J) (x : Space) (j : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    inner ℂ (row m j) (J (T t x)) = inner ℂ (row m j) (J x) := by
  let P := ModeEnergy.data hT hg G
  have hs (s : ℝ) (h : 0 ≤ s) (y : Space) : P.evolution.S s y = T s y :=
    congrArg (fun U : Module.End ℂ Space => U y) (Raw.agrees T h)
  obtain ⟨y,he⟩ := integrated_orbit _ hs hT.1 x ht
  have hz := generator_test hT hA hB hg G hJ y j
  rwa [he,map_sub,inner_sub_right,sub_eq_zero] at hz

/-- A commuting projection onto the specified slow space has the same
fast kernel as the split with the exponential estimate. -/
theorem fast_decay (hT : linearFlow m T) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) (riesz : RieszTheorem)
    (hbar : bar < minRate m) (hc : Spectrum.cut T bar γ)
    {S : CFlow} (Q : Splitting S γ) (hs : ∀ t ≥ 0, ∀ x, S t x = T t x)
    {x : Space} (hx : Q.proj x = 0) :
    Tendsto (fun t => T t x) atTop (𝓝 0) := by
  obtain ⟨_,P,_,_,hp,_,Q',a,b,_,ha,hb,_,H,hspace,_⟩ :=
    homogeneous_split hT hg G riesz (q:=0) le_rfl hbar hc
  have hn : Raw.normalized (flow S) = Raw.normalized T := by
    funext t
    exact LinearMap.ext (hs (max 0 t) (le_max_left _ _))
  have hm : Q'.proj x ∈ slowSpace (flow S) γ := by
    rw [← Raw.same_space,hn,Raw.same_space,← hspace]
    exact Q'.mem x
  have hcomm (t : ℝ) (ht : 0 ≤ t) (y : Space) :
      Q.proj (P.S t y) = P.S t (Q.proj y) := by
    rw [hp t ht,hp t ht,← hs t ht,← hs t ht,Q.comm t ht]
  have he := H.toEstimates.commute (ha.trans hb) (Q.proj.restrictScalars ℝ) hcomm x
  change Q'.proj (Q.proj x) = Q.proj (Q'.proj x) at he
  rw [hx,map_zero,Q.fix _ hm] at he
  obtain ⟨D,_,hd⟩ := H.forward
  have hl := (SplitProjection.Flow.Estimates.decay (hc.1.trans hb) D).mul_const ‖x‖
  rw [zero_mul] at hl
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← hp t ht]
  exact hd _ ht _ he.symm

open SplitProjection SplitBridge MatchedMaxwell MaxwellResidual

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : SplitProjection.Flow E} {D : Split q m F}

/-- On the common domain of the two spaces, all five tests of the fast
datum vanish because they are constant along a decaying orbit. -/
theorem fast_totals_Y (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (hbar : bar < minRate m) (hc : Spectrum.cut T bar γ)
    (hp : IsProjection T γ D) (hq : 6 < q)
    {g : Gas} {y : Y} (hy : stateInY q m g y) (hf : D.data g = 0) :
    totals q g = 0 := by
  obtain ⟨S,Q,hs,hp,_⟩ := hp
  have hx : Q.proj (up y) = 0 := by
    rw [← hp,← D.data_agree hy,hf,map_zero,map_zero]
  have hdec := fast_decay hT hg G riesz hbar hc Q hs hx
  obtain ⟨J,hJ⟩ := slices 0
  have hr : Represents m q g 0 (J (up y)) := by
    apply hJ.represents (up_real y)
    filter_upwards [hy,up_ae y] with z hz hu
    change g z / MemoryPDE.poly q z.2 = _
    rw [hz,mul_div_cancel_right₀ _ (MemoryPDE.poly_pos q z.2).ne']
    simp [physical,actual,hu,rootM,mul_comm]
  funext j
  let L := (innerSL ℂ (row m j)).comp J
  have he : (fun t => L (T t (up y))) =ᶠ[atTop] (fun _ => L (up y)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact linear_conservation hT hA hB hg G hJ _ _ ht
  have hz : L (up y) = L 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm)
      ((L.continuous.tendsto _).comp hdec)
  rw [map_zero] at hz
  apply Complex.ofReal_injective
  rw [← zero_moment,hr.moment hq]
  exact hz.trans Complex.ofReal_zero.symm

private theorem cut_moment (hq : 6 < q) (g : Gas) (j : Fin 5) :
    Tendsto (fun n => Fluid.momentAt q (SplitProjection.cut g n) 0 j)
      atTop (𝓝 (Fluid.momentAt q g 0 j)) := by
  unfold Fluid.momentAt
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (moment_integrable hq (SplitProjection.cut g n) 0 j).aestronglyMeasurable)
    (moment_integrable hq g 0 j).norm ?_ ?_
  · intro n
    filter_upwards [cut_eq g n] with z hz
    by_cases h : z ∈ patch n
    · simp only [density,hz,indicator_of_mem h,le_refl]
    · simp [density,hz,h]
      positivity
  · filter_upwards [(cut_limit g).ae] with z hz
    exact (tendsto_const_nhds.mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hz.div_const _))))

/-- The actual polynomial projection preserves total mass, momentum and
energy. Cutoffs converge in the tests and under the projection, even
though they need not converge in the weighted supremum norm. -/
theorem projected_totals (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (hbar : bar < minRate m) (hc : Spectrum.cut T bar γ)
    (hp : IsProjection T γ D) (hq : 6 < q) (g : Gas) :
    totals q (D.i (D.data g)) = totals q g := by
  have he (n : ℕ) : totals q (D.i (D.data (SplitProjection.cut g n))) =
      totals q (SplitProjection.cut g n) := by
    obtain ⟨y,hy⟩ := cut_state q m g n
    have h := fast_totals_Y hT hA hB hg G riesz hbar hc hp hq
      (D.state_fast hy) (D.data_fast _)
    change totals q (SplitProjection.cut g n - D.i (D.data (SplitProjection.cut g n))) = 0 at h
    rw [← momentMap_apply hq,map_sub,sub_eq_zero,momentMap_apply,momentMap_apply] at h
    exact h.symm
  have hl := ((totals_smooth hq).continuous.tendsto _).comp
    ((D.i.continuous.tendsto _).comp (D.data_limit (cut_limit g)))
  funext j
  apply Complex.ofReal_injective
  have hj := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((continuous_apply j).continuousAt.tendsto.comp hl)
  rw [← zero_moment q g]
  refine tendsto_nhds_unique (hj.congr' ?_) (cut_moment hq g j)
  filter_upwards with n
  simp only [Function.comp_apply,he,zero_moment]

theorem fast_totals (hT : linearFlow m T) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszTheorem) (hbar : bar < minRate m) (hc : Spectrum.cut T bar γ)
    (hp : IsProjection T γ D) (hq : 6 < q) (g : Gas) (hf : D.data g = 0) :
    totals q g = 0 := by
  rw [← projected_totals hT hA hB hg G riesz hbar hc hp hq,hf,map_zero,
    ← momentMap_apply hq,map_zero]

end ExactFluid.SmallRegime
end
