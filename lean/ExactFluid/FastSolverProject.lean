-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverEstimate

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver

open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph ExactFluid.Manifold SplitProjection
open PositiveFlow.Model (reverse)
open Real (exp)
open scoped RealInnerProductSpace NNReal

variable {q T U R t : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : SplitProjection.Flow E} {D : SplitProjection.Split q m F} {r : Rates}
variable {A : Model q m M D.i D.data r}
variable {a a' k : ℝ → ℝ} {n n' : ℝ → Gas} {z w : ℝ → Fast D.data}

open PositiveFlow.Model (IntegralCurve BoundedPair)
open LinearSource (Equation zero_damping)
open scoped Topology

variable {C ν : ℝ} {y w : ℝ → E} {ξ : E} {u : ℝ → Gas}

/-- At zero damping the integrated split formula is a smooth group
applied to a primitive with bounded integrand. This proves absolute
continuity without inferring it from an almost-everywhere derivative. -/
theorem slowAC (ht : 0 ≤ T) (hy : F.Slow 0 T ξ w y)
    {B : ℝ} (hw : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ B) :
    AbsolutelyContinuousOnInterval y 0 T := by
  let f := fun s => F.back 0 s (w s)
  let p := fun t => ξ + ∫ s in (0 : ℝ)..t, f s
  have hi (s) (hs : s ∈ Icc 0 T) : IntervalIntegrable f volume 0 s := (hy s hs).1
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (F.back_cont ht ((zero_damping T).integrable ht))
  have hb (s) (hs : s ∈ Icc 0 T) : ‖f s‖ ≤ L * B := by
    refine ((F.back 0 s).le_opNorm _).trans ?_
    exact mul_le_mul (hL s hs) (hw s hs) (norm_nonneg _) ((norm_nonneg _).trans (hL s hs))
  have hp : LipschitzOnWith ⟨L * B,(norm_nonneg _).trans (hb 0 ⟨le_rfl,ht⟩)⟩ p (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht'
    rw [dist_eq_norm,Real.dist_eq]
    unfold p
    rw [add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left (hi s hs) (hi t ht')]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun z hz =>
      hb z (uIcc_subset_Icc ht' hs (uIoc_subset_uIcc hz))
  have hr : ContDiff ℝ 1 F.R := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (F.deriv s).differentiableAt,?_⟩
    rw [show deriv F.R = fun s => F.A.comp (F.R s) from funext fun s => (F.deriv s).deriv]
    exact continuous_const.clm_comp F.continuous_R
  let G := fun u : ℝ × E => F.R u.1 u.2
  have hg : ContDiff ℝ 1 G := (hr.comp contDiff_fst).clm_apply contDiff_snd
  have hpair := LipschitzWith.id.lipschitzOnWith.prodMk hp
  obtain ⟨_,hl⟩ := hg.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_Icc.image_of_continuousOn hpair.continuousOn)
  have hac : AbsolutelyContinuousOnInterval (fun s => F.R s (p s)) 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le ht]
    exact hl.comp hpair (mapsTo_image _ _)
  apply hac.congr
  rw [uIcc_of_le ht]
  intro t h
  simpa only [SplitProjection.Flow.out,phase,Pi.zero_apply,intervalIntegral.integral_zero,
    neg_zero,Real.exp_zero,one_smul] using (hy t h).2.symm

/-- Scalarize the fundamental theorem of calculus with continuous linear
functionals. The integrand is known to be Bochner integrable. -/
theorem integral_of_ac [CompleteSpace E] (ht : 0 ≤ T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hi : IntervalIntegrable w volume 0 T)
    (hd : ∀ᵐ s : ℝ, s ∈ Icc 0 T → HasDerivAt y (w s) s) : IntegralCurve T y w := by
  intro t h
  have hi' := subinterval hi h
  refine ⟨hi',?_⟩
  rw [← sub_eq_iff_eq_add',SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro l
  have hs : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht,uIcc_of_le h.1]
    exact Icc_subset_Icc_right h.2
  have hac : AbsolutelyContinuousOnInterval (l ∘ y) 0 t :=
    l.lipschitzWith.comp_absolutelyContinuousOnInterval (hy.mono hs)
  rw [map_sub,← l.intervalIntegral_comp_comm hi']
  refine hac.integral_deriv_eq_sub.symm.trans ?_
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hd] with s hds hs'
  have hm := hs (uIoc_subset_uIcc hs')
  rw [uIcc_of_le ht] at hm
  exact (l.hasFDerivAt.comp_hasDerivAt s (hds hm)).deriv

/-- The split solution is differentiated only after obtaining its
absolutely continuous representative on the whole interval. -/
theorem projected_curve [CompleteSpace E] (hp : PhysicalPropagation D ν C)
    (ht : 0 ≤ T) {x : Gas} (e : Equation q m univ T 0 x n u) :
    IntegralCurve T (fun t => D.data (u t))
      (fun t => F.A (D.data (u t)) + D.src (n t)) := by
  have p := hp ht e
  obtain ⟨_,_,b,_,hn,_⟩ := e.2
  have hb (s) (hs : s ∈ Icc 0 T) : ‖D.src (n s)‖ ≤ ‖D.src‖ * b :=
    (D.src.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hn.bd s hs) (norm_nonneg _))
  have hac := slowAC ht p.integrated hb
  apply integral_of_ac ht hac
  · exact (F.A.continuous.comp_continuousOn hac.continuousOn).intervalIntegrable.add
      (p.integrated.source_integrable ht (e.1.integrable ht) hb)
  · filter_upwards [p.ode] with t h hs
    simpa only [Pi.zero_apply,zero_smul,sub_zero] using h hs

/-- Model.Spectral.project, before any coordinate change. The gas model
may use different slow coordinates. Only its physical linear operator
and the equilibrium enter the argument. -/
theorem project [CompleteSpace E] (hp : PhysicalPropagation D ν C) (R : MemoryPDE.R1 q)
    {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {i' : E' →L[ℝ] Gas} {P' : Gas →L[ℝ] E'} (A : Model q m M i' P' r)
    (ht : 0 ≤ T) (hb : BoundedPair M T u n)
    (he : Transport q m 0 T u (fun t => A.linear (u t-M) + n t)) :
    IntegralCurve T (PositiveFlow.slow M D.data u)
      (fun t => F.A (PositiveFlow.slow M D.data u t) + D.src (n t)) := by
  obtain ⟨B,hB⟩ := hb
  let g := fun t => u t - M
  have h : Transport q m 0 T g (force A 0 n g) := by
    apply (Transport.background A.eq).mp
    apply he.congrOn ht
    · intro s _
      simp [g]
    · intro s _
      simp [force,g]
  exact projected_curve hp ht (ofTransport A R ht (zero_damping T)
    ⟨B,fun s hs => (hB s hs).1⟩ ⟨B,fun s hs => (hB s hs).2⟩ h)

end ExactFluid.FastSolver
end
