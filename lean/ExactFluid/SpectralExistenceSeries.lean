-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralExistencePerturbation

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralExistence
open MeasureTheory Set Filter Topology Real Spectrum SpectralSplit
open scoped ENNReal NNReal RealInnerProductSpace

namespace Perturbation
variable (r : Free.Rate) (K : Space →L[ℂ] Space)

def term (x : Space) : ℕ → ℝ → Space
  | 0, t => Free.flow r t x
  | n+1, t => ∫ s in (0:ℝ)..t, Free.flow r (t-s) (K (term x n s))

private theorem continuous_apply {U : CFlow}
    (h : Continuous (fun z : ℝ × Space => U z.1 z.2)) (x : Space) :
    Continuous (fun t => U t x) :=
  h.comp (continuous_id'.prodMk continuous_const)

private theorem continuous_step {U : CFlow}
    (h : Continuous (fun z : ℝ × Space => U z.1 z.2)) {f : ℝ → Space} (hf : Continuous f) :
    Continuous (fun t => ∫ s in (0:ℝ)..t, U (t-s) (K (f s))) := by
  have hh : Continuous (Function.uncurry (fun t s => U (t-s) (K (f s)))) :=
    h.comp ((continuous_fst.sub continuous_snd).prodMk (K.continuous.comp (hf.comp continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hh continuous_id'

theorem term_cont (x : Space) (n : ℕ) : Continuous (term r K x n) := by
  induction n with
  | zero => exact continuous_apply (U:=Free.flow r) (Free.flow_continuous r) x
  | succ n ih => exact continuous_step K (U:=Free.flow r) (Free.flow_continuous r) ih

theorem term_le (x : Space) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖term r K x n t‖ ≤ (‖x‖*(1/2:ℝ)^n) * exp (rate K*t) := by
  induction n generalizing t with
  | zero =>
    rw [term,pow_zero,mul_one]
    exact (free_le _ _ _).trans (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_exp_iff.mpr (mul_nonneg (rate_pos K).le ht)))
  | succ n ih =>
    rw [term,pow_succ,← mul_assoc]
    exact step_bound r K ht (by positivity) fun _ hs => ih hs.1

theorem majorant (x : Space) (T : ℝ) :
    Summable fun n : ℕ => (‖x‖*(1/2:ℝ)^n) * exp (rate K*T) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left _).mul_right _

theorem term_sum (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun n => term r K x n t :=
  Summable.of_norm_bounded (majorant K x t) fun n => term_le r K x n ht

def orbit (x : Space) (t : ℝ) := ∑' n, term r K x n (max 0 t)

theorem orbit_cont (x : Space) : Continuous (orbit r K x) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max 0 t + 1
  have ht : t < T := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have h0 : 0 < T := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  have hc : ContinuousOn (orbit r K x) (Iic T) := by
    apply continuousOn_tsum (f:=fun n s => term r K x n (max 0 s))
      (fun n => ((term_cont r K x n).comp (continuous_const.max continuous_id')).continuousOn)
      (majorant K x T)
    intro n s hs
    exact (term_le r K x n (le_max_left _ s)).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (max_le h0.le hs) (rate_pos K).le)) (by positivity))
  exact hc.continuousAt (Iic_mem_nhds ht)

theorem orbit_solves (x : Space) : Solves r K x (orbit r K x) := by
  refine ⟨(orbit_cont r K x).continuousOn,fun t ht => ?_⟩
  let F (n : ℕ) (s : ℝ) := Free.flow r (t-s) (K (term r K x n s))
  have hi (n : ℕ) : IntegrableOn (F n) (Ioc 0 t) :=
    (integrable r K (term_cont r K x n).continuousOn le_rfl ht t).1
  have hs : Summable (fun n => ∫ s in Ioc (0:ℝ) t, ‖F n s‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ ((majorant K x t).mul_left (volume.real (Ioc 0 t)*‖K‖))
    intro n
    rw [mul_assoc]
    apply le_trans (integral_mono_ae (hi n).norm (integrable_const
      (‖K‖ * (‖x‖*(1/2:ℝ)^n * exp (rate K*t)))) ?_)
    · rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
      rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    apply (free_le r _ _).trans
    apply (K.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left ((term_le r K x n hs'.1.le).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs'.2 (rate_pos K).le)) (by positivity))) (norm_nonneg _)
  have he (n : ℕ) : term r K x (n+1) t = ∫ s in Ioc (0:ℝ) t, F n s :=
    intervalIntegral.integral_of_le ht
  unfold orbit
  rw [max_eq_right ht,(term_sum r K x ht).tsum_eq_zero_add,term,
    intervalIntegral.integral_of_le ht]
  congr 1
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm hi hs]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
  rw [max_eq_right hs'.1.le, K.map_tsum (term_sum r K x hs'.1.le),
    (Free.flow r (t-s)).map_tsum (K.summable (term_sum r K x hs'.1.le))]

theorem orbit_max (x : Space) (t : ℝ) : orbit r K x (max 0 t) = orbit r K x t := by
  simp [orbit]

theorem orbit_add (x y : Space) (t : ℝ) :
    orbit r K (x+y) t = orbit r K x t + orbit r K y t := by
  have h := orbit_solves r K x
  have j := orbit_solves r K y
  have hs : Solves r K (x+y) (fun u => orbit r K x u + orbit r K y u) := by
    refine ⟨h.cont.add j.cont,fun u hu => ?_⟩
    rw [h.eq u hu,j.eq u hu,add_add_add_comm]
    simp only [map_add, intervalIntegral.integral_add (integrable r K h.cont le_rfl hu u)
      (integrable r K j.cont le_rfl hu u)]
  simpa only [orbit_max] using unique r K (orbit_solves r K (x+y)) hs (le_max_left 0 t)

theorem orbit_smul (c : ℂ) (x : Space) (t : ℝ) :
    orbit r K (c • x) t = c • orbit r K x t := by
  have h := orbit_solves r K x
  have hs : Solves r K (c • x) (fun u => c • orbit r K x u) := by
    refine ⟨(continuous_const (y := c)).continuousOn.smul h.cont,fun u hu => ?_⟩
    rw [h.eq u hu,smul_add]
    simp only [map_smul,intervalIntegral.integral_smul]
  simpa only [orbit_max] using unique r K (orbit_solves r K (c • x)) hs (le_max_left 0 t)

def evolution : Flow := fun t =>
  { toFun := fun x => orbit r K x t
    map_add' := fun x y => orbit_add r K x y t
    map_smul' := fun c x => orbit_smul r K c x t }

/-- Split the Volterra integral at the restart time. -/
theorem restart {x : Space} {f : ℝ → Space} (h : Solves r K x f)
    {a : ℝ} (ha : 0 ≤ a) : Solves r K (f a) (fun s => f (s+a)) := by
  refine ⟨h.cont.comp (continuous_id'.add continuous_const).continuousOn
    (fun s hs => add_nonneg hs ha),fun t ht => ?_⟩
  let G (u : ℝ) := Free.flow r (t+a-u) (K (f u))
  have h1 : (∫ u in (0:ℝ)..a, G u) =
      Free.flow r t (∫ u in (0:ℝ)..a, Free.flow r (a-u) (K (f u))) := by
    rw [← (Free.flow r t).intervalIntegral_comp_comm (integrable r K h.cont le_rfl ha a)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro u hu
    unfold G
    rw [add_sub_assoc,free_add r ht (sub_nonneg.mpr hu.2)]
  have h2 : (∫ u in a..t+a, G u) = ∫ u in (0:ℝ)..t, Free.flow r (t-u) (K (f (u+a))) := by
    have e := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) G a
    rw [zero_add] at e
    rw [← e]
    simp only [G,add_sub_add_right_eq_sub]
  have hi : IntervalIntegrable G volume 0 a := integrable r K h.cont le_rfl ha _
  have hj : IntervalIntegrable G volume a (t+a) :=
    integrable r K h.cont ha (le_add_of_nonneg_left ht) _
  rw [h.eq (t+a) (add_nonneg ht ha),← intervalIntegral.integral_add_adjacent_intervals hi hj,
    h1,h2,free_add r ht ha,← add_assoc,← map_add,← h.eq a ha]

theorem semigroup : ExactFluid.Semigroup.IsContinuousSemigroup (evolution r K) where
  zero x := by
    change orbit r K x 0 = x
    rw [(orbit_solves r K x).eq 0 le_rfl,free_zero,intervalIntegral.integral_same,add_zero]
  add s t hs ht x :=
    unique r K (restart r K (orbit_solves r K x) ht) (orbit_solves r K _) hs
  continuous x := (orbit_solves r K x).cont

theorem identity (t : ℝ) (ht : 0 ≤ t) (x : Space) :
    evolution r K t x = Free.flow r t x +
      ∫ s in (0:ℝ)..t, Free.flow r (t-s) (K (evolution r K s x)) :=
  (orbit_solves r K x).eq t ht

/-- The algebraic endomorphisms of Spectrum.Flow are bounded operators. -/
theorem norm_le (t : ℝ) (x : Space) :
    ‖evolution r K t x‖ ≤ (2 * exp (rate K * max 0 t)) * ‖x‖ := by
  have ht := le_max_left (0:ℝ) t
  have hs : Summable (fun n => ‖term r K x n (max 0 t)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => term_le r K x n ht) (majorant K x (max 0 t))
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum (fun n => term_le r K x n ht) (majorant K x (max 0 t))).trans_eq
  rw [tsum_mul_right,tsum_mul_left,tsum_geometric_two]
  ring

theorem bounded (t : ℝ) : Continuous (evolution r K t) :=
  ((evolution r K t).mkContinuous _ (norm_le r K t)).continuous

theorem negative {t : ℝ} (ht : t ≤ 0) (x : Space) : evolution r K t x = x := by
  change orbit r K x t = _
  rw [← orbit_max,max_eq_left ht]
  exact (semigroup r K).zero x

end Perturbation
end ExactFluid.SpectralExistence
end
