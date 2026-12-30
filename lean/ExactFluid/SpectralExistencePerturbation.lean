-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralDuhamel

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralExistence
open MeasureTheory Set Filter Topology Real Spectrum SpectralSplit
open scoped ENNReal NNReal RealInnerProductSpace

namespace Perturbation

variable (r : Free.Rate) (K : Space →L[ℂ] Space)

theorem free_le (t : ℝ) (x : Space) : ‖Free.flow r t x‖ ≤ ‖x‖ := by
  change ‖Lp.compMeasurePreserving _ (Flights.shear t) (Free.multiplier r t x)‖ ≤ _
  rw [Lp.norm_compMeasurePreserving]
  exact Free.multiplier_le _ _ _

theorem free_zero (x : Space) : Free.flow r 0 x = x := by
  apply Lp.ext
  filter_upwards [Free.flow_ae r 0 le_rfl x] with z hz
  have he : Flights.move z.1 0 z.2 = z.1 := by
    funext i
    simp [Flights.move,Flights.fold]
  simpa only [he,mul_zero,exp_zero,one_smul,Prod.mk.eta] using hz

theorem free_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Space) :
    Free.flow r (s+t) x = Free.flow r s (Free.flow r t x) := by
  apply Lp.ext
  filter_upwards [Free.flow_ae r _ (add_nonneg hs ht) x,
    Free.flow_ae r _ hs (Free.flow r t x),
    (Flights.shear s).quasiMeasurePreserving.ae (Free.flow_ae r _ ht x)] with z h h' h''
  have he : Flights.move (Flights.move z.1 s z.2) t z.2 = Flights.move z.1 (s+t) z.2 := by
    funext i
    simp only [Flights.move,Flights.fold,PiLp.smul_apply,smul_eq_mul,add_assoc,← AddCircle.coe_add]
    ring_nf
  rw [h,h',h'',he,smul_smul,← Real.exp_add,mul_add]

/-- A continuous solution of the variation-of-constants equation on the half line. -/
structure Solves (x : Space) (f : ℝ → Space) : Prop where
  cont : ContinuousOn f (Ici 0)
  eq : ∀ t ≥ (0:ℝ), f t = Free.flow r t x +
    ∫ s in (0:ℝ)..t, Free.flow r (t-s) (K (f s))

theorem integrable {f : ℝ → Space} (hc : ContinuousOn f (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    IntervalIntegrable (fun s => Free.flow r (t-s) (K (f s))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have h : ContinuousOn (fun s => (t-s,K (f s))) (Icc a b) :=
    (continuous_const.sub continuous_id').continuousOn.prodMk
      (K.continuous.comp_continuousOn (hc.mono (show Icc a b ⊆ Ici 0 from fun _ hs => ha.trans hs.1)))
  exact ((Free.flow_continuous r).comp_continuousOn h).integrableOn_Icc.mono_set Ioc_subset_Icc_self

def rate := 2*(‖K‖+1)

theorem rate_pos : 0 < rate K := by unfold rate; positivity

/-- The Volterra operator gains a factor of 1/2 in the exponential weight. -/
theorem step_bound {f : ℝ → Space} {b t : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hf : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ b * exp (rate K * s)) :
    ‖∫ s in (0:ℝ)..t, Free.flow r (t-s) (K (f s))‖ ≤
      b * (1/2) * exp (rate K * t) := by
  let g (s : ℝ) := b * (1/2) * (exp (rate K * s) * rate K)
  have hc : Continuous g := by unfold g; fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (g := g) ?_
    (hc.intervalIntegrable _ _)).trans ?_
  · filter_upwards with s hs
    apply (free_le r _ _).trans
    apply (K.le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (hf s ⟨hs.1.le,hs.2⟩) (norm_nonneg K)).trans
    unfold g
    have h := mul_nonneg hb (exp_pos (rate K * s)).le
    generalize exp (rate K * s) = y at *
    unfold rate
    linarith only [h]
  · have he (s : ℝ) : HasDerivAt (fun u => exp (rate K * u)) (exp (rate K*s)*rate K) s := by
      simpa using ((hasDerivAt_id' s).const_mul (rate K)).exp
    unfold g
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => he s) ((show Continuous (fun s => exp (rate K*s)*rate K) by fun_prop).intervalIntegrable _ _)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by positivity)

theorem unique {x : Space} {f g : ℝ → Space} (hf : Solves r K x f)
    (hg : Solves r K x g) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=0) (b:=t)).bddAbove_image
    ((hf.cont.sub hg.cont).norm.mono (show Icc 0 t ⊆ Ici 0 from fun _ hs => hs.1))
  have hm (s) (hs : s ∈ Icc 0 t) : ‖f s - g s‖ ≤ M := hM ⟨s,hs,rfl⟩
  have h0 := (norm_nonneg _).trans (hm t ⟨ht,le_rfl⟩)
  have ha (n : ℕ) (s) (hs : s ∈ Icc 0 t) :
      ‖f s - g s‖ ≤ (M*(1/2:ℝ)^n)*exp (rate K*s) := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,mul_one]
      exact (hm s hs).trans (le_mul_of_one_le_right h0
        (one_le_exp_iff.mpr (mul_nonneg (rate_pos K).le hs.1)))
    | succ n ih =>
      rw [hf.eq s hs.1,hg.eq s hs.1,add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (integrable r K hf.cont le_rfl hs.1 s)
          (integrable r K hg.cont le_rfl hs.1 s),pow_succ,← mul_assoc]
      simp only [← map_sub]
      exact step_bound r K (f:=fun u => f u - g u) hs.1 (by positivity)
        (fun u hu => ih u ⟨hu.1,hu.2.trans hs.2⟩)
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1/2:ℝ) < 1)).const_mul M).mul_const (exp (rate K*t))
  rw [mul_zero,zero_mul] at hlim
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto' hlim fun n => ha n t ⟨ht,le_rfl⟩))

end Perturbation
end ExactFluid.SpectralExistence
end
