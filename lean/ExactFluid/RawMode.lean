-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ModeRecovery
public import ExactFluid.HydroRange

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open SlowGas.Modes

/-- Embed an eigenfunction in the raw Maxwellian space into Lebesgue L²
without changing the spectral parameter. -/
theorem from_profile {m : Maxwell} (hc : m.mean = 0) (k : Velocity) (z : ℂ)
    (h : HasMode m k z) :
    ∃ u y T : H, u ≠ 0 ∧ LinearCollision m u y ∧ Transport k u T ∧ y - T = z • u := by
  obtain ⟨ψ,⟨hm,hi⟩,hne,he⟩ := h
  change Velocity → ℂ at ψ
  let f := fun v => ψ v / (Real.sqrt (m.value v) : ℂ)
  let b := fun v => Complex.I * ↑(inner ℝ k v) * f v
  have hf : Measurable f := by unfold f Maxwell.value; fun_prop
  have hb : Measurable b := by unfold b; fun_prop
  have hen (v : Velocity) : energy m ψ v = (1+‖v‖^2)*‖f v‖^2 := by
    unfold energy f
    rw [hc,sub_zero,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow,Real.sq_sqrt (m.value_pos v).le,mul_div_assoc]
  have hfi : MemLp f 2 := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    apply hi.mono' (by fun_prop)
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _),hen]
    exact le_mul_of_one_le_left (sq_nonneg _) (by simp)
  have hbi : MemLp b 2 := by
    apply (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mpr
    apply (hi.const_mul (‖k‖^2)).mono' (by fun_prop)
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _),hen]
    unfold b
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ) k v) 2).trans ?_
    rw [mul_pow]
    gcongr
    linarith
  let u : H := hfi.toLp f
  let T : H := hbi.toLp b
  have hu : u =ᵐ[volume] f := hfi.coeFn_toLp
  have ht : T =ᵐ[volume] b := hbi.coeFn_toLp
  have hx (v : Velocity) : (↑(Real.sqrt (m.value v)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne'
  refine ⟨u,z • u + T,T,?_,linearCollision_iff_kinetic.mpr ?_,?_,add_sub_cancel_right _ _⟩
  · intro hz
    apply hne
    rw [hz] at hu
    filter_upwards [hu,Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv hw
    exact (div_eq_zero_iff.mp (hv.symm.trans hw)).resolve_right (hx v)
  · let φ := fun v => ψ v / (m.value v : ℂ)
    have hφ (R : ℂ →L[ℝ] ℝ) : perturbation m φ R = fun v => R (ψ v) := by
      funext v
      unfold perturbation φ
      rw [← smul_eq_mul,← map_smul,Complex.real_smul,mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (m.value_pos v).ne')]
    refine ⟨φ,⟨by unfold φ Maxwell.value; fun_prop,?_⟩,?_⟩
    · filter_upwards [hu] with v hv
      rw [hv]
      unfold f φ
      have hv' : (m.value v : ℂ) = (↑(Real.sqrt (m.value v)) : ℂ)^2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (m.value_pos v).le]
      conv_rhs => arg 2; arg 2; rw [hv']
      have := hx v
      field_simp
    · filter_upwards [he,hu,ht,Lp.coeFn_smul z u,Lp.coeFn_add (z • u) T] with v hv hu' ht' hs ha
      have hev : (Real.sqrt (m.value v) : ℂ) * ((z • u + T : H) v) = linear m ψ v := by
        rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hu',ht']
        unfold b f
        unfold SlowGas.Modes.generator at hv
        have := hx v
        field_simp
        linear_combination -hv
      rw [hφ,hφ]
      constructor
      · simpa [linear] using congrArg Complex.re hev
      · simpa [linear] using congrArg Complex.im hev
  · filter_upwards [ht, hu] with v ht' hu'
    rw [ht',hu']

theorem coercive_profile {m : Maxwell} {A B c : ℝ} (hm : m.mean = 0)
    (hA : 0 < A) (hB : 0 < B) (hG : Physical.GradFormula m A B)
    (hc : 0 < c) (hd : Grad m c) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ r ≥ (0:ℝ), ∀ z : ℂ,
      HasMode m (axis r) z → Slow.Spectral.Coercive C C d (‖z‖ + r) (-z.re) := by
  obtain ⟨K,hK⟩ := decomposes_of_grad hA hB hG
  obtain ⟨C,hC,h⟩ := lower_estimate hK
  have hd' := hd.dissipation hc.le (le_refl _)
  refine ⟨max 1 C, c * minRate m, by positivity, mul_pos hc (minRate_pos m),?_⟩
  intro r hr z hz
  obtain ⟨u,y,T,hne,hL,ht,he⟩ := from_profile hm (axis r) z hz
  have hu := norm_pos_iff.mpr hne
  have hv : ‖axis r‖ = r := by
    rw [EuclideanSpace.norm_eq]
    simp [axis,Fin.sum_univ_three,Real.sqrt_sq hr]
  have hproj := h _ _ _ _ _ hL ht he
  rw [hv] at hproj
  have he' : inner ℝ u y = z.re * ‖u‖ ^ 2 := by
    have h₁ : inner ℝ u y = inner ℝ u (z • u) := by
      rw [← he,inner_sub_right,ht.self,sub_zero]
    rw [h₁,real_pairing, inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [sq]
  have hc' := hd' u y hL
  rw [he'] at hc'
  refine ⟨‖project m u‖ / ‖u‖, ‖u-project m u‖ / ‖u‖,by positivity,by positivity,?_,?_,?_⟩
  · have ht' := norm_add_le (project m u) (u-project m u)
    rw [add_sub_cancel] at ht'
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hu, one_mul]
    exact ht'.trans (add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
  · rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hu.le
    exact hproj.trans (by gcongr; exact le_max_right _ _)
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity),neg_mul]
    exact hc'

end ModeEnergy

end ExactFluid
end
