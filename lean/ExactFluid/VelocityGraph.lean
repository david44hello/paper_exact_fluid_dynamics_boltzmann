-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowCoordinates

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Physical HighFrequency KernelGeometry

variable {m : Maxwell} {A B : ℝ}

/-- The velocity row of the physical kernel acts on L², before any spatial
averaging. -/
theorem physical_row (m : Maxwell) (hA : 0 ≤ A) (hB : 0 ≤ B) (v : Velocity) :
    MemLp (Physical.kernel m A B v) 2 := by
  let R := LinearIsometryEquiv.refl ℝ Velocity
  obtain ⟨x, rfl⟩ := (coord m R).surjective v
  rw [memLp_coord m R]
  apply (((grad_row hA hB x).const_mul (scale m : ℂ)).const_mul
    (↑(speed m ^ 3) : ℂ)⁻¹).ae_eq
  filter_upwards with w
  have hs := speed_pos m
  rw [← kernel_coord m R, inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem collision_from_kernel {x y : H} (hA : 0 < A) (hB : 0 < B)
    (hg : GradFormula m A B)
    (he : ∀ᵐ v : Velocity, y v =
      (∫ w, Physical.kernel m A B v w * x w) - ↑(collisionRate m.value v) * x v) :
    LinearCollision m x y := by
  let φ := fun v => x v / (Real.sqrt (m.value v) : ℂ)
  have hx (v : Velocity) : (↑(Real.sqrt (m.value v)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne'
  have hp (R : ℂ →L[ℝ] ℝ) :
      perturbation m φ R = unweight m (fun v => R (x v)) := by
    funext w
    unfold perturbation unweight φ
    rw [← smul_eq_mul, ← map_smul,← smul_eq_mul,← map_smul,Complex.real_smul,Complex.real_smul]
    congr 1
    have hs : (m.value w : ℂ) = (↑(Real.sqrt (m.value w)) : ℂ)^2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (m.value_pos w).le]
    rw [hs]
    have := hx w
    field_simp
  refine linearCollision_iff_kinetic.mpr ⟨φ,⟨?_,?_⟩,?_⟩
  · unfold φ Maxwell.value
    fun_prop
  · filter_upwards with v
    exact (mul_div_cancel₀ _ (hx v)).symm
  · filter_upwards [he, complex_linearized m hA hB hg x] with v hv hw
    rw [hv,← hw,hp,hp]
    have hs := (Real.sqrt_pos.mpr (m.value_pos v)).ne'
    simp [complexify,linearized, mul_div_cancel₀ _ hs]

/-- The norm of the complex multiplier controls both its real and
imaginary parts. Existence of the derivative therefore gives the full
multiplication domain, even for generalized eigenvectors. -/
theorem split_velocity {x y K : H} {ℓ : Velocity}
    (hA : 0 < A) (hB : 0 < B) (hg : GradFormula m A B)
    (hK : ∀ᵐ v, K v = ∫ w, Physical.kernel m A B v w * x w)
    (h : ∀ᵐ v, (y-K : H) v =
      (-(collisionRate m.value v : ℂ) - Complex.I * ↑(inner ℝ ℓ v)) * x v) :
    Physical.graph m ℓ A B x y ∧
    ∃ L T : H, LinearCollision m x L ∧ Transport ℓ x T ∧ y = L - T := by
  let f := fun v => Complex.I * ↑(inner ℝ ℓ v) * x v
  have hf : MemLp f 2 := by
    apply (Lp.memLp (y-K)).mono
    · unfold f
      fun_prop
    filter_upwards [h] with v hv
    unfold f
    rw [hv,norm_mul,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Complex.norm_I,one_mul,Complex.norm_real]
    simpa using Complex.abs_im_le_norm
      (-(collisionRate m.value v : ℂ) - Complex.I * ↑(inner ℝ ℓ v))
  have ht : Transport ℓ x (hf.toLp f) := hf.coeFn_toLp
  have hd : domain m x := by
    apply (Lp.memLp (y-K)).mono
    · have hm : Measurable (collisionRate m.value) := MemoryPDE.measurable_nu m
      fun_prop
    filter_upwards [h] with v hv
    rw [hv,norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Complex.norm_real]
    simpa using Complex.abs_re_le_norm
      (-(collisionRate m.value v : ℂ) - Complex.I * ↑(inner ℝ ℓ v))
  have he : Physical.graph m ℓ A B x y := by
    refine ⟨hd,?_⟩
    filter_upwards [h,hK,Lp.coeFn_sub y K] with v hv hk hsub
    rw [hsub,Pi.sub_apply,hk] at hv
    linear_combination hv
  refine ⟨he,y + hf.toLp f,hf.toLp f,collision_from_kernel hA hB hg ?_,ht,
    (add_sub_cancel_right _ _).symm⟩
  filter_upwards [he.2,ht,Lp.coeFn_add y (hf.toLp f)] with v hv ht' ha
  rw [ha,Pi.add_apply,hv,ht']
  ring

end ModeEnergy

end ExactFluid
end
