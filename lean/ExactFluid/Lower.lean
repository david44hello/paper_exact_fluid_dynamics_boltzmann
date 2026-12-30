-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ModeMultiplier

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Fluid

variable {m : Maxwell} {z : ℂ} {ℓ : Velocity} {u y T : H}

/-- Conjugated operator identity in Lemma 1.2. Only boundedness of the
integral term is needed, not compactness. -/
def decomposes (m : Maxwell) (K : H →L[ℂ] H) : Prop :=
  ∀ u y : H, LinearCollision m u y →
    ∀ᵐ v : Velocity, y v + (denom m v : ℂ) * u v = K u v

theorem equation_bound {K : H →L[ℂ] H} (hK : decomposes m K)
    (hL : LinearCollision m u y) (ht : Transport ℓ u T) (he : y - T = z • u) :
    ‖act m (z,ℓ) u + (u - project m u)‖ ≤
      (MemoryPDE.frequency m).c⁻¹ * ‖K (u - project m u)‖ := by
  have hm : LinearCollision m (u - project m u) y := by
    rw [sub_eq_add_neg]
    exact hL.add_macro ((macroSpace m).neg_mem (project_mem m u))
  have he' : ∀ᵐ v : Velocity, y v - T v = z * u v := by
    have hh := Lp.coeFn_sub y T
    rw [he] at hh
    filter_upwards [hh,Lp.coeFn_smul z u] with v hv hu
    exact hv.symm.trans hu
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_add (act m (z,ℓ) u) (u-project m u),act_ae m (z,ℓ) u,
    hK _ _ hm,ht,he'] with v hv ha hk htr hv'
  have hν := denominator m v
  have hν' : (denom m v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hmult : multiplier (z,ℓ) v * u v = y v := by
    rw [htr] at hv'
    unfold multiplier
    dsimp only
    linear_combination -hv'
  rw [hv,Pi.add_apply,ha,product,hmult,← hk]
  rw [show y v / (denom m v : ℂ) + (u-project m u) v =
        (y v + (denom m v : ℂ)*(u-project m u) v) / (denom m v : ℂ) by field_simp]
  rw [norm_div,Complex.norm_real, Real.norm_of_nonneg hν.le,div_eq_mul_inv,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact inv_anti₀ (MemoryPDE.frequency m).pos ((MemoryPDE.frequency m).min_rate v)

theorem lower_estimate {K : H →L[ℂ] H} (hK : decomposes m K) :
    ∃ C > (0:ℝ), ∀ (ℓ : Velocity) (z : ℂ) (u y T : H),
      LinearCollision m u y → Transport ℓ u T → y - T = z • u →
      (‖z‖+‖ℓ‖) * ‖project m u‖ ≤ C * (1+(‖z‖+‖ℓ‖)) * ‖u - project m u‖ := by
  obtain ⟨a,ha,h⟩ := uniform_macro m
  let b := (MemoryPDE.frequency m).c⁻¹
  have hb : 0 < b := inv_pos.mpr (MemoryPDE.frequency m).pos
  let C := b * ‖K‖ + 1 + b
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C/a,by positivity,?_⟩
  intro ℓ z u y T hL ht he
  let x := u - project m u
  let r := ‖z‖+‖ℓ‖
  have h₁ : ‖act m (z,ℓ) u + x‖ ≤ b * (‖K‖ * ‖x‖) :=
    (equation_bound hK hL ht he).trans (mul_le_mul_of_nonneg_left (K.le_opNorm _) hb.le)
  have h₂ : ‖act m (z,ℓ) x + x‖ ≤ b * r * ‖x‖ + ‖x‖ :=
    (norm_add_le _ _).trans (add_le_add (act_le m (z,ℓ) x) le_rfl)
  have h₃ : act m (z,ℓ) (project m u) = (act m (z,ℓ) u + x) - (act m (z,ℓ) x + x) := by
    rw [add_sub_add_right_eq_sub,eq_sub_iff_add_eq,← act_add]
    unfold x
    rw [add_sub_cancel]
  have h₄ := h (z,ℓ) (project m u) (project_mem m u)
  rw [h₃] at h₄
  have h₅ := h₄.trans ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ ha.ne']
  have hr : 0 ≤ r := by unfold r; positivity
  change a * r * _ ≤ C * (1 + r) * ‖x‖
  change a * r * _ ≤ b * (‖K‖ * ‖x‖) + (b*r*‖x‖ + ‖x‖) at h₅
  unfold C
  linarith only [h₅, mul_nonneg hb.le (norm_nonneg x), mul_nonneg hr (norm_nonneg x),
    mul_nonneg (mul_nonneg (mul_nonneg hb.le (norm_nonneg K)) hr) (norm_nonneg x)]

/-- One set of constants for all Fourier indices and all masses in the
normalization of Proposition 2.7. -/
theorem constants {K : H →L[ℂ] H} {c : ℝ} (hK : decomposes m K) (hc : 0 < c)
    (hD : Dissipation m c) :
    ∃ p : Constants, Dissipation m p.gap ∧ p.d ≤ radius m p.gap ∧ EigenBounds p m := by
  obtain ⟨C,hC,hl⟩ := lower_estimate hK
  let p : Constants := ⟨max 1 C,c,radius m c,c,by positivity,hc,radius_pos _ hc,hc⟩
  refine ⟨p,hD,le_rfl,?_⟩
  intro ℓ z u y T _ hL ht he
  refine ⟨‖u-project m u‖,norm_nonneg _,le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _),
    (hl ℓ z u y T hL ht he).trans ?_, hD u y hL⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (norm_nonneg _)

end ModeEnergy

end ExactFluid
end
