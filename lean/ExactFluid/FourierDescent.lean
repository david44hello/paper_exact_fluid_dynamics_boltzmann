-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ModeRecovery

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

/-- A Fourier coefficient image is a quotient. Its generator cannot acquire
an eigenvalue missing from the original finite-dimensional generator. -/
theorem eigen_of_quotient (A : Module.End ℂ X) (B : Module.End ℂ Y) (J : X →ₗ[ℂ] Y)
    (hs : Function.Surjective J) (hc : ∀ x, B (J x) = J (A x)) {z : ℂ}
    (hz : B.HasEigenvalue z) : A.HasEigenvalue z := by
  by_contra hn
  have hi : Function.Injective (A - z • (1 : Module.End ℂ X)) := by
    apply LinearMap.ker_eq_bot.mp
    simpa [Module.End.hasEigenvalue_iff,Module.End.eigenspace_def] using hn
  have hsur := LinearMap.surjective_of_injective hi
  have hu : Function.Surjective (B - z • (1 : Module.End ℂ Y)) := by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨w,rfl⟩ := hsur x
    exact ⟨J w,by simp [hc]⟩
  obtain ⟨y,hy⟩ := hz.exists_hasEigenvector
  apply hy.2
  apply LinearMap.injective_iff_surjective.mpr hu
  simp [hy.apply_eq_smul]

variable {m : Maxwell} {K : H →L[ℂ] H}

theorem decomposes.deterministic (hK : decomposes m K) {x y y' : H}
    (hy : LinearCollision m x y) (hy' : LinearCollision m x y') : y = y' := by
  apply Lp.ext
  filter_upwards [hK _ _ hy,hK _ _ hy'] with v h h'
  exact add_right_cancel (h.trans h'.symm)

/-- The projected equation for arbitrary slow vectors. The slow space
need not have a basis consisting of eigenvectors. -/
def coefficientLaw (m : Maxwell) (ℓ : Velocity) (A : Module.End ℂ X) (J : X →ₗ[ℂ] H) : Prop :=
  ∀ x, ∃ y t : H, LinearCollision m (J x) y ∧ Transport ℓ (J x) t ∧ J (A x) = y - t

theorem descend {q ρ γ : ℝ} {g : Gas} {k : Wave}
    (hK : decomposes m K) (A : Module.End ℂ X) (J : X →ₗ[ℂ] H)
    (hA : ∀ z, A.HasEigenvalue z → -z.re < γ / ρ)
    (hl : coefficientLaw m (wave k ρ) A J)
    (x₀ : X) (hx : Represents m q g k (J x₀)) :
    Nonempty (Mode m q ρ γ g k) := by
  obtain ⟨R,hR⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have hid (x : J.range) : J (R x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hR x)
  let B := J.rangeRestrict.comp (A.comp R)
  have hb (x : J.range) : ∃ y t : H, LinearCollision m x y ∧ Transport (wave k ρ) x t ∧
      (B x).val = y - t := by
    obtain ⟨y,t,hy,ht,he⟩ := hl (R x)
    rw [hid] at hy ht
    exact ⟨y,t,hy,ht,he⟩
  have hcomm (x : X) : B (J.rangeRestrict x) = J.rangeRestrict (A x) := by
    obtain ⟨y,t,hy,ht,he⟩ := hb (J.rangeRestrict x)
    obtain ⟨y',t',hy',ht',he'⟩ := hl x
    have hy₀ := hK.deterministic hy hy'
    have ht₀ : t = t' := by
      apply Lp.ext
      filter_upwards [ht,ht'] with v hv hv'
      exact hv.trans hv'.symm
    exact Subtype.ext (he.trans (by rw [hy₀,ht₀]; exact he'.symm))
  have hs : Function.Surjective J.rangeRestrict :=
    LinearMap.range_eq_top.mp J.range_rangeRestrict
  exact ⟨⟨J.range,inferInstance,B,hb,fun z hz =>
    hA z (eigen_of_quotient A B J.rangeRestrict hs hcomm hz),J.rangeRestrict x₀,hx⟩⟩

end ModeEnergy

end ExactFluid
end
