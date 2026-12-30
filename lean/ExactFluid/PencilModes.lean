-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.RawBranch
public import ExactFluid.Rellich

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Branches
open ModeEnergy SlowGas.Modes

def axisCoordinate (v : Velocity) := v 0

theorem inner_axis (r : ℝ) (v : Velocity) : inner ℝ (axis r) v = r * axisCoordinate v := by
  simp [axis,axisCoordinate,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]

variable {m : Maxwell} {A B : ℝ}

theorem in_domain (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    {x y : H} (hL : LinearCollision m x y) :
    Physical.domain m x ∧ ∀ᵐ v : Velocity, y v =
    (∫ w, Physical.kernel m A B v w * x w) - ↑(collisionRate m.value v) * x v := by
  obtain ⟨K,hK⟩ := Physical.kernel_operator m hA hB
  have hh := decomposes_kernel hA hB hg hK x y hL
  constructor
  · apply (Lp.memLp (K x - y)).ae_eq
    filter_upwards [hh,Lp.coeFn_sub (K x) y] with v hv hs
    rw [hs,Pi.sub_apply,← hv,add_sub_cancel_left]
    rfl
  filter_upwards [hh,hK x] with v hv hk
  rw [← hk]
  exact eq_sub_iff_add_eq.mpr hv

theorem criterion (hm : m.mean = 0) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula m A B)
    (p : Pencil (LinearCollision m) axisCoordinate (macroSpace m)) (r : ℝ) (z : ℂ) :
    atParameter (LinearCollision m) axisCoordinate (parameter r) z ↔
      HasMode m (axis r) z := by
  constructor
  · rintro ⟨x,y,w,hx,hL,hw,he⟩
    obtain ⟨hd,h⟩ := in_domain hA hB hg hL
    apply to_profile hA hB hg hx
    refine ⟨hd,?_⟩
    rw [← he]
    filter_upwards [h, hw,Lp.coeFn_add y (parameter r • w),Lp.coeFn_smul (parameter r) w]
      with v hv hw' ha hs
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hv,hw',inner_axis,parameter]
    push_cast
    ring
  intro h
  obtain ⟨x,y,T,hx,hL,ht,he⟩ := from_profile hm (axis r) z h
  obtain ⟨a,d,hb⟩ := p.relative
  obtain ⟨w,hw,_⟩ := hb x y hL
  refine ⟨x,y,w,hx,hL,hw,?_⟩
  rw [← he,sub_eq_add_neg]
  congr 1
  apply Lp.ext
  filter_upwards [hw,ht,Lp.coeFn_smul (parameter r) w,Lp.coeFn_neg T] with v hv ht' hs hn
  rw [hs,Pi.smul_apply,smul_eq_mul,hv,hn,Pi.neg_apply,ht',inner_axis,parameter]
  push_cast
  ring

/-- Apply the general analytic splitting theorem along the imaginary
axis, and transport all eigenvalues back to physical densities. -/
theorem analytic_family (kato : Kato) (hA : 0 < A) (hB : 0 < B)
    (hg : Physical.GradFormula (centered m) A B)
    (h5 : Module.finrank ℂ (macroSpace (centered m)) = 5)
    (p : Pencil (LinearCollision (centered m)) axisCoordinate (macroSpace (centered m))) :
    Nonempty (AnalyticFamily m) := by
  obtain ⟨δ,hδ,f,h₀,hf,hr,hi⟩ := kato _ _ _ 5 (by decide) h5 p
  have he := criterion (m:=centered m) rfl hA hB hg p
  refine ⟨⟨δ,hδ,fun j r => f j (parameter r),?_,fun j => real_analytic (hf j),?_,?_⟩⟩
  · intro j
    simpa [parameter] using h₀ j
  · intro j r h
    exact (he _ _).mp (hr _ _ (by rwa [norm_parameter]))
  · intro r h z hmode hsmall
    have hk : ‖z‖ + ‖parameter r‖ ≤ δ := by rwa [norm_parameter,abs_of_nonneg h]
    obtain ⟨j,hj⟩ := hi _ _ hk ((he r z).mpr hmode)
    rcases h.eq_or_lt with h|h
    · subst r
      exact .inl ⟨rfl, hj.trans (by simpa [parameter] using h₀ j)⟩
    exact .inr ⟨h,j,hj⟩

end Branches

end ExactFluid
end
