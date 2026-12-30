-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PencilModes
public import ExactFluid.PerturbDense
public import ExactFluid.RelativeAxis
public import ExactFluid.MacroRank

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Branches
open ModeEnergy KernelGeometry

variable {m : Maxwell} {A B c : ℝ}

theorem five (m : Maxwell) : Module.finrank ℂ (macroSpace m) = 5 := by
  have hl : LinearIndependent ℂ (row m) :=
    MacroRank.independent (fun v => Real.sqrt (m.value v))
      (fun v => Real.sqrt_pos.mpr (m.value_pos v)) _ (row_ae m)
  simpa [macroSpace] using! finrank_span_eq_card hl

theorem physical_symmetry (m : Maxwell) (A B : ℝ) (v w : Velocity) :
    star (Physical.kernel m A B v w) = Physical.kernel m A B w v := by
  have he (v w : Velocity) : sep v w = sep w v := norm_sub_rev _ _
  have hz (v w : Velocity) : axial v w = -axial w v := by
    unfold axial
    rw [he v w, ← neg_div, neg_sub]
  rw [Physical.kernel, Physical.kernel, he v w,hz (v-m.mean) (w-m.mean),neg_sq,
    add_comm (‖v-m.mean‖^2)]
  exact Complex.conj_ofReal _

theorem nullspace (hc : 0 < c) (hd : Dissipation m c) (x : H) :
    LinearCollision m x 0 ↔ x ∈ macroSpace m := by
  constructor
  · intro hx
    have h := hd x 0 hx
    rw [inner_zero_right,neg_zero] at h
    have hn : x = project m x := by
      by_contra hne
      exact (not_lt_of_ge h) (mul_pos hc (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _))
    exact hn.symm ▸ project_mem m x
  intro hx
  have h0 : LinearCollision m 0 0 := by
    refine ⟨0,⟨measurable_zero,?_⟩,?_⟩
    · filter_upwards with v
      simp
    filter_upwards with v
    rw [show ModeEnergy.kernel m 0 v = 0 by ext; simp [ModeEnergy.kernel]]
    simp
  simpa using h0.add_macro hx

/-- The only velocity assumptions are the Grad formula, a microscopic
gap and symmetry of the bounded integral part. -/
theorem pencil {K : H →L[ℂ] H}
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (hc : 0 < c) (hd : Grad m c)
    (hk : ∀ u : H, ∀ᵐ v, K u v = ∫ w, Physical.kernel m A B v w * u w)
    (hs : ∀ x y : H, inner ℂ (K x) y = inner ℂ x (K y)) :
    Pencil (LinearCollision m) axisCoordinate (macroSpace m) := by
  have hD := decomposes_kernel hA hB hg hk
  have he (x y : H) : LinearCollision m x y ↔
      ∀ᵐ v, y v = K x v - (collisionRate m.value v : ℂ) * x v := by
    constructor
    · intro h
      filter_upwards [hD _ _ h] with v hv
      exact eq_sub_iff_add_eq.mpr hv
    intro hh
    apply collision_from_kernel hA hB hg
    filter_upwards [hh,hk x] with v hv hv'
    rwa [← hv']
  let F := MemoryPDE.frequency m
  have hgap := hd.dissipation hc.le (le_refl _)
  have hpos := mul_pos hc (minRate_pos m)
  refine ⟨?_,fun _ _ _ h h' => hD.deterministic h h',nullspace hpos hgap,
    ⟨_,hpos,hgap⟩,by unfold axisCoordinate; fun_prop,?_⟩
  · intro u w
    simp_rw [he]
    exact PerturbDense.selfadjoint _ (MemoryPDE.measurable_nu m)
      (fun v => F.nu_pos v) K hs u w
  · have hl (v : Velocity) : F.c * ‖v‖ ≤ collisionRate m.value v := by
      apply le_trans _ (F.lower v)
      apply mul_le_mul_of_nonneg_left _ F.pos.le
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
    refine ⟨F.c⁻¹ * ‖K‖,F.c⁻¹,fun x y h => ?_⟩
    obtain ⟨w,hw,hw'⟩ := RelativeAxis.bounded _ F.c F.pos hl K x y ((he _ _).mp h)
    exact ⟨w,hw,hw'.trans_eq (by ring)⟩

end Branches

end ExactFluid
end
