-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralKernel

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency
open KernelGeometry

def cylinderBound (ν : ℝ → ℝ) (lo : ℝ) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, Measurable f → (∀ z, 0 ≤ f z) → Integrable f →
    Integrable (fun w : Velocity => f (ν ‖w‖, w 0) / bracket w) ∧
      (∫ w : Velocity, f (ν ‖w‖, w 0) / bracket w) ≤
        2 * Real.pi / lo * ∫ z, f z

theorem divisor_sq (ν : Velocity → ℝ) (a b k : ℝ) (w : Velocity) :
    ‖divisor ν a b k w‖^2 = (ν w - a)^2 + (k * (w 0 - b))^2 := by
  rw [Complex.sq_norm]
  simp [divisor, Complex.normSq_apply, sq]

def planeMajorant (d R a b k V : ℝ) (z : ℝ × ℝ) : ℝ :=
  R * Real.exp (-d * R * |z.1 - V|) /
    ((z.1-a)^2 + (k * (z.2-b))^2) ^ (5/6:ℝ)

theorem plane_nonneg (d R a b k V : ℝ) (hR : 0 < R) (z : ℝ × ℝ) :
    0 ≤ planeMajorant d R a b k V z := by
  unfold planeMajorant
  positivity

variable {ν ν' : ℝ → ℝ} {lo hi : ℝ}

theorem Frequency.dominate (h : Frequency ν ν' lo hi) {c : ℝ} (hc : 0 < c)
    (a b k : ℝ) (v w : Velocity) (hne : v ≠ w) :
    let d := c * (5/3) / (2*hi)
    let U := 2 + 2 / (c * (5/3))
    ‖layerFactor c (divisor (fun y => ν ‖y‖) a b k) v w‖ ^ (5/3:ℝ) ≤ U *
      (planeMajorant d (bracket v) a b k (ν ‖v‖) (ν ‖w‖, w 0) / bracket w) := by
  dsimp only
  unfold layerFactor planeMajorant
  rw [SplitKernel.powered _ _ _ _ (norm_nonneg _), divisor_sq]
  have hr : 1 ≤ bracket v := by unfold bracket; exact Real.one_le_sqrt.mpr (by nlinarith)
  obtain ⟨hs, _, _, _, hw⟩ := geometry v w hne
  have he := GaussianLayer.layer (bracket v) (bracket w) (ν ‖w‖ - ν ‖v‖)
    (sep v w) (axial v w) hi (c*(5/3)) hr (bracket_pos w).le hs.le hw h.pos'
    (by positivity) (h.width v w hne)
  rw [mul_comm (bracket w)] at he
  have he' := (le_div_iff₀ (bracket_pos w)).mpr he
  apply (div_le_div_of_nonneg_right he' (by positivity)).trans
  exact le_of_eq (by ring)

theorem Frequency.layer_bound (h : Frequency ν ν' lo hi) (hco : cylinderBound ν lo)
    {c : ℝ} (hc : 0 < c) :
    ∃ B > (0 : ℝ), ∀ k > (0:ℝ), ∀ a b : ℝ, ∀ v : Velocity,
      momentBound (5/3) (layerFactor c (divisor (fun w => ν ‖w‖) a b k) v)
        (B / k * bracket v ^ (2/3:ℝ)) := by
  let d := c * (5/3) / (2*hi)
  let U : ℝ := 2 + 2 / (c * (5/3))
  have hU : 0 < U := by unfold U; positivity
  have hd : 0 < d := by have := h.pos'; unfold d; positivity
  have hI := Layer.i2Const_pos hd
  have hπ : 0 < 2 * Real.pi / lo := div_pos (by positivity) h.pos
  refine ⟨U * (2 * Real.pi / lo) * Layer.i2Const d, by positivity, ?_⟩
  intro k hk a b v
  let f := planeMajorant d (bracket v) a b k (ν ‖v‖)
  let g := fun w : Velocity => f (ν ‖w‖, w 0) / bracket w
  let l := layerFactor c (divisor (fun w => ν ‖w‖) a b k) v
  have hf : Measurable f := by unfold f planeMajorant; fun_prop
  have hm : Measurable l := by
    have hmD (φ : Velocity → ℝ) (hp : Measurable φ) :
        Measurable (divisor φ a b k) := by unfold divisor; fun_prop
    unfold l layerFactor axial sep
    exact Measurable.div (by fun_prop) (hmD _ h.measurable).norm
  obtain ⟨hiF, hF⟩ := Layer.i2_affine_le hd (bracket_pos v) hk a b (ν ‖v‖)
  obtain ⟨hiG, hG⟩ := hco f hf (plane_nonneg _ _ _ _ _ _ (bracket_pos v)) hiF
  have hdom : ∀ᵐ w, ‖l w‖ ^ (5/3:ℝ) ≤ U * g w := by
    filter_upwards [volume.ae_ne v] with w hw
    exact h.dominate hc a b k v w hw.symm
  have hInt : Integrable (fun w => ‖l w‖ ^ (5/3:ℝ)) := by
    apply (hiG.const_mul U).mono' (by fun_prop)
    filter_upwards [hdom] with w hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hw
  refine ⟨hm, hInt, (integral_mono_ae hInt (hiG.const_mul U) hdom).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left hF hπ.le)) hU.le).trans ?_
  exact le_of_eq (by ring)

end HighFrequency

end ExactFluid
end
