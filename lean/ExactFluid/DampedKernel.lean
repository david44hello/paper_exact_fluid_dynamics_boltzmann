-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MemoryPDE
public import ExactFluid.Vidav

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The Gaussian coordinates, compact source and conjugated gain. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace

abbrev Density := Point → ℝ
abbrev History := ℝ × Point → ℝ
abbrev Row := Velocity → Velocity → ℝ

variable {m : Maxwell}

/-- Multiply X coordinates by this factor to recover physical density. -/
def gaussian (m : Maxwell) (v : Velocity) : ℝ := (Xweight m v)⁻¹

theorem gaussian_pos (m : Maxwell) (v : Velocity) : 0 < gaussian m v :=
  inv_pos.mpr (Xweight_pos _ _)

@[fun_prop] theorem gaussian_meas (m : Maxwell) : Measurable (gaussian m) :=
  (Xweight_meas m).inv

/-- The cut kernel is dominated by the full kernel and compact in its input
velocity. The last bound follows from boundedness on the compact support. -/
structure Truncation (k : Row) (δ : ℝ) where
  cut : Row
  meas : Measurable (Function.uncurry cut)
  R : ℝ
  C : ℝ
  radius : 0 < R
  pos : 0 < C
  small : ∀ v, (∫ w, |k v w - cut v w|) ≤ δ
  dom : ∀ v w, |cut v w| ≤ |k v w|
  support : ∀ v w, R < ‖w‖ → cut v w = 0
  bound : ∀ v w, |cut v w| ≤ C
  weighted : ∀ v w, |cut v w| ≤ C * (1 / poly 2 w)^2

/-- Grad row assumptions in X coordinates. The identity is for the actual
hard-sphere gain less the projection, on bounded Borel velocity data. -/
structure Kernel (m : Maxwell) where
  k : Row
  meas : Measurable (Function.uncurry k)
  L : ℝ
  pos : 0 < L
  integrable : ∀ v, Integrable (k v)
  row : ∀ v, (∫ w, |k v w|) ≤ L
  approx : ∀ δ > 0, Nonempty (Truncation k δ)
  formula : ∀ (g : Velocity → ℝ), Measurable g → (∃ A, ∀ w, |g w| ≤ A) →
    ∀ᵐ v, K₁ m (fun w => gaussian m w * g w) v = gaussian m v * ∫ w, k v w * g w

def gainX (K : Kernel m) (g : Density) (z : Point) : ℝ :=
  ∫ w, K.k z.2 w * g (z.1,w)

theorem Kernel.meas_row (K : Kernel m) (v : Velocity) : Measurable (K.k v) :=
  K.meas.comp (measurable_const.prodMk measurable_id)

theorem gain_meas {α : Type*} [MeasurableSpace α] (K : Kernel m)
    {g : α → Density} {z : α → Point} (hg : Measurable (Function.uncurry g))
    (hz : Measurable z) : Measurable (fun a => gainX K (g a) (z a)) := by
  apply integral_meas
  exact (K.meas.comp ((hz.snd.comp measurable_fst).prodMk measurable_snd)).mul
    (hg.comp (measurable_fst.prodMk ((hz.fst.comp measurable_fst).prodMk measurable_snd)))

theorem row_bound {k g : Velocity → ℝ} {L A : ℝ} (hi : Integrable k)
    (hk : (∫ w, |k w|) ≤ L) (ha : 0 ≤ A) (hg : ∀ w, |g w| ≤ A) :
    |∫ w, k w * g w| ≤ L * A := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.abs.mul_const A) ?_).trans ?_
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg w) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hk ha

theorem gain_bound (K : Kernel m) {g : Density} {A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ z, |g z| ≤ A) (z : Point) : |gainX K g z| ≤ K.L * A :=
  row_bound (K.integrable z.2) (K.row z.2) ha (fun w => hg (z.1,w))


end
end ExactFluid.DampedCore
