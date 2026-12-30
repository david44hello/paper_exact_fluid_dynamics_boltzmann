-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.PolarRadial
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

private lemma radial_eq (c p s : ℝ) (hs : 0 < s) :
    s^2 * ((1/s) * Real.exp (-c*s^2))^p =
      s^(2-p) * Real.exp (-(c*p)*s^2) := by
  rw [Real.mul_rpow (div_nonneg zero_le_one hs.le) (Real.exp_pos _).le,
      Real.div_rpow zero_le_one hs.le, Real.one_rpow,
      ← Real.exp_mul, Real.rpow_sub hs, Real.rpow_two]
  rw [show -c * s^2 * p = -(c*p) * s^2 by ring]
  simp only [div_eq_mul_inv, one_mul, mul_assoc]

theorem radial (c p : ℝ) (hc : 0 < c) (hp : p < 3) (hpos : 0 < p) :
    ∃ C > (0:ℝ), ∀ (r A : ℝ), 0 ≤ r → 0 < A →
      ∀ f : ℝ → ℝ, Measurable f →
        (∀ s > 0, 0 ≤ f s ∧ f s ≤ A / Real.sqrt (1+r^2)) →
        IntegrableOn (fun s : ℝ => s^2 * ((1/s) * Real.exp (-c*s^2))^p * f s) (Ioi 0) ∧
        (∫ s in Ioi (0:ℝ), s^2 * ((1/s) * Real.exp (-c*s^2))^p * f s) ≤
          C * A / Real.sqrt (1+r^2) := by
  let g : ℝ → ℝ := fun s => s^(2-p) * Real.exp (-(c*p)*s^2)
  have hg : Integrable g (volume.restrict (Ioi (0 : ℝ))) := by
    have hs : -1 < (2 : ℝ) - p := by linarith
    have hb : 0 < c * p := mul_pos hc hpos
    simpa only [g, IntegrableOn, neg_mul, Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_sq (s := 2-p) (b := c*p)
        (by assumption) (by assumption))
  let J : ℝ := ∫ s in Ioi (0 : ℝ), g s
  refine ⟨|J| + 1, by positivity, ?_⟩
  intro r A _hr hA f hf hbound
  let K : ℝ := A / Real.sqrt (1+r^2)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hdom : Integrable (fun s => g s * K)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hg.mul_const K
  have hbounds : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ g s * f s ∧ g s * f s ≤ g s * K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hgs : 0 ≤ g s :=
      mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.exp_pos _).le
    obtain ⟨hf0, hfK⟩ := hbound s hs0
    exact ⟨mul_nonneg hgs hf0, mul_le_mul_of_nonneg_left hfK hgs⟩
  have hgf : Integrable (fun s => g s * f s)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine hdom.mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hbounds] with s hs
    change ‖g s * f s‖ ≤ g s * K
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have heq :
      (fun s : ℝ => s^2 * ((1/s) * Real.exp (-c*s^2))^p * f s)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s => g s * f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact congrArg (fun x : ℝ => x * f s) (radial_eq c p s hs)
  refine ⟨hgf.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  calc
    (∫ s in Ioi (0 : ℝ), g s * f s) ≤
        ∫ s in Ioi (0 : ℝ), g s * K :=
      integral_mono_ae hgf hdom (hbounds.mono fun _ hs => hs.2)
    _ = J * K := by simp only [J, integral_mul_const]
    _ ≤ (|J| + 1) * K :=
      mul_le_mul_of_nonneg_right
        ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)) hK
    _ = (|J| + 1) * A / Real.sqrt (1+r^2) :=
      (mul_div_assoc (|J| + 1) A (Real.sqrt (1+r^2))).symm

end ExactFluid.PolarRadial
end
