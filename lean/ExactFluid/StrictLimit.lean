-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
namespace ExactFluid.StrictLimit
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem strict (f : E → F) (i : E →L[ℝ] F) (C r : ℝ) (hC : 0 < C) (hr : 0 < r)
    (h : ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖f x - f y - i (x - y)‖ ≤ C * (‖x‖ + ‖y‖) * ‖x-y‖) :
    HasStrictFDerivAt f i 0 := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have small (g : E × E → ℝ) (hg : Continuous g) (a : ℝ)
      (ha : g (0, 0) < a) :
      ∀ᶠ p in 𝓝 ((0 : E), (0 : E)), g p < a := by
    have hopen : IsOpen {p | g p < a} := isOpen_lt hg continuous_const
    exact hopen.mem_nhds ha
  filter_upwards [
    small (fun p => ‖p.1‖) continuous_fst.norm r (by simpa using hr),
    small (fun p => ‖p.2‖) continuous_snd.norm r (by simpa using hr),
    small (fun p => ‖p.1‖ + ‖p.2‖)
      (continuous_fst.norm.add continuous_snd.norm) (ε / C)
      (by simpa using div_pos hε hC)] with p hx hy hs
  have hc : C * (‖p.1‖ + ‖p.2‖) < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hs
  exact (h p.1 p.2 hx.le hy.le).trans
    (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _))

end ExactFluid.StrictLimit
end
