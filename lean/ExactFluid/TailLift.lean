-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Polynomial
public import ExactFluid.MixedEnvelope
public import ExactFluid.PolySquare
public import ExactFluid.LargeTail

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency

def polyClass (q : ℝ) (u : Velocity → ℂ) : Prop :=
  AEStronglyMeasurable u volume ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ᵐ v, ‖u v‖ ≤ B * polynomialWeight q v

/-- Bootstrap a polynomially decaying eigenvector to Gaussian L².
Iterating the majorant A G + θⁿ B P avoids interchanging two Banach-space sums. -/
theorem gaussian_lift {K : Velocity → Velocity → ℂ} {q k : ℝ}
    (rows : TailRows K q) (z : ℂ) (u : Velocity → ℂ) (hp : polyClass q u)
    (heq : modeEquation K (fun v => UnitGas.ν ‖v‖) k z u) : MemLp u 2 := by
  obtain ⟨hm,B,hB,hU⟩ := hp
  have hes := rows.small
  have he := rows.pos
  have h1 : 0 < 1 - rows.η := by linarith
  let θ := (1-2*rows.η)/(1-rows.η)
  have ht : 0 ≤ θ := div_nonneg (by linarith) h1.le
  have ht' : θ < 1 := (div_lt_one h1).mpr (by linarith)
  obtain ⟨r,hr⟩ := frequency_grows (max 1 (max (‖z‖ / rows.η) (rows.C / (1-rows.η))))
  let R := max r rows.R
  let D := fun v : Velocity => z + ↑(UnitGas.ν ‖v‖) + ↑(k * v 0) * Complex.I
  let tail := {v : Velocity | R ≤ ‖v‖}
  have hd (v : Velocity) (hv : v ∈ tail) :
      0 < ‖D v‖ ∧ rows.C ≤ ‖D v‖ ∧ (1-2*rows.η)*UnitGas.ν ‖v‖ ≤ θ * ‖D v‖ := by
    obtain ⟨hrv,_⟩ := max_le_iff.mp (show max r rows.R ≤ ‖v‖ from hv)
    obtain ⟨hN,hN'⟩ := max_le_iff.mp (hr v hrv)
    obtain ⟨hNz,hNC⟩ := max_le_iff.mp hN'
    exact LargeTail.bound _ _ _ (k * v 0) he hes z (lt_of_lt_of_le zero_lt_one hN)
      (by rw [mul_comm]; exact (div_le_iff₀ he).mp hNz)
      (by rw [mul_comm]; exact (div_le_iff₀ h1).mp hNC)
  obtain ⟨A,hA,hcore⟩ := polynomial_on_ball q R
  apply PolySquare.square u hm (B * A) (by positivity)
  apply MixedEnvelope.bootstrap volume D u K gaussianWeight (polynomialWeight q) tail
    _ B θ (by positivity) hB ht ht' (fun v => (gaussianWeight_pos v).le)
    (fun v => (polynomialWeight_pos q v).le) hU _ _ _ heq
  · filter_upwards [hU] with v hv
    intro hn
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (hcore v (le_of_not_ge (show ¬ R ≤ ‖v‖ from hn))) hB)
  · exact ae_of_all _ (fun v hv => (hd v hv).1)
  · filter_upwards [rows.gaussian, rows.polynomial] with v hgv hpv
    intro hv
    obtain ⟨hg,hgb⟩ := hgv
    obtain ⟨hp,hpb⟩ := hpv (max_le_iff.mp (show max r rows.R ≤ ‖v‖ from hv)).2
    obtain ⟨_,h1',h2'⟩ := hd v hv
    exact ⟨hg,hp,hgb.trans (mul_le_mul_of_nonneg_right h1' (gaussianWeight_pos _).le),
      hpb.trans (mul_le_mul_of_nonneg_right h2' (polynomialWeight_pos _ _).le)⟩

/-- Remark 4.2 for polynomially bounded eigenfunctions in unit coordinates.
The cutoff is chosen before the weight and spectral parameter. -/
theorem polynomial_exclusion (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0:ℝ), ∀ k ≥ k₀, ∀ q > (6:ℝ), TailRows (gradKernel A B) q →
      ∀ z : ℂ, ∀ u : Velocity → ℂ, polyClass q u →
        modeEquation (gradKernel A B) (fun v => UnitGas.ν ‖v‖) k z u →
        ∀ᵐ v, u v = 0 := by
  obtain ⟨k₀,h₀,h⟩ := normalized hA.le hB.le UnitGas.bounds (pushforward UnitGas.bounds) spherical
  exact ⟨k₀,h₀,fun k hk _ _ rows z u hu he => h _ hk z u (gaussian_lift rows z u hu he) he⟩

end HighFrequency

end ExactFluid
end
