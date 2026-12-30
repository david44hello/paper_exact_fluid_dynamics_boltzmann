-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Kinetic
public import ExactFluid.RadialLayer
public import ExactFluid.Semigroup

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace HighFrequency
open KernelGeometry ExactFluid.Semigroup

def angularBound : Prop :=
  ∀ c p : ℝ, 0 < c → p < 3 → 0 < p → ∃ A > (0 : ℝ), ∀ v : Velocity,
    Integrable (fun w => ‖angularFactor c v w‖ ^ p) ∧
      (∫ w, ‖angularFactor c v w‖ ^ p) ≤ A / bracket v

def noModes (K : Velocity → Velocity → ℂ) (ν : Velocity → ℝ) (k₀ : ℝ) : Prop :=
  ∀ k ≥ k₀, ∀ z : ℂ, ∀ u : Velocity → ℂ,
    MemLp u 2 → modeEquation K ν k z u → ∀ᵐ v, u v = 0

/-- Exclusion in the conjugated, unit-mass and unit-temperature coordinates.
Both estimates used here are uniform in the complex spectral parameter. -/
theorem normalized {A B lo hi : ℝ} {ν ν' : ℝ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hν : Frequency ν ν' lo hi)
    (hcyl : cylinderBound ν lo) (hang : angularBound) :
    ∃ k₀ > (0:ℝ), noModes (gradKernel A B) (fun v => ν ‖v‖) k₀ := by
  obtain ⟨P, hP, h₁⟩ := hang (1/20) 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Q, hQ, h₂⟩ := hang (1/40) (5/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨R, hR, h₃⟩ := hν.layer_bound hcyl (by norm_num : (0:ℝ)<1/40)
  have hm (c : ℝ) (v : Velocity) : Measurable (angularFactor c v) := by
    unfold angularFactor axial sep
    fun_prop
  have hsq := fun v => l2_of_angular hA hB hP.le v ⟨hm _ v, h₁ v⟩
  refine exclude _ _ Q R (B+16*A) _ hQ.le hR.le (by positivity)
    (measurable_kernel A B) hν.measurable (fun v => (hsq v).1) (fun v => (hsq v).2) ?_
  intro k hk a b v
  exact ⟨_, _, ⟨hm _ _, h₂ v⟩, h₃ k hk a b v, factorize hA hB _ v⟩

def scale (m : Maxwell) : ℝ := m.mass * Real.sqrt m.temperature
def drift (m : Maxwell) (k : Velocity) : ℂ := ↑(inner ℝ k m.mean) * Complex.I

theorem scale_pos (m : Maxwell) : 0 < scale m :=
  mul_pos m.mass_pos (Real.sqrt_pos.mpr m.temp_pos)

/-- The graph of the operator, including the multiplication domain, in the
conjugated coordinates. A and B are the constants in the Grad kernel. -/
def modeGraph (m : Maxwell) (k : Velocity) (A B : ℝ) (ν : ℝ → ℝ) (u y : Y₀) : Prop :=
  MemLp (fun v => (ν ‖v‖ : ℂ) * u v) 2 ∧
  ∀ᵐ v : Velocity, y v =
    ↑(scale m) * ((∫ w, gradKernel A B v w * u w) -
      (↑(ν ‖v‖) + ↑(‖k‖ / m.mass * v 0) * Complex.I) * u v) - drift m k * u v

theorem no_eigenvalue {A B k₀ : ℝ} {ν : ℝ → ℝ}
    (h : noModes (gradKernel A B) (fun v => ν ‖v‖) k₀) (m : Maxwell)
    (k : Velocity) (hk : k₀ * m.mass ≤ ‖k‖) (z : ℂ) (u : Y₀)
    (hu : modeGraph m k A B ν u (z • u)) : u = 0 := by
  have hscale : (scale m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos m).ne'
  have he : modeEquation (gradKernel A B) (fun v => ν ‖v‖) (‖k‖ / m.mass)
      ((z + drift m k) / scale m) u := by
    filter_upwards [hu.2, Lp.coeFn_smul z u] with v hv hs
    rw [hs, Pi.smul_apply, smul_eq_mul] at hv
    rw [div_mul_eq_mul_div] at hv
    field_simp
    linear_combination hv
  have hz := h _ ((le_div_iff₀ m.mass_pos).mpr hk) _ _ (Lp.memLp u) he
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 (volume : Measure Velocity)] with v hv h0
  exact hv.trans h0.symm

/-- Generator identification stated for all vectors, not just eigenvectors. -/
def generates (m : Maxwell) (k : Velocity) (A B : ℝ) (ν : ℝ → ℝ)
    (T : ℝ → Module.End ℂ Y₀) : Prop :=
  IsContinuousSemigroup T ∧ ∀ x : (generator T).domain, modeGraph m k A B ν x (generator T x)

/-- Theorem 4.1 in the Grad representation. The same cutoff works for every
mass, temperature, mean velocity and wave direction. -/
theorem large_wave_number {A B lo hi : ℝ} {ν ν' : ℝ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hν : Frequency ν ν' lo hi)
    (hcyl : cylinderBound ν lo) (hang : angularBound) :
    ∃ k₀ > (0:ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      (∀ z : ℂ, ∀ u : Y₀, modeGraph m k A B ν u (z • u) → u = 0) ∧
      ∀ T : ℝ → Module.End ℂ Y₀, generates m k A B ν T →
        (∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥) ∧
        ¬ ∃ V : Submodule ℂ Y₀, Module.finrank ℂ V = 5 ∧
          ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V := by
  obtain ⟨k₀,h₀,h⟩ := normalized hA hB hν hcyl hang
  refine ⟨k₀,h₀,fun m k hk => ⟨no_eigenvalue h m k hk, ?_⟩⟩
  intro T hT
  have hex (z : ℂ) (x : (generator T).domain)
      (he : generator T x = z • (x : Y₀)) : (x : Y₀) = 0 :=
    no_eigenvalue h m k hk z x (he ▸ hT.2 x)
  refine ⟨?_, hT.1.no_five_dimensional_invariant hex⟩
  intro V hV hiV
  exact (hT.1.on_invariant hiV).eq_bot_of_no_eigenvalue hex

end HighFrequency

end ExactFluid
end
