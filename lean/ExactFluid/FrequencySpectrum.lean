-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Physical
public import ExactFluid.SpectralFlights
public import ExactFluid.RieszReductionOperator

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace FrequencySpectrum
open HighFrequency

def symbol (m : Maxwell) (k v : Velocity) : ℂ :=
  -↑(collisionRate m.value v) - ↑(inner ℝ k v) * Complex.I

def Represents (m : Maxwell) (A B : ℝ) (K : Y₀ →L[ℂ] Y₀) : Prop :=
  ∀ u : Y₀, ∀ᵐ v, K u v = ∫ w, Physical.kernel m A B v w * u w

def Resolves (m : Maxwell) (k : Velocity) (K : Y₀ →L[ℂ] Y₀) (z : ℂ) : Prop :=
  ∃ R : Y₀ →L[ℂ] Y₀, ∀ x f : Y₀, (R f = x ↔
    Physical.domain m x ∧ ∀ᵐ v, f v = K x v + (symbol m k v - z) * x v)

def NoEigen (m : Maxwell) (k : Velocity) (K : Y₀ →L[ℂ] Y₀) (z : ℂ) : Prop :=
  ∀ x : Y₀, Physical.domain m x → (∀ᵐ v, K x v + (symbol m k v - z) * x v = 0) → x = 0

end FrequencySpectrum

end ExactFluid
end
