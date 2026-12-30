-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FreeCoefficient
public import ExactFluid.SliceDerivative

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Spectrum SpectralSplit ExactFluid.Semigroup

def rate (m : Maxwell) : Free.Rate where
  freq := collisionRate m.value
  measurable := MemoryPDE.measurable_nu m
  nonneg v := (denominator m v).le

def Duhamel (m : Maxwell) (T : Flow) (K : Space →L[ℂ] Space) : Prop :=
  ∀ t ≥ (0:ℝ), ∀ f, T t f = Free.flow (rate m) t f +
    ∫ s in (0:ℝ)..t, Free.flow (rate m) (t-s) (K (T s f))

variable {k : Wave} {J : Space →L[ℂ] H} {m : Maxwell} {A B : ℝ}
    {K : Space →L[ℂ] Space} {T : Flow}

theorem Slice.multiplier (hJ : Slice k J) (hT : linearFlow m T)
    (hd : Duhamel m T K) (x : (generator T).domain) :
    ∀ᵐ v : Velocity, (J (generator T x) - J (K x) : H) v =
      (-(collisionRate m.value v : ℂ) - Complex.I * ↑(inner ℝ (frequencyVector k) v)) * J x v := by
  let f := fun t : ℝ => T (max 0 t) x.val
  have hf : Continuous f :=
    (hT.1.continuous x).comp_continuous (continuous_const.max continuous_id')
      (fun _ => le_max_left _ _)
  have he (t : ℝ) (ht : 0 ≤ t) : f t = T t x := by simp [f,max_eq_right ht]
  have hu (u : Space) : Free.flow (rate m) 0 u = u := by
    have h := hd 0 le_rfl u
    simpa [hT.1.zero] using h.symm
  have hvar (t : ℝ) (ht : 0 < t) : f t = Free.flow (rate m) t x +
      ∫ s in (0:ℝ)..t, Free.flow (rate m) (t-s) (K (f s)) := by
    rw [he t ht.le,hd t ht.le]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.le]
    intro s hs
    dsimp only
    rw [he s hs.1]
  have hl : Tendsto (fun t : ℝ => t⁻¹ • (f t - x.val)) (𝓝[>] 0)
      (𝓝 (ExactFluid.Semigroup.generator T x)) := by
    apply Tendsto.congr' _ ((tendsto_quotient_iff_generator (hT.1.zero x.val)).mpr
      ⟨x.property,rfl⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [he t (le_of_lt ht)]
    rfl
  have hd₀ := DuhamelDerivative.free _ K (Free.flow_continuous (rate m)) hu f hf x.val _
    ((he 0 le_rfl).trans (hT.1.zero _)) hvar hl
  refine SliceDerivative.multiplier (exponent (rate m) k) (J x) _
    (fun t => J (Free.flow (rate m) t x)) (fun t ht => hJ.flight _ _ ht.le) ?_
  have ht := ((J.restrictScalars ℝ).continuous.tendsto _).comp hd₀
  let L := J.restrictScalars ℝ
  rw [← map_sub]
  refine Tendsto.congr' ?_ ht
  filter_upwards with t
  change L (t⁻¹ • (Free.flow (rate m) t x - x.val)) =
    t⁻¹ • (L (Free.flow (rate m) t x) - L x.val)
  exact (L.map_smul t⁻¹ _).trans (congrArg (fun y : H => t⁻¹ • y) (map_sub L _ _))

theorem Slice.equation (hJ : Slice k J) (hT : linearFlow m T)
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (hK : Flights.Acts K (Physical.kernel m A B)) (hd : Duhamel m T K)
    (x : (generator T).domain) :
    Physical.graph m (frequencyVector k) A B (J x) (J (generator T x)) ∧
      ∃ L U, LinearCollision m (J x) L ∧ Transport (wave k 1) (J x) U ∧
        J (generator T x) = L - U := by
  rw [wave, inv_one,one_smul]
  exact split_velocity hA hB hg (hJ.kernel m hA hB hK x) (hJ.multiplier hT hd x)

end ModeEnergy

end ExactFluid
end
