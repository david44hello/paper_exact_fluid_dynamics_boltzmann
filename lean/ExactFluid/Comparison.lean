-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Annulus

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open ExactFluid.Graph ExactFluid.Manifold SplitProjection MemoryPDE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q γ δ η : ℝ} {m : Maxwell} {M : Gas} {F : Flow E} {D : Split q m F}
  {R : R1 q} {hm : equilibrium q m M} {U : Box → E →ₗᵢ[ℝ] E}

/-- Lemma 2.5 in physical coordinates, with time translated from
[-T,0] to [0,T]. The radius and exponent are those of the graph. -/
theorem Built.comparison (W : Built R hm D U γ η δ) :
    Positive.Comparison M D.i D.data (3*δ) δ W.equations.model.Physical
      (fun x => M + D.i x + extend W.g x)
      (fun T => 4 * W.r.C * δ * Real.exp (-W.r.μ*T)) := by
  intro T hT v hv hb
  have hs := W.equations.spectral.split
  have h := shooting_comparison W.properties M D.data_i T hT v
  have hx (s) (h : s ∈ Icc (0:ℝ) T) : ‖D.data (v s - M)‖ ≤ 3 * W.r.δ :=
    (hb s h).1.trans_eq (congrArg ((3:ℝ) * ·) W.radius.symm)
  have hz (s) (h : s ∈ Icc (0:ℝ) T) :
      ‖v s - M - D.i (D.data (v s - M))‖ ≤ W.r.δ := (hb s h).2.trans_eq W.radius.symm
  have hm := (hs.modified_iff hT.le hx hz).mp hv.solves
  exact (h hm fun s ht => ⟨hx s ht,hz s ht⟩).trans_eq
    (congrArg (fun x => 4 * W.r.C * x * Real.exp (-W.r.μ*T)) W.radius)

end OuterCutoff

end ExactFluid
end
