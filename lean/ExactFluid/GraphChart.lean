-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.KineticGraph
public import ExactFluid.SameGraph

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OuterCutoff
open ExactFluid.Graph ExactFluid.Manifold PositiveFlow SlowGas

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {q : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas} {P π : Gas →L[ℝ] E}
  {U : Box → E →ₗᵢ[ℝ] E} {B : E →L[ℝ] E}
  {R : MemoryPDE.R1 q} {hm : equilibrium q m M} {hi : ∀ x, P (i x) = x}
  {r : Rates} {θ : E → ℝ} {d : Damping θ r.δ (r.γ+2) r.K}
  (D : Equations R hm hi π B U r θ d) {g : Disk E r → Fast P}

/-- Use the graph already constructed. The path of the reference state
is a solution because both projected forcing terms vanish there. -/
def Equations.chart (hs : r.Small) (hg : D.L.Properties g) : Chart E where
  r := r
  small := hs
  i := i
  π := P
  left := hi
  sys := D.L
  g := g
  props := hg
  rest := by
    intro b hb
    have he : b = clip r 0 := Subtype.ext (hb.trans (clip_zero r).symm)
    rw [he]
    exact zero_past D.spectral.split.reduction.splits hm

/-- Every positive graph point can be reached over any finite past
horizon, by restricting the actual infinite history. -/
theorem Equations.covers (hs : r.Small) (hg : D.L.Properties g)
    (h : FluidGraph q M i P r.δ r.ν U (extend g)) : (D.chart hs hg).Covers M := by
  intro b hb T hT
  obtain ⟨p,hp,hx,hz,_⟩ := hg.backward b
  refine ⟨p,hp T hT,hx,?_⟩
  rw [hz]
  apply h.positive
  refine ⟨b.val,?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    exact hb
  have he : clip r b.val = b := Subtype.ext (clip_of_le (disk_bound b))
  change M + i b.val + (g (clip r b.val)).val = M + (i b.val + (g b).val)
  rw [he,add_assoc]

end OuterCutoff

end ExactFluid
end
