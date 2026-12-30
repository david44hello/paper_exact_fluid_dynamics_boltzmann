-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Coordinates

@[expose] public section

noncomputable section
namespace ExactFluid
open Set
open scoped NNReal

/-- Remark 3.2. For solutions staying on the graph, the fluid coordinates
at time T determine the full state throughout [0,T]. -/
theorem closedLaw.eqOn_past {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} {S : Set Gas} {K : Finset Wave} {D : Fields K →L[ℝ] E}
    {F G : Orbit} {T : ℝ≥0} (hl : closedLaw q S K D)
    (hF : solution q F) (hFS : onGraph S F) (hG : solution q G) (hGS : onGraph S G)
    (hT : D (moments q K (F T)) = D (moments q K (G T))) :
    EqOn F G (Icc 0 T) := by
  obtain ⟨R,V,C,hC,hR,_,_,hL,hode⟩ := hl
  let π := fun g => D (moments q K g)
  let x := fun (H : Orbit) (t : ℝ) => π (H t.toNNReal)
  have inv : LeftInvOn R π S := hR
  have lip : LipschitzOnWith ⟨C,hC⟩ V (π '' S) := lipschitzOnWith_iff_norm_sub_le.mpr hL
  have hf := hode F hF hFS
  have hg := hode G hG hGS
  have same : EqOn (x F) (x G) (Icc 0 (T : ℝ)) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => π '' S)
      (fun _ _ => lip)
      (fun t ht => (hf t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => ((hf t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).hasDerivWithinAt)
      (fun t _ => mem_image_of_mem π (hFS t.toNNReal))
      (fun t ht => (hg t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => ((hg t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).hasDerivWithinAt)
      (fun t _ => mem_image_of_mem π (hGS t.toNNReal))
      (by simpa only [x, π, Real.toNNReal_coe] using hT)
  intro t ht
  apply inv.injOn (hFS t) (hGS t)
  simpa only [x, Real.toNNReal_coe] using same (x := (t : ℝ)) ⟨t.coe_nonneg, ht.2⟩

end ExactFluid
end
