-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.StarChartLinear

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart
open MeasureTheory Set Filter Topology PositiveFlow PositiveFlow.Model
open SlowGas (shiftL)
open scoped NNReal RealInnerProductSpace

variable {q σ : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : SlowGas.Chart E} {D : Slow.Projected σ Gas E}
variable {G : Model q m M A.i A.π A.r} (H : Spectral G A.sys)

theorem transport_shift {T : ℝ} {u n : ℝ → Gas} (h : Transport q m 0 T u n) (a : Box) :
    Transport q m 0 T (shiftL a ∘ u) (shiftL a ∘ n) := by
  obtain ⟨f,j,hf,hj,hu,hn,he⟩ := h
  have hm : Measurable (fun p : ℝ × Phase => (p.1, origin a p.2)) :=
    measurable_fst.prodMk ((origin_preserves a).measurable.comp measurable_snd)
  refine ⟨fun t => f t ∘ origin a,fun t => j t ∘ origin a,hf.comp hm,hj.comp hm,
    fun t ht => ?_,fun t ht => ?_,?_⟩
  · filter_upwards [(origin_preserves a).quasiMeasurePreserving.ae (hu t ht),
      SlowGas.density_shift q a (u t)] with z hz hz' using hz.trans hz'.symm
  · filter_upwards [(origin_preserves a).quasiMeasurePreserving.ae (hn t ht),
      SlowGas.starRhs_shift q m a (n t)] with z hz hz' using hz.trans hz'.symm
  filter_upwards [(origin_preserves a).quasiMeasurePreserving.ae he] with z hz
  intro t ht
  simpa only [Function.comp_apply,origin,SlowGas.flow,SlowGas.travel_shift] using hz t ht

theorem inclusion_shift (G : Model q m M A.i A.π A.r) (a : Box) (v : Gas) :
    shiftL a (G.J v) = G.J (shiftL a v) := by
  apply SlowGas.starRhs_ext q m
  filter_upwards [SlowGas.starRhs_shift q m a (G.J v),
    (origin_preserves a).quasiMeasurePreserving.ae (G.incl v),
    SlowGas.density_shift q a v,G.incl (shiftL a v)] with z hz hi hd hj
  exact hz.trans (hi.trans (hd.symm.trans hj.symm))

theorem linear_shift (G : Model q m M A.i A.π A.r) (a : Box) (v : Gas) :
    shiftL a (G.linear v) = G.linear (shiftL a v) := by
  have h := SlowGas.collision_shift G.collisionLaw a (M+v)
  rw [map_add,SlowGas.equilibrium_shift G.eq,SlowGas.nonlinear_source G.collisionLaw G.eq,
    SlowGas.nonlinear_source G.collisionLaw G.eq,map_add,
    SlowGas.collision_shift G.collisionLaw] at h
  exact (add_right_cancel h).symm

/-- Test the projected equation with a constant source on a unit window. -/
theorem project_constant [CompleteSpace E] {u : ℝ → Gas} {v : Gas} {x : E}
    (hb : ∃ C, ∀ t ∈ Icc (0:ℝ) 1, ‖u t - M‖ ≤ C)
    (hx : ∀ t, A.π (u t - M) = x)
    (he : Transport q m 0 1 u (fun t => G.linear (u t - M) + v)) :
    H.B x + H.πs v = 0 := by
  obtain ⟨C,hC⟩ := hb
  have h := (H.project (n := fun _ => v) zero_le_one
    ⟨max C ‖v‖,fun t ht => ⟨(hC t ht).trans (le_max_left _ _),le_max_right _ _⟩⟩
    he 1 ⟨zero_le_one,le_rfl⟩).2
  simpa [slow,hx,intervalIntegral.integral_const] using h.symm

/-- Lift a constant slow path with compensating force and translate it.
Projection then identifies the generator on translated vectors. -/
theorem generator_shift [CompleteSpace E] {a : Box} {U : E →L[ℝ] E}
    (hi : ∀ x, A.i (U x) = shiftL a (A.i x)) (x : E) :
    H.B (U x) = U (H.B x) := by
  have he := H.lift (x := fun _ => x) (w := fun _ => -H.B x) (T := 1) zero_le_one
    (by intro t _; simp) (stronglyMeasurable_const.indicator measurableSet_Icc)
  have hk := (transport_shift he a).add (background G.eq 1)
  have hf : Transport q m 0 1 (fun _ => A.i (U x) + M)
      (fun t => G.linear (A.i (U x) + M - M) + G.J (A.i (U (-H.B x)))) := by
    simpa only [Function.comp_def,Pi.add_def,Pi.zero_def,add_zero,add_sub_cancel_right,
      hi,map_add,linear_shift,inclusion_shift] using hk
  have h := project_constant H (u := fun _ => A.i (U x) + M)
    ⟨‖A.i (U x) + M - M‖,fun _ _ => le_rfl⟩
    (fun _ => by rw [add_sub_cancel_right,A.left]) hf
  rw [H.compatible,A.left,map_neg,← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

/-- A constant starred force in the fast equation produces a path with
zero slow projection. After translation its slow projection is still zero.
Testing the resulting equation determines the translated starred projection. -/
theorem projection_shift_small [CompleteSpace E] (fin : A.sys.ForcedFast)
    {a : Box} {U : E →L[ℝ] E} (hi : ∀ x, A.i (U x) = shiftL a (A.i x))
    (hp : ∀ y, A.π (shiftL a y) = U (A.π y)) {y : Gas} (hy : ‖y‖ ≤ A.r.ε * A.r.δ) :
    H.πs (shiftL a y) = U (H.πs y) := by
  let b := A.pt 0 (by simpa using A.r.δpos)
  have hd : A.sys.θ b = 0 :=
    (inner H).theta b (show ‖(0:E)‖ < A.r.δ by simpa using A.r.δpos)
  have f := fin (fun _ => b) (fun _ => y) continuous_const continuous_const (fun _ => hy)
  let z := f.truncation 1
  have hz (t : ℝ) (ht : t ∈ Icc 0 1) : ‖z (1-t)‖ ≤ A.r.radius :=
    f.truncation_bound (fun _ _ => A.sys.θnn _) (fun _ _ => hy) (reflect_mem ht)
  have h := (H.fast_eq (z := z) (n := fun _ => y) (a := fun _ => A.sys.θ b)
    (k := fun _ => 0) (T := 1) zero_le_one (fun _ _ => ⟨le_rfl,G.κnn⟩)
    continuousOn_const (fun _ _ => hd)
    ⟨max A.r.radius ‖y‖,fun t ht => ⟨(hz t ht).trans (le_max_left _ _),le_max_right _ _⟩⟩).mp
      (f.truncation_spec (R := 1) zero_le_one).1
  let u := fun t : ℝ => M + shiftL a (z (1-t)).val
  have hb : ∃ C, ∀ t ∈ Icc (0:ℝ) 1, ‖u t - M‖ ≤ C := by
    refine ⟨A.r.radius,fun t ht => ?_⟩
    unfold u
    rw [add_sub_cancel_left,SlowGas.shiftL_norm]
    exact hz t ht
  have hx (t : ℝ) : A.π (u t - M) = 0 := by
    unfold u
    rw [add_sub_cancel_left,hp,show A.π (z (1-t)).val = 0 from (z (1-t)).property,map_zero]
  have he : Transport q m 0 1 u (fun t =>
      G.linear (u t - M) + (shiftL a y - G.J (A.i (U (H.πs y))))) := by
    simpa only [u,Function.comp_def,fastForce,zero_smul,sub_zero,map_add,map_sub,
      SlowGas.equilibrium_shift G.eq,linear_shift,inclusion_shift,hi,add_sub_cancel_left]
      using transport_shift h a
  have eq := project_constant H hb hx he
  rw [map_zero,zero_add,map_sub,H.compatible,A.left] at eq
  exact sub_eq_zero.mp eq

theorem projection_shift [CompleteSpace E] (fin : A.sys.ForcedFast) (hε : 0 < A.r.ε)
    {a : Box} {U : E →L[ℝ] E} (hi : ∀ x, A.i (U x) = shiftL a (A.i x))
    (hp : ∀ y, A.π (shiftL a y) = U (A.π y)) (y : Gas) :
    H.πs (shiftL a y) = U (H.πs y) := by
  let c := A.r.ε * A.r.δ / (‖y‖ + 1)
  have hc : 0 < c := div_pos (mul_pos hε A.r.δpos) (by positivity)
  have h : ‖c • y‖ ≤ A.r.ε * A.r.δ := by
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : ‖y‖ + 1 ≠ 0)
  have e := projection_shift_small H fin hi hp h
  simp only [map_smul] at e
  exact smul_right_injective E hc.ne' e

end ExactFluid.StarChart
end
