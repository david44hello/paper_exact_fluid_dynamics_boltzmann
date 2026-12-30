-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.StarChartShift

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart
open MeasureTheory Set Filter Topology PositiveFlow PositiveFlow.Model
open SlowGas (shiftL)
open scoped NNReal RealInnerProductSpace

variable {q σ : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A : SlowGas.Chart E} {D : Slow.Projected σ Gas E}
variable {G : Model q m M A.i A.π A.r} (H : Spectral G A.sys) (V : A.Action D)

theorem shift_negPart (a : Box) (y : Gas) : shiftL a (y⁻) = (shiftL a y)⁻ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (y⁻) (origin_preserves a),
    (origin_preserves a).quasiMeasurePreserving.ae (Manifold.ae_negPart y),
    Lp.coeFn_compMeasurePreserving y (origin_preserves a),
    Manifold.ae_negPart (shiftL a y)] with z hz hn hy hs
  exact hz.trans (hn.trans ((congrArg (fun x : ℝ => x⁻) hy.symm).trans hs.symm))

variable (radial : ∀ x y, ‖x‖ ≤ ‖y‖ → G.θ x ≤ G.θ y)

include radial in
theorem theta_shift (a : Box) (x : E) : G.θ (V.U a x) = G.θ x :=
  le_antisymm (radial _ _ (V.norm a x).le) (radial _ _ (V.norm a x).ge)

include H radial in
theorem damping_shift (a : Box) (b : SlowGas.Base A.r E) :
    A.sys.θ (V.onBase a b) = A.sys.θ b := by
  rw [H.θ_eq,H.θ_eq]
  exact theta_shift V radial a b.val

include H radial in
theorem source_shift (a : Box) (b : SlowGas.Base A.r E) (z : ↥A.π.ker) (hz : ‖z‖ ≤ A.r.δ) :
    A.sys.N (V.onBase a b) (V.onFast a z) = shiftL a (A.sys.N b z) := by
  have hw : ‖V.onFast a z‖ ≤ A.r.δ := (SlowGas.shiftL_norm a z.val).trans_le hz
  rw [H.N_eq _ _ hw,H.N_eq _ _ hz]
  change G.source (A.i (V.U a b.val) + shiftL a z.val) = _
  rw [V.embed,← map_add]
  unfold source rho
  rw [V.proj,theta_shift V radial,V.embed,SlowGas.collision_shift G.collisionLaw,
    map_add (shiftL a),map_smul (shiftL a),inclusion_shift,shift_negPart,
    map_add (shiftL a),map_smul (shiftL a),SlowGas.equilibrium_shift G.eq]

variable {T : ℝ} {n n' : ℝ → Gas} {x : ℝ → SlowGas.Base A.r E} {z : ℝ → ↥A.π.ker}

private theorem shifted_bound {a : Box}
    (hn : ∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ)
    (he : ∀ s ∈ Icc 0 T, n' s = shiftL a (n s)) :
    ∀ s ∈ Icc 0 T, ‖n' s‖ ≤ A.r.ε * A.r.δ := by
  intro s hs
  rw [he s hs,SlowGas.shiftL_norm]
  exact hn s hs

theorem slow_window (hT : 0 ≤ T) (hn : ∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ) :
    A.sys.Slow T x n ↔ IntegralCurve T (fun t => (x (T-t)).val)
      (fun t => H.B (x (T-t)).val + A.sys.θ (x (T-t)) • (x (T-t)).val + H.πs (n (T-t))) := by
  have h := H.slow_eq (x := x) (n := reverse T n) hT (fun _ ht => hn _ (reflect_mem ht))
  rw [reverse_reverse] at h
  exact h

private theorem map_curve [CompleteSpace E] {f v : ℝ → E} (U : E →L[ℝ] E)
    (h : IntegralCurve T f v) : IntegralCurve T (U ∘ f) (U ∘ v) := by
  intro s hs
  obtain ⟨hi,he⟩ := h s hs
  refine ⟨⟨U.integrable_comp hi.1,U.integrable_comp hi.2⟩,?_⟩
  simp only [Function.comp_apply, U.intervalIntegral_comp_comm hi,he,map_add]

variable [CompleteSpace E]
variable (fin : A.sys.ForcedFast)

include H radial fin in
theorem slow_shift (a : Box) (hT : 0 ≤ T) (hn : ∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ)
    (he : ∀ s ∈ Icc 0 T, n' s = shiftL a (n s)) (hx : A.sys.Slow T x n) :
    A.sys.Slow T (V.onBase a ∘ x) n' := by
  have h := map_curve (V.U a) ((slow_window H hT hn).mp hx)
  apply (slow_window H hT (shifted_bound hn he)).mpr
  refine Spectral.integral_congr hT (fun _ _ => rfl) ?_ h
  intro t ht
  simp only [Function.comp_apply,damping_shift H V radial,he _ (reflect_mem ht),
    projection_shift_small H fin (V.embed a) (V.proj a) (hn _ (reflect_mem ht)),map_add,map_smul]
  rw [← generator_shift H (V.embed a)]
  rfl

omit [CompleteSpace E] in
theorem fast_window {d : ℝ → ℝ} (hT : 0 ≤ T)
    (hk : ∀ t ∈ Icc 0 T, d (T-t) ∈ Icc 0 G.κ)
    (hc : ContinuousOn (fun t => d (T-t)) (Icc 0 T))
    (hn : ∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ) (hz : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ A.r.δ) :
    A.sys.Fast T d n z ↔ Transport q m 0 T (fun t => M + (z (T-t)).val)
      (fun t => G.fastForce H.πs (z (T-t)).val (n (T-t)) (d (T-t))) := by
  have h := H.fast_eq (z := z) (a := d) (n := reverse T n) hT hk hc (fun _ _ => rfl)
    ⟨max A.r.δ (A.r.ε * A.r.δ),fun t ht =>
      ⟨(hz _ (reflect_mem ht)).trans (le_max_left _ _),
       (hn _ (reflect_mem ht)).trans (le_max_right _ _)⟩⟩
  rw [reverse_reverse] at h
  exact h

include H fin in
theorem fast_shift (a : Box) (hT : 0 ≤ T) (hn : ∀ s ∈ Icc 0 T, ‖n s‖ ≤ A.r.ε * A.r.δ)
    (he : ∀ s ∈ Icc 0 T, n' s = shiftL a (n s)) (hz : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ A.r.δ)
    (hx : A.sys.Slow T x n) (hf : A.sys.Fast T (A.sys.θ ∘ x) n z) :
    A.sys.Fast T (A.sys.θ ∘ x) n' (V.onFast a ∘ z) := by
  have cy := Spectral.continuous hT ((slow_window H hT hn).mp hx)
  have hk (t : ℝ) (_ : t ∈ Icc 0 T) : (A.sys.θ ∘ x) (T-t) ∈ Icc 0 G.κ := by
    rw [Function.comp_apply,H.θ_eq]
    exact G.range _
  have hc : ContinuousOn (fun t => (A.sys.θ ∘ x) (T-t)) (Icc 0 T) := by
    have cθ : Continuous G.θ :=
      (LipschitzWith.of_dist_le_mul (K := ⟨A.r.K,A.r.Knn⟩) G.lip).continuous
    exact (cθ.comp_continuousOn cy).congr fun t _ => H.θ_eq _
  have h := transport_shift ((fast_window H hT hk hc hn hz).mp hf) a
  apply (fast_window H hT hk hc (shifted_bound hn he)
    (z := V.onFast a ∘ z) (fun t ht => (SlowGas.shiftL_norm a (z t).val).trans_le (hz t ht))).mpr
  apply h.restrict le_rfl hT le_rfl
  · intro t _
    simp only [Function.comp_apply,map_add,SlowGas.equilibrium_shift G.eq]
    rfl
  · intro t ht
    simp only [Function.comp_apply,fastForce,he _ (reflect_mem ht),
      projection_shift_small H fin (V.embed a) (V.proj a) (hn _ (reflect_mem ht)),V.embed,
      map_add,map_sub,map_smul,linear_shift,inclusion_shift]
    rfl

include H radial fin in
theorem commutes : V.Commutes where
  damping := damping_shift H V radial
  source := source_shift H V radial
  slow a {_ _ _ _} := slow_shift H V radial fin a
  fast a {_ _ _ _ _} := fast_shift H V fin a

end ExactFluid.StarChart
end
