-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverWindow
public import ExactFluid.OuterCutoff

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver

open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph ExactFluid.Manifold SplitProjection
open PositiveFlow.Model (reverse)
open Real (exp)
open scoped RealInnerProductSpace NNReal

variable {q T U R t : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : SplitProjection.Flow E} {D : SplitProjection.Split q m F} {r : Rates}
variable {A : Model q m M D.i D.data r}
variable {a a' k : ℝ → ℝ} {n n' : ℝ → Gas} {z w : ℝ → Fast D.data}

open SlowGas (shiftL shiftL_norm density_shift)
open MemoryPDE (nu frequency measurable_nu nu_compact)
open scoped Topology ENNReal

variable {c : Box} {Ue : E →ₗᵢ[ℝ] E}

theorem shift_rep (c : Box) (u : Gas) :
    ∀ᵐ z, shiftL c u z = u (origin c z) :=
  Lp.coeFn_compMeasurePreserving u (origin_preserves c)

theorem shift_J (c : Box) (m : Maxwell) (u : Gas) :
    J m (shiftL c u) = shiftL c (J m u) := by
  apply Lp.ext
  filter_upwards [J_eq m (shiftL c u),shift_rep c u,shift_rep c (J m u),
    (origin_preserves c).quasiMeasurePreserving.ae (J_eq m u)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rfl

theorem shift_cut (c : Box) (u : Gas) (j : ℕ) :
    shiftL c (cut u j) = cut (shiftL c u) j := by
  apply Lp.ext
  filter_upwards [shift_rep c (cut u j),shift_rep c u,cut_eq (shiftL c u) j,
    (origin_preserves c).quasiMeasurePreserving.ae (cut_eq u j)] with z h₁ h₂ h₃ h₄
  have he : origin c z ∈ patch j ↔ z ∈ patch j := Iff.rfl
  rw [h₁,h₃,h₄]
  by_cases h : z ∈ patch j <;> simp [he,h,h₂]

/-- Although a general source is not a datum, every velocity cutoff is. -/
theorem cut_range (m : Maxwell) (u : Gas) (j : ℕ) : ∃ v, J m v = cut u j := by
  let f := fun z : Phase => cut u j z * nu m z.2
  obtain ⟨B,hB,hν⟩ := nu_compact m j
  have hm : Measurable f :=
    (Lp.stronglyMeasurable (cut u j)).measurable.mul ((measurable_nu m).comp measurable_snd)
  have hf : MemLp f ∞ volume := by
    apply memLp_top_of_bound hm.aestronglyMeasurable (‖u‖*B)
    filter_upwards [cut_eq u j,gas_ae u] with z hz hu
    rw [Real.norm_eq_abs,show f z = cut u j z * nu m z.2 from rfl,
      abs_mul, abs_of_pos ((frequency m).nu_pos _),hz]
    by_cases h : z ∈ patch j
    · rw [indicator_of_mem h]
      exact mul_le_mul hu (hν _ h) ((frequency m).nu_pos _).le (norm_nonneg _)
    · rw [indicator_of_notMem h,abs_zero,zero_mul]
      exact mul_nonneg (norm_nonneg _) hB
  refine ⟨hf.toLp f,?_⟩
  apply Lp.ext
  filter_upwards [J_eq m (hf.toLp f),hf.coeFn_toLp] with z hz hw
  rw [hz,hw]
  exact mul_div_cancel_right₀ _ ((frequency m).nu_pos _).ne'

/-- Extend translation covariance by bounded convergence. This uses the
limit field of the source projection, since norm convergence need not hold. -/
theorem src_shift (hp : ∀ f, D.data (shift c f) = Ue (D.data f)) (u : Gas) :
    D.src (shiftL c u) = Ue (D.src u) := by
  have eq (j : ℕ) : D.src (cut (shiftL c u) j) = Ue (D.src (cut u j)) := by
    rw [← shift_cut]
    obtain ⟨v,hv⟩ := cut_range m u j
    rw [← hv,← shift_J]
    exact hp v
  exact tendsto_nhds_unique (D.limit (cut_limit (shiftL c u)))
    ((Ue.continuous.continuousAt.tendsto.comp (D.limit (cut_limit u))).congr'
      (Eventually.of_forall fun j => (eq j).symm))

theorem fastSrc_shift (hi : ∀ y, shift c (D.i y) = D.i (Ue y))
    (hp : ∀ f, D.data (shift c f) = Ue (D.data f)) (u : Gas) :
    D.fastSrc (shiftL c u) = shiftL c (D.fastSrc u) := by
  change shiftL c u - J m (D.i (D.src (shiftL c u))) =
    shiftL c (u - J m (D.i (D.src u)))
  rw [map_sub,← shift_J,src_shift hp,← hi]
  rfl

theorem quad_shift (A : Model q m M D.i D.data r) (c : Box) (u : Gas) :
    A.Q (shiftL c u) (shiftL c u) = shiftL c (A.Q u u) := by
  have hm := SlowGas.measurable_density q u
  have h₁ := A.collisionLaw (shiftL c u) (density q u ∘ origin c)
    (hm.comp (origin_preserves c).measurable)
    (by filter_upwards [density_shift q c u] with z h using h.symm)
  have h₂ := (origin_preserves c).quasiMeasurePreserving.ae
    (A.collisionLaw u (density q u) hm (Eventually.of_forall fun _ => rfl))
  apply SlowGas.density_ext q
  filter_upwards [h₁,h₂,density_shift q c (A.Q u u)] with z hx hy hz
  rw [hz]
  exact mul_left_cancel₀ ((frequency m).nu_pos z.2).ne' (hx.trans hy.symm)

theorem linear_shift (A : Model q m M D.i D.data r) (c : Box) (u : Gas) :
    A.linear (shiftL c u) = shiftL c (A.linear u) := by
  have h := quad_shift A c (M+u)
  rw [map_add,SlowGas.equilibrium_shift A.eq,expand,expand,map_add,quad_shift] at h
  exact add_right_cancel h

theorem Solves.translate (h : Solves A T a n z)
    (hi : ∀ y, shift c (D.i y) = D.i (Ue y))
    (hp : ∀ f, D.data (shift c f) = Ue (D.data f)) :
    Solves A T a (shiftL c ∘ n) (fastShift c Ue hp ∘ z) := by
  obtain ⟨B,hB⟩ := h.bound
  refine ⟨h.time,h.damping,h.continuous,⟨B,fun s hs => ?_⟩,?_⟩
  · change ‖shiftL c (z s).val‖ ≤ B ∧ ‖shiftL c (n s)‖ ≤ B
    rw [shiftL_norm,shiftL_norm]
    exact hB s hs
  · apply (h.equation.spaceShift c).congrOn h.time (fun _ _ => rfl)
    intro s _
    let v := state T z s
    let u := n (T-s)
    change shiftL c (A.linear v + D.fastSrc u - a (T-s) • A.J v) =
      A.linear (shiftL c v) + D.fastSrc (shiftL c u) - a (T-s) • A.J (shiftL c v)
    rw [map_sub,map_add,map_smul,linear_shift,fastSrc_shift hi hp,inclusion_eq A,shift_J]

theorem neg_shift (c : Box) (u : Gas) : (shiftL c u)⁻ = shiftL c (u⁻) := by
  apply Lp.ext
  filter_upwards [ae_negPart (shiftL c u),shift_rep c u,shift_rep c (u⁻),
    (origin_preserves c).quasiMeasurePreserving.ae (ae_negPart u)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

theorem N_shift (A : Model q m M D.i D.data r)
    (hi : ∀ y, shift c (D.i y) = D.i (Ue y))
    (hp : ∀ f, D.data (shift c f) = Ue (D.data f))
    (hd : ∀ x : Disk E r, A.θ (Ue x.val) = A.θ x.val)
    (x : Disk E r) (v : Fast D.data) :
    OuterCutoff.N M D.i A.Q A.J A.θ (diskAction Ue x).val (fastShift c Ue hp v).val =
      shiftL c (OuterCutoff.N M D.i A.Q A.J A.θ x.val v.val) := by
  have hix : D.i (Ue x.val) = shiftL c (D.i x.val) := (hi _).symm
  have hρ : OuterCutoff.rho M D.i (Ue x.val) = shiftL c (OuterCutoff.rho M D.i x.val) := by
    unfold OuterCutoff.rho
    rw [← neg_shift,map_add,map_smul,SlowGas.equilibrium_shift A.eq,hix]
  change OuterCutoff.N M D.i A.Q A.J A.θ (Ue x.val) (shiftL c v.val) = _
  unfold OuterCutoff.N
  rw [hd x,hρ,hix,← map_add,quad_shift,inclusion_eq A,shift_J,map_add (shiftL c),map_smul (shiftL c)]

end ExactFluid.FastSolver
end
