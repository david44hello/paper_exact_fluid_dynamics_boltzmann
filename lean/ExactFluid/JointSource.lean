-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositivePicard
public import ExactFluid.SplitProjection

@[expose] public section
noncomputable section
namespace ExactFluid.PositiveFlow.Model

/-! # Measurability of the projected forcing
Use joint phase-space representatives before
projection, and strong measurability in the slow coordinates. -/

open MeasureTheory Set ExactFluid.Graph ExactFluid.Manifold

variable {q : ℝ} {m : Maxwell}

section Projection
open SplitProjection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Flow E} {ι : Type*} [Fintype ι]
  {D : SplitProjection.Split q m L} {e : Module.Basis ι ℝ E} {C : ℝ}

/-- Integrate the joint representative separately in each dual coordinate. -/
theorem source_meas (R : Representation D e C) (T : ℝ) (H : ℝ → Gas)
    (hH : Joint 0 T H) :
    StronglyMeasurable ((Icc 0 T).indicator (fun t => D.src (H t))) := by
  obtain ⟨f, hf, he⟩ := hH
  let g := fun t => ∑ j, (∫ z, (f t z * starWeight q m z) * psi L.P e j m z) • e j
  have hw : Measurable (starWeight q m) :=
    ((MemoryPDE.measurable_nu m).comp measurable_snd).div
      ((MemoryPDE.measurable_poly q).comp measurable_snd)
  have hg : StronglyMeasurable g := by
    unfold g
    apply Finset.stronglyMeasurable_fun_sum
    intro j _
    have hp : Measurable (psi L.P e j m) := by
      unfold psi
      exact (Lp.stronglyMeasurable _).measurable.div
        (show Measurable (rootM m) by unfold rootM; fun_prop)
    exact (MemoryPDE.integral_meas
      (f := fun t z => (f t z * starWeight q m z) * psi L.P e j m z)
      ((hf.mul (hw.comp measurable_snd)).mul (hp.comp measurable_snd))).stronglyMeasurable.smul
        stronglyMeasurable_const
  have eq : EqOn (fun t => D.src (H t)) g (Icc 0 T) := by
    intro t ht
    dsimp only [g]
    rw [R.formula]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [he t ht] with z hz
    rw [hz]
  rw [Set.indicator_congr eq]
  exact hg.indicator measurableSet_Icc

end Projection

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {r : Rates}
  {T : ℝ} {u n : ℝ → Gas} {k : ℝ → ℝ}

private theorem window_meas {F : Type*} [NormedAddCommGroup F] {v : ℝ → F}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T)) :
    StronglyMeasurable ((Icc 0 T).indicator v) := by
  let w := IccExtend hT ((Icc 0 T).domRestrict v)
  have hw : Continuous w := (continuousOn_iff_continuous_domRestrict.mp hv).Icc_extend'
  have eq : EqOn v w (Icc 0 T) :=
    fun _ ht => (IccExtend_of_mem hT ((Icc 0 T).domRestrict v) ht).symm
  rw [Set.indicator_congr eq]
  exact hw.stronglyMeasurable.indicator measurableSet_Icc

private theorem joint_lift (hT : 0 ≤ T) {x : ℝ → E} (hx : ContinuousOn x (Icc 0 T))
    (i : E →L[ℝ] Gas) : Joint 0 T (fun t => i (x t)) := by
  apply (Joint.strong (window_meas hT (i.continuous.comp_continuousOn hx))).congr
  intro t ht
  exact Set.indicator_of_mem ht _

private theorem joint_scale (hT : 0 ≤ T) (hk : ContinuousOn k (Icc 0 T))
    (hu : Joint 0 T u) : Joint 0 T (fun t => k t • u t) := by
  apply (Joint.smul (window_meas hT hk).measurable hu).congr
  intro t ht
  dsimp only
  rw [Set.indicator_of_mem ht]

private theorem projected_meas {x y : ℝ → E} (hT : 0 ≤ T)
    (hk : ContinuousOn k (Icc 0 T)) (hx : ContinuousOn x (Icc 0 T))
    (hy : StronglyMeasurable ((Icc 0 T).indicator y)) :
    StronglyMeasurable ((Icc 0 T).indicator (fun t => k t • x t + y t)) := by
  have he : (Icc 0 T).indicator (fun t => k t • x t + y t) =
      (Icc 0 T).indicator (fun t => k t • x t) + (Icc 0 T).indicator y := by
    funext t
    by_cases ht : t ∈ Icc 0 T <;> simp [ht]
  rw [he]
  exact (window_meas hT (hk.smul hx)).add hy

-- Polarization only requires the sum of the two mixed collision terms.
private theorem joint_linear (A : Model q m M i P r) (hu : Joint 0 T u) :
    Joint 0 T (fun t => A.linear (u t)) := by
  have hM : Joint 0 T (fun _ => M) := Joint.strong stronglyMeasurable_const
  apply ((Joint.quad A (hM.add hu)).sub (Joint.quad A hu)).congr
  intro t _
  dsimp only
  rw [linear, map_add A.Q]
  change A.Q M (M + u t) + A.Q (u t) (M + u t) - A.Q (u t) (u t) = _
  rw [map_add, map_add, A.equilibrium_zero, zero_add, ← add_assoc, add_sub_cancel_right]

private theorem joint_driven (A : Model q m M i P r) (hT : 0 ≤ T)
    (hk : ContinuousOn k (Icc 0 T)) (hx : ContinuousOn (slow M P u) (Icc 0 T))
    (hu : Transport q m 0 T u (A.drive u k n)) : Joint 0 T n := by
  have hf : Joint 0 T (fun t => u t - M) := hu.joint.sub (Joint.strong stronglyMeasurable_const)
  have hd : Joint 0 T (A.drive u k n) := by
    obtain ⟨_, j, _, hj, _, he, _⟩ := hu
    exact Joint.of_rhs (q := q) (m := m) hj (fun t ht => (he t ht).mono fun _ h => h.symm)
  have hi := Joint.smul (measurable_const (a := (2 : ℝ))) (joint_lift hT hx i)
  have hc := joint_scale hT hk (Joint.incl A (hi.sub hf))
  apply ((hd.sub hc).sub (joint_linear A hf)).congr
  intro t _
  dsimp only
  rw [drive, driven, slow, add_sub_cancel_right, add_sub_cancel_left]

private theorem joint_noise (A : Model q m M i P r) (hT : 0 ≤ T)
    (hx : ContinuousOn (slow M P u) (Icc 0 T))
    (hu : Joint 0 T (fun t => u t - i (slow M P u t))) :
    Joint 0 T (A.noise u) := by
  have hi := joint_lift hT hx i
  have hM : Joint 0 T (fun _ => M) := Joint.strong stronglyMeasurable_const
  have hf : Joint 0 T (fun t => u t - M) := by
    apply ((hu.add hi).sub hM).congr
    intro t _
    dsimp only
    rw [sub_add_cancel]
  have hθ : Continuous A.θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K, r.Knn⟩) A.lip).continuous
  have hρ := (hM.add (Joint.smul (measurable_const (a := (2 : ℝ))) hi)).neg
  exact (Joint.quad A hf).add
    (joint_scale hT (hθ.comp_continuousOn hx) (Joint.incl A hρ))

/-- Recover the free source from the driven transport equation. -/
theorem driven_meas (A : Model q m M i P r) (πs : Gas →L[ℝ] E)
    (hm : ∀ (T : ℝ) (H : ℝ → Gas), Joint 0 T H →
      StronglyMeasurable ((Icc 0 T).indicator (fun t => πs (H t))))
    (hT : 0 ≤ T) (hk : ContinuousOn k (Icc 0 T))
    (hx : ContinuousOn (slow M P u) (Icc 0 T))
    (hu : Transport q m 0 T u (A.drive u k n)) :
    StronglyMeasurable ((Icc 0 T).indicator
      (fun t => k t • slow M P u t + πs (n t))) :=
  projected_meas hT hk hx (hm T n (joint_driven A hT hk hx hu))

/-- The fast path and the continuous slow path determine the nonlinear source. -/
theorem noise_meas (A : Model q m M i P r) (πs : Gas →L[ℝ] E)
    (hm : ∀ (T : ℝ) (H : ℝ → Gas), Joint 0 T H →
      StronglyMeasurable ((Icc 0 T).indicator (fun t => πs (H t))))
    (hT : 0 ≤ T) (hk : ContinuousOn k (Icc 0 T))
    (hx : ContinuousOn (slow M P u) (Icc 0 T))
    (hu : Joint 0 T (fun t => u t - i (slow M P u t))) :
    StronglyMeasurable ((Icc 0 T).indicator
      (fun t => k t • slow M P u t + πs (A.noise u t))) :=
  projected_meas hT hk hx (hm T (A.noise u) (joint_noise A hT hx hu))

end ExactFluid.PositiveFlow.Model
end
