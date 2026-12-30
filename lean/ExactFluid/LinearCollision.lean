-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSeries
public import ExactFluid.MemoryPDE
public import ExactFluid.SlowGas

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

/-! # The linear equation with a source (Lemma 2.2)
Version 1.00. Time is elapsed time from the left endpoint. Densities below
are unweighted representatives, with a separate null set at each time.
-/

variable {q V a b T β η : ℝ} {m : Maxwell}

def K (m : Maxwell) (g : Velocity → ℝ) (v : Velocity) :=
  2 * collision m.value g v + nu m v * g v

/-- The tail estimate for the actual signed operator, without subtracting P. -/
theorem high (R : R1 q) (G : GainLarge q m) {g : Velocity → ℝ}
    (ha : 0 ≤ a) (hg : Weighted q a g) :
    ∀ᵐ v, G.V < ‖v‖ → |K m g v| * poly q v ≤ (1 - 2 * G.η) * nu m v * a := by
  obtain ⟨_, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  have hp : Weighted q a (fun w => |g w|) := by
    refine ⟨hg.1.abs, ?_⟩
    simpa only [abs_abs] using hg.2
  filter_upwards [G.high ha hp (fun _ => abs_nonneg _), R.bound hm hp] with v hv hb hV
  have he : K m g v = 2 * gain m.value g v - m.value v * collisionRate g v := by
    unfold K collision nu
    ring
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (poly_pos q v).le)
    (hv hV)
  rw [abs_mul, abs_mul, abs_of_pos (m.value_pos _), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (gain_abs hb.1) (by norm_num))
    (mul_le_mul_of_nonneg_left (loss_abs (hp.loss R.exponent v)) (m.value_pos _).le)

/-- One cutoff works for all the time windows and damping coefficients. -/
theorem low (R : R1 q) (m : Maxwell) (V : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {g : Velocity → ℝ} {a}, 0 ≤ a → Weighted q a g →
      ∀ᵐ v, ‖v‖ ≤ V → |K m g v| * poly q v ≤ D * a := by
  obtain ⟨P, hp, hP⟩ := projection_control R.exponent m
  obtain ⟨D, hd, hD⟩ := K₁_compact R m V
  refine ⟨D + P, add_nonneg hd hp, ?_⟩
  intro g a ha hg
  filter_upwards [hD ha hg, hP ha hg] with v hv hw hV
  have he : K m g v = K₁ m g v + localP m g v := by unfold K K₁; ring
  rw [he, add_mul]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos _ _).le).trans ?_
  rw [add_mul]
  exact add_le_add (hv hV) hw


theorem K_eq (m : Maxwell) (g : Velocity → ℝ) (v : Velocity) :
    K m g v = 2 * gain m.value g v - m.value v * collisionRate g v := by
  unfold K collision nu
  ring

theorem K_congr (R : R1 q) {g h : Velocity → ℝ}
    (hg : Measurable g) (hh : Weighted q a h) (he : g =ᵐ[volume] h) :
    K m g =ᵐ[volume] K m h := by
  obtain ⟨_, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  filter_upwards [he, R.congr_left hg hh hm he] with v hv hw
  rw [K, K, collision_symm _ g, collision_symm _ h, hv, hw]

theorem K_sub (R : R1 q) {g h : Velocity → ℝ}
    (hg : Weighted q a g) (hh : Weighted q b h) :
    K m (g - h) =ᵐ[volume] K m g - K m h := by
  obtain ⟨_, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  have hd : Weighted q (a+b) (g-h) := by
    refine ⟨hg.1.sub hh.1, ?_⟩
    filter_upwards [hg.2, hh.2] with v hv hw
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (poly_pos q v).le).trans ?_
    rw [add_mul]
    exact add_le_add hv hw
  filter_upwards [R.bound hd hm, R.bound hh hm] with v hv hw
  have e := collision_add_left hv.1 hw.1
  rw [sub_add_cancel] at e
  simp only [Pi.sub_apply, K]
  rw [collision_symm _ (g-h), collision_symm _ g, collision_symm _ h, e]
  ring

private theorem K_limit_all (R : R1 q) (ha : 0 ≤ a)
    {f : ℕ → Velocity → ℝ} {g : Velocity → ℝ} (hf : ∀ n, Measurable (f n))
    (hb : ∀ n w, |f n w| * poly q w ≤ a)
    (he : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    ∀ᵐ v, Tendsto (fun n => K m (f n) v) atTop (𝓝 (K m g v)) := by
  let : SFinite uniformSphere := sphere_sfinite
  let d := fun w => a / poly q w
  have hd : Weighted q a d := by
    refine ⟨by unfold d; fun_prop, ae_of_all _ fun w => ?_⟩
    rw [abs_of_nonneg (div_nonneg ha (poly_pos _ _).le), div_mul_cancel₀ _ (poly_pos q w).ne']
  have hb' (n w) : |f n w| ≤ d w := (le_div_iff₀ (poly_pos _ _)).mpr (hb n w)
  obtain ⟨_, hm⟩ := maxwell_weighted m (q := q) (by linarith [R.exponent])
  filter_upwards [R.bound hm hd] with v hv
  have hl : Tendsto (fun n => collisionRate (f n) v) atTop (𝓝 (collisionRate g v)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ (hd.loss R.exponent v) ?_ ?_
    · intro n
      exact (show Measurable (fun w => ‖v-w‖ * f n w) by fun_prop).aestronglyMeasurable
    · intro n
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
      exact mul_le_mul_of_nonneg_left (hb' n w) (norm_nonneg _)
    · filter_upwards with w
      exact tendsto_const_nhds.mul (he w)
  have dom (n w σ) : ‖kernel m.value (f n) v w σ‖ ≤ kernel m.value d v w σ := by
    simp only [kernel, Real.norm_eq_abs, abs_mul, abs_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (m.value_pos _), abs_of_pos (m.value_pos _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb' _ _) (m.value_pos _).le)
      (mul_le_mul_of_nonneg_right (hb' _ _) (m.value_pos _).le)
  have hg : Tendsto (fun n => ∫ w, angular m.value (f n) v w) atTop
      (𝓝 (∫ w, angular m.value g v w)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hv.1.outer ?_ ?_
    · intro n
      apply Measurable.aestronglyMeasurable
      apply integral_meas
      unfold Function.uncurry kernel
      fun_prop
    · intro n
      filter_upwards [hv.1.inner] with w hw
      exact norm_integral_le_of_norm_le hw (ae_of_all _ (dom n w))
    · filter_upwards [hv.1.inner] with w hw
      refine tendsto_integral_of_dominated_convergence _ ?_ hw ?_ ?_
      · intro n
        apply Measurable.aestronglyMeasurable
        unfold kernel
        fun_prop
      · exact fun n => ae_of_all _ (dom n w)
      · filter_upwards with σ
        exact tendsto_const_nhds.mul ((tendsto_const_nhds.mul (he _)).add
          ((he _).mul tendsto_const_nhds))
  simp only [K_eq]
  exact (tendsto_const_nhds.mul (tendsto_const_nhds.mul hg)).sub (tendsto_const_nhds.mul hl)

/-- Modify on one common null set before using dominated convergence in the
two collision integrals. R1 justifies removal of this modification. -/
theorem K_limit (R : R1 q) (ha : 0 ≤ a)
    {f : ℕ → Velocity → ℝ} {g : Velocity → ℝ} (hf : ∀ n, Weighted q a (f n))
    (hg : Weighted q a g) (he : ∀ᵐ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    ∀ᵐ v, Tendsto (fun n => K m (f n) v) atTop (𝓝 (K m g v)) := by
  let S := {w | Tendsto (fun n => f n w) atTop (𝓝 (g w))} ∩
    ⋂ n, {w | |f n w| * poly q w ≤ a}
  have hs : MeasurableSet S :=
    (measurableSet_tendsto_fun (fun n => (hf n).1) hg.1).inter
      (MeasurableSet.iInter fun n => measurableSet_le
        ((hf n).1.abs.mul (measurable_poly q)) measurable_const)
  have hs' : ∀ᵐ w, w ∈ S := by
    filter_upwards [he, ae_all_iff.mpr fun n => (hf n).2] with w hw hb
    exact ⟨hw, mem_iInter.mpr hb⟩
  have co {u : Velocity → ℝ} (hu : Weighted q a u) :
      K m (S.indicator u) =ᵐ[volume] K m u :=
    K_congr R (hu.1.indicator hs) hu (hs'.mono fun _ hw => indicator_of_mem hw _)
  have lim := K_limit_all (m := m) (g := S.indicator g) R ha
    (fun n => (hf n).1.indicator hs) (by
      intro n w
      by_cases hw : w ∈ S
      · rw [indicator_of_mem hw]
        exact mem_iInter.mp hw.2 n
      · simpa [indicator_of_notMem hw] using ha)
    (by
      intro w
      by_cases hw : w ∈ S
      · simp only [indicator_of_mem hw]
        exact hw.1
      · simp [indicator_of_notMem hw])
  filter_upwards [lim, co hg, ae_all_iff.mpr fun n => co (hf n)] with v hv hw hn
  simpa only [hw, hn] using hv

end ExactFluid.LinearSource
end
