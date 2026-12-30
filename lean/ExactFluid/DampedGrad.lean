-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedProjection

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Pass from Grad's original K to K − P in the row estimates. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell}

/-- The K part of Lemma Grad(i), after conjugation by Xweight. Only
the input velocity of the approximants needs compact support. -/
structure Rows (m : Maxwell) where
  k : Row
  meas : Measurable (Function.uncurry k)
  L : ℝ
  pos : 0 < L
  integrable : ∀ v, Integrable (k v)
  row : ∀ v, (∫ w, |k v w|) ≤ L
  approx : ∀ δ > 0, ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∃ h : Row,
    (∀ v w, R < ‖w‖ → h v w = 0) ∧ (∀ v w, |h v w| ≤ B) ∧
    (∀ v, Integrable (fun w => |k v w - h v w|)) ∧ (∀ v, (∫ w, |k v w - h v w|) ≤ δ)
  formula : ∀ (g : Profile), Measurable g → (∃ A, ∀ w, |g w| ≤ A) →
    ∀ᵐ v, 2 * collision m.value (fun w => gaussian m w * g w) v +
      nu m v * (gaussian m v * g v) = gaussian m v * ∫ w, k v w * g w

def Rows.subP (H : Rows m) : Row := fun v w => H.k v w - projectionRow m v w

theorem Rows.meas_subP (H : Rows m) :
    Measurable (Function.uncurry H.subP) := H.meas.sub (projection_meas m)

theorem Rows.int_subP (H : Rows m) (v : Velocity) : Integrable (H.subP v) :=
  (H.integrable v).sub (projection_integrable m v)

theorem Rows.uniform (H : Rows m) :
    ∃ L > (0:ℝ), ∀ v, (∫ w, |H.subP v w|) ≤ L := by
  obtain ⟨C,hC,h⟩ := projection_dom m
  have hp := H.pos
  have hi := vel_int.const_mul C
  have hn : 0 ≤ ∫ v : Velocity, C * (1 / poly 2 v)^2 :=
    integral_nonneg (fun _ => by positivity)
  refine ⟨H.L + _, add_pos_of_pos_of_nonneg hp hn, fun v => ?_⟩
  have hle := integral_mono (H.int_subP v).abs (((H.integrable v).abs).add hi)
    (fun w => (abs_sub _ _).trans (add_le_add_right (h v w) |H.k v w|))
  rw [integral_add' (H.integrable v).abs hi] at hle
  exact hle.trans (add_le_add_left (H.row v) _)

def trim (k : Row) (R B : ℝ) (v w : Velocity) :=
  if R < ‖w‖ ∨ B < |k v w| then 0 else k v w

theorem trim_props {k : Row} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (v w : Velocity) :
    |trim k R B v w| ≤ |k v w| ∧
    |trim k R B v w| ≤ B * (1 + R^2)^2 ∧
    |trim k R B v w| ≤ B * (1 + R^2)^2 * (1/poly 2 w)^2 := by
  unfold trim
  split
  · rw [abs_zero]
    exact ⟨abs_nonneg _, by positivity, by positivity⟩
  rename_i hs
  push Not at hs
  have h : 1 ≤ (1+R^2)^2 := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨le_rfl,hs.2.trans (le_mul_of_one_le_right hB.le h),hs.2.trans ?_⟩
  rw [poly_eq, show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one, one_div, inv_pow,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  gcongr
  exact hs.1

theorem projection_uniform {C : ℝ} (hC : 0 < C)
    (h : ∀ v w, |projectionRow m v w| ≤ C*(1/poly 2 w)^2) (v w : Velocity) :
    |projectionRow m v w| ≤ C := by
  have hh : 1 ≤ poly 2 w := by
    rw [poly_eq, show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hq := poly_pos 2 w
  refine (h v w).trans (mul_le_of_le_one_right hC.le ?_)
  exact pow_le_one₀ (by positivity) (one_div_le_one_div_of_le zero_lt_one hh |>.trans (by simp))

theorem Rows.approx_subP (H : Rows m) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Truncation H.subP δ) := by
  obtain ⟨C,hC,hp⟩ := projection_dom m
  obtain ⟨R,hR,hi,ht⟩ := tail_small (half_pos hδ) hC
  obtain ⟨N,B,hN,hB,k,hk,hk',ik,hkδ⟩ := H.approx (δ/4) (by positivity)
  let R' := max R N
  let B' := 2*(B+C)
  have hR' : 0 < R' := hR.trans_le (le_max_left _ _)
  have hB' : 0 < B' := by unfold B'; positivity
  have hm : Measurable (Function.uncurry (trim H.subP R' B')) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd.norm).union
      (measurableSet_lt measurable_const H.meas_subP.abs)) measurable_const H.meas_subP
  refine ⟨⟨trim H.subP R' B', hm, R', B'*(1+R'^2)^2, hR', by positivity, ?_,
    fun v w => (trim_props hB' hR' v w).1,
    fun v w h => ite_eq_left (Or.inl h),
    fun v w => (trim_props hB' hR' v w).2.1,
    fun v w => (trim_props hB' hR' v w).2.2⟩⟩
  intro v
  have hu (w : Velocity) :
      |H.subP v w - trim H.subP R' B' v w| ≤ 2 * |H.k v w - k v w| + tail C R w := by
    have hn : 0 ≤ tail C R w := by unfold tail; split <;> positivity
    unfold trim
    split
    · rw [sub_zero]
      rename_i hs
      rcases hs with hs|hs
      · rw [hk _ _ ((le_max_right R N).trans_lt hs), sub_zero, tail,
          ite_eq_left ((le_max_left R N).trans_lt hs)]
        exact (abs_sub _ _).trans (add_le_add (by linarith [abs_nonneg (H.k v w)]) (hp v w))
      · have hh := abs_sub (H.k v w) (projectionRow m v w)
        have he := abs_sub_abs_le_abs_sub (H.k v w) (k v w)
        unfold subP at hs ⊢
        unfold B' at hs
        linarith only [hs,hh,he,hk' v w,projection_uniform hC hp v w,hn]
    · rw [sub_self,abs_zero]
      exact add_nonneg (by positivity) hn
  have htrim : Integrable (trim H.subP R' B' v) :=
    (H.int_subP v).abs.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (fun w => (trim_props hB' hR' v w).1))
  have hle := integral_mono ((H.int_subP v).sub htrim).abs (((ik v).const_mul 2).add hi) hu
  rw [integral_add' ((ik v).const_mul 2) hi,integral_const_mul] at hle
  exact hle.trans (by linarith only [hkδ v,ht])

theorem integrable_product {k f : Profile} {A : ℝ} (hi : Integrable k)
    (hk : Measurable k) (hf : Measurable f) (h : ∀ w, |f w| ≤ A) :
    Integrable (fun w => k w * f w) := by
  refine (hi.abs.mul_const A).mono' (hk.mul hf).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (h w) (abs_nonneg _)

theorem measurable_row {k : Row} (h : Measurable (Function.uncurry k)) (v : Velocity) :
    Measurable (k v) := h.comp ((measurable_const (a := v)).prodMk measurable_id)

theorem split_row_integral {k p g : Profile} (hi : Integrable (fun w => k w * g w))
    (hj : Integrable (fun w => p w * g w)) :
    (∫ w, (k w - p w) * g w) = (∫ w, k w * g w) - ∫ w, p w * g w := by
  simp_rw [sub_mul]
  exact integral_sub hi hj

theorem Rows.split_integral (H : Rows m) {g : Profile} {A : ℝ}
    (hg : Measurable g) (hb : ∀ w, |g w| ≤ A) (v : Velocity) :
    (∫ w, H.subP v w * g w) =
      (∫ w, H.k v w * g w) - ∫ w, projectionRow m v w * g w := by
  exact split_row_integral (k := H.k v) (p := projectionRow m v) (g := g)
    (integrable_product (H.integrable v) (measurable_row H.meas v) hg hb)
    (integrable_product (projection_integrable m v) (measurable_row (projection_meas m) v) hg hb)

/-- The actual damped kernel constructed from the undamped row input. -/
def Rows.kernel (H : Rows m) : Kernel m where
  k := H.subP
  meas := H.meas_subP
  L := H.uniform.choose
  pos := H.uniform.choose_spec.1
  integrable := H.int_subP
  row := H.uniform.choose_spec.2
  approx _ hd := H.approx_subP hd
  formula g hg hb := by
    filter_upwards [H.formula g hg hb] with v hv
    obtain ⟨A,h⟩ := hb
    rw [H.split_integral hg h, K₁, projection_formula m hg h, mul_sub]
    linarith only [hv]

end
end ExactFluid.DampedCore
