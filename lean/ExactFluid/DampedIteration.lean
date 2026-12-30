-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedEnergy

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Two gain operators separated by damped transport. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {δ ε a M : ℝ}

theorem Truncation.error (T : Truncation K.k δ) (v : Velocity) :
    Integrable (fun w => |K.k v w - T.cut v w|) := by
  have hm : Measurable (T.cut v) := T.meas.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (T.cut v) :=
    (K.integrable v).abs.mono' hm.aestronglyMeasurable (ae_of_all _ (T.dom v))
  exact ((K.integrable v).sub hi).abs

theorem split_row (k u g : ℝ) :
    |k| * |g| ≤ |k-u| * |g| + |u| * |g| := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [abs_sub_abs_le_abs_sub k u]) (abs_nonneg _)

theorem inner_row (T : Truncation K.k δ) (hε : 0 < ε) (ha : 0 ≤ a)
    {g : Density} (hg : Measurable g) (hM : 0 ≤ M) (hb : ∀ z, |g z| ≤ M)
    (x w : Velocity) (hw : ‖w‖ ≤ T.R) :
    |gainX K g (flow (-a) (x,w))| ≤ δ * M +
      (T.C * Real.exp (2*ε*T.R*a)) * mass ε x g (-a • w) := by
  let y := -a • w
  let F (u : Velocity) := |g (x+y,u)| * (ρ ε (y,u))^2
  have hi : Integrable F := by
    refine (vel_int.const_mul (M * Real.exp (-ε * ‖y‖)^2)).mono' ?_ ?_
    · exact ((hg.comp (measurable_const.prodMk measurable_id)).abs.mul
        (((ρ_meas ε).comp (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable
    filter_upwards with u
    unfold F ρ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)), mul_pow, ← mul_assoc]
    gcongr
    apply hb
  have hy : ‖y‖ ≤ a * T.R := by
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hw ha
  have hfactor : 1 ≤ Real.exp (2*ε*T.R*a) * Real.exp (-ε * ‖y‖)^2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hy hε.le]
  unfold gainX
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((T.error w).mul_const M).add
    (hi.const_mul (T.C * Real.exp (2*ε*T.R*a)))) ?_).trans ?_
  · filter_upwards with u
    change ‖K.k w u * g (x+y,u)‖ ≤ |K.k w u - T.cut w u| * M +
      T.C * Real.exp (2*ε*T.R*a) * F u
    rw [Real.norm_eq_abs, abs_mul]
    apply (split_row _ (T.cut w u) _).trans
    refine add_le_add (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)) ?_
    apply (mul_le_mul_of_nonneg_right (T.weighted w u) (abs_nonneg _)).trans
    have hc := T.pos
    have he := le_mul_of_one_le_right
      (show 0 ≤ T.C * (1 / poly 2 u)^2 * |g (x+y,u)| by positivity) hfactor
    unfold F ρ
    exact he.trans_eq (by dsimp; ring)
  · rw [integral_add' ((T.error w).mul_const M) (hi.const_mul _),
      integral_mul_const, integral_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (T.small w) hM) _

def second (K : Kernel m) (a : ℝ) (g : Density) (z : Point) :=
  ∫ w, K.k z.2 w * (weight (nu m w) a 0 * gainX K g (flow (-a) (z.1,w)))

theorem attenuate (m : Maxwell) (v : Velocity) {s t : ℝ} (h : s ≤ t) :
    weight (nu m v) t s ≤ weight (frequency m).c t s := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg ((frequency m).min_rate v)) (sub_nonneg.mpr h)

theorem second_short (K : Kernel m) (ha : 0 ≤ a) {g : Density}
    (hM : 0 ≤ M) (hb : ∀ z, |g z| ≤ M) (z : Point) :
    |second K a g z| ≤ K.L * (K.L * M) := by
  apply row_bound (K.integrable z.2) (K.row z.2) (mul_nonneg K.pos.le hM)
  intro w
  rw [abs_mul, abs_of_pos (weight_pos _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (weight_le_one ((frequency m).nu_pos _).le ha)).trans (gain_bound K hM hb _)

theorem mass_scale {f : Velocity → ℝ} (ha : 0 < a) :
    (∫ w : Velocity, f (-a • w)) = (a^3)⁻¹ * ∫ y, f y := by
  rw [Measure.integral_comp_smul (volume : Measure Velocity) f (-a),
    show Module.finrank ℝ Velocity = 3 by simp [Velocity], abs_inv, abs_pow,
    abs_neg, abs_of_pos ha, smul_eq_mul]

/-- For positive lag the compact-compact contribution is an average in
space. Its Jacobian is a⁻³. Each discarded row costs δ times one full row. -/
theorem second_long (T : Truncation K.k δ) (hδ : 0 < δ) (hε : 0 < ε) (ha : 0 < a)
    {g : Density} (hg : Measurable g) (hM : 0 ≤ M) (hb : ∀ z, |g z| ≤ M)
    (z : Point) (hi : Integrable (mass ε z.1 g)) :
    |second K a g z| ≤ weight (frequency m).c a 0 *
      (2*δ*K.L*M + T.C^2 * Real.exp (2*ε*T.R*a) * ((a^3)⁻¹ * ∫ y, mass ε z.1 g y)) := by
  let C := T.C^2 * Real.exp (2*ε*T.R*a)
  have i₁ := (T.error z.2).mul_const (K.L * M)
  have i₂ := (K.integrable z.2).abs.mul_const (δ * M)
  have i₃ := (hi.comp_smul (neg_ne_zero.mpr ha.ne')).const_mul C
  unfold second
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((i₁.add i₂).add i₃).const_mul (weight (frequency m).c a 0)) ?_).trans ?_
  · filter_upwards with w
    let d := gainX K g (flow (-a) (z.1,w))
    change ‖K.k z.2 w * (weight (nu m w) a 0 * d)‖ ≤ weight (frequency m).c a 0 *
      (|K.k z.2 w - T.cut z.2 w| * (K.L * M) + |K.k z.2 w| * (δ*M) +
        C * mass ε z.1 g (-a • w))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (weight_pos _ _ _), mul_left_comm,
      add_assoc]
    refine mul_le_mul (attenuate m w ha.le) ?_
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (weight_pos _ _ _).le
    apply (split_row _ (T.cut z.2 w) _).trans
    refine add_le_add (mul_le_mul_of_nonneg_left (gain_bound K hM hb _) (abs_nonneg _)) ?_
    have hc := T.pos
    have hm := mass_nonneg ε z.1 g (-a • w)
    by_cases hw : ‖w‖ ≤ T.R
    · refine (mul_le_mul_of_nonneg_left
        (inner_row T hε ha.le hg hM hb z.1 w hw) (abs_nonneg _)).trans ?_
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right (T.dom _ _) (by positivity)) ?_
      exact (mul_le_mul_of_nonneg_right (T.bound _ _)
        (show 0 ≤ T.C * Real.exp (2*ε*T.R*a) * mass ε z.1 g (-a • w)
          from mul_nonneg (by positivity) hm)).trans_eq (by unfold C; ring)
    · rw [T.support _ _ (lt_of_not_ge hw), abs_zero, zero_mul]
      exact add_nonneg (by positivity) (mul_nonneg (by unfold C; positivity) hm)
  · rw [integral_const_mul, integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂,
      integral_mul_const, integral_mul_const, integral_const_mul, mass_scale ha]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
    apply add_le_add_left
    have hl := K.pos
    exact (add_le_add (mul_le_mul_of_nonneg_right (T.small z.2) (by positivity : 0 ≤ K.L*M))
      (mul_le_mul_of_nonneg_right (K.row z.2) (by positivity : 0 ≤ δ*M))).trans_eq (by ring)

variable {b σ s r : ℝ}

/-- The residual exponential after paying for the moving spatial center. -/
theorem pay_weight (hgap : σ + b + M ≤ a) (hrs : r ≤ s) :
    Real.exp (σ*s) * weight a s r * Real.exp (M*(s-r)) ≤
      weight b s r * Real.exp (σ*r) := by
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hgap (sub_nonneg.mpr hrs)]

theorem pay (hgap : σ + b ≤ a) (hrs : r ≤ s) :
    Real.exp (σ*s) * weight a s r ≤ weight b s r * Real.exp (σ*r) := by
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    pay_weight (M := 0) (show σ + b + 0 ≤ a by simpa) hrs

theorem unboost {u : ℝ} (h : Real.exp (σ*r) * u ≤ M) :
    u ≤ Real.exp (-σ*r) * M := by
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)]
  exact h

theorem boosted_short (K : Kernel m) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrs : r ≤ s) (hshort : s-r < Λ⁻¹) (hs : σ ≤ Λ)
    {g : Density} (hM : 0 ≤ M) (h : ∀ z, Real.exp (σ*r) * |g z| ≤ M) (z : Point) :
    Real.exp (σ*s) * |second K (s-r) g z| ≤
      weight Λ s r * (Real.exp 2 * K.L^2 * M) := by
  have he : Real.exp (σ*s) * Real.exp (-σ*r) ≤ weight Λ s r * Real.exp 2 := by
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hl : (s-r)*Λ < 1 := (lt_div_iff₀ hΛ).mp (by rwa [one_div])
    linarith only [hl, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hrs)]
  have h₂ := second_short K (sub_nonneg.mpr hrs)
    (show 0 ≤ Real.exp (-σ*r) * M by positivity) (fun p => unboost (h p)) z
  apply (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ K.L^2*M by positivity)]

theorem boosted_long (T : Truncation K.k δ) {Λ l B A : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hΛ : 0 < Λ)
    (hgap : σ + b + 2*ε*T.R ≤ (frequency m).c) (hl : σ ≤ l)
    (hr : 0 ≤ r) (hlarge : Λ⁻¹ ≤ s-r)
    {g : Density} (hg : Measurable g) (hM : 0 ≤ M) (h : ∀ z, Real.exp (σ*r) * |g z| ≤ M)
    (z : Point) (hi : Integrable (mass ε z.1 g)) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hy : (∫ y, mass ε z.1 g y) ≤ B*A*Real.exp (-l*r)) :
    Real.exp (σ*s) * |second K (s-r) g z| ≤ weight b s r *
      (2*δ*K.L*M + (T.C^2 * Λ^3 * B)*A) := by
  have ha : 0 < s-r := (inv_pos.mpr hΛ).trans_le hlarge
  have hrs := (sub_pos.mp ha).le
  have hR := T.radius
  have he := pay_weight hgap hrs
  have he' := pay (b := b) (σ := σ) (a := (frequency m).c)
    (by linarith only [hgap, show 0 < 2*ε*T.R by positivity]) hrs
  have h₂ := second_long T hδ hε ha hg (show 0 ≤ Real.exp (-σ*r) * M by positivity)
    (fun p => unboost (h p)) z hi
  rw [show weight (frequency m).c (s-r) 0 = weight (frequency m).c s r by simp [weight]] at h₂
  have h₃ : ((s-r)^3)⁻¹ * (∫ y, mass ε z.1 g y) ≤ Λ^3 * (B*A*Real.exp (-σ*r)) := by
    have hi' : ((s-r)^3)⁻¹ ≤ Λ^3 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_comm₀ ha hΛ).mpr hlarge) _
    apply mul_le_mul hi' _ (integral_nonneg (mass_nonneg _ _ _)) (by positivity)
    exact hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hl) hr)) (by positivity))
  apply (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans
  rw [← mul_assoc, mul_add, mul_add (weight b s r)]
  have hc : Real.exp (σ*r) * Real.exp (-σ*r) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  apply add_le_add
  · have hL := K.pos
    have hx := mul_le_mul_of_nonneg_right he'
      (show 0 ≤ 2*δ*K.L*(Real.exp (-σ*r)*M) by positivity)
    exact hx.trans_eq (by
      calc
        _ = weight b s r * (2*δ*K.L*M) * (Real.exp (σ*r)*Real.exp (-σ*r)) := by ring
        _ = _ := by rw [hc, mul_one])
  · have hp := weight_pos (frequency m).c s r
    have hx := mul_le_mul_of_nonneg_left h₃ (show 0 ≤
      Real.exp (σ*s)*weight (frequency m).c s r*(T.C^2*Real.exp (2*ε*T.R*(s-r))) by positivity)
    rw [← mul_assoc]
    apply hx.trans
    have hw := mul_le_mul_of_nonneg_right he
      (show 0 ≤ T.C^2 * (Λ^3 * (B*A*Real.exp (-σ*r))) by positivity)
    calc
      _ = _ := (show _ = Real.exp (σ*s) * weight (frequency m).c s r *
        Real.exp (2*ε*T.R*(s-r)) * (T.C^2 * (Λ^3 * (B*A*Real.exp (-σ*r)))) by ring)
      _ ≤ _ := hw
      _ = weight b s r * (T.C^2 * Λ^3 * B * A) * (Real.exp (σ*r)*Real.exp (-σ*r)) := by ring
      _ = _ := by rw [hc, mul_one]

end
end ExactFluid.DampedCore
