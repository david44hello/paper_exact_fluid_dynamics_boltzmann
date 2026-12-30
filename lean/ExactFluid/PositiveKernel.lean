-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveContinuation

@[expose] public section

noncomputable section
namespace ExactFluid.PositiveFlow

open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold
open scoped NNReal ENNReal RealInnerProductSpace
open SlowGas (flow Rep flow_preserves)

variable {q a b c s t : ℝ} {m : Maxwell} {M : Gas}
variable {u v w H K : ℝ → Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {r : Rates} {R d τ T : ℝ}
variable {L : Dynamics r P Gas}

namespace Model
variable {A : Model q m M i P r}

/-! ## Constant damping auxiliary to the frozen-loss step
Moving a pointwise upper bound for the loss to
the left allows a second positive iteration for the linear solve. -/

theorem gas_le (x : Gas) : ∀ᵐ z : Phase, ‖x z‖ ≤ ‖x‖ := by
  rw [Lp.norm_def, toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top (Lp.memLp x)

theorem rate_congr {f g : Phase → ℝ} (he : f =ᵐ[volume] g) :
    ∀ᵐ z : Phase, collisionRate (fun w => f (z.1,w)) z.2 =
      collisionRate (fun w => g (z.1,w)) z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod he)] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with w hw using congrArg (‖z.2-w‖ * ·) hw

theorem loss (A : Model q m M i P r) (g y : Gas) :
    ∀ᵐ z : Phase, A.D g y z =
      (collisionRate (fun w => density q g (z.1,w)) z.2 / MemoryPDE.nu m z.2) * y z := by
  filter_upwards [A.lossLaw g y] with z hz
  unfold rhs density at hz
  unfold density
  have hn := ((MemoryPDE.frequency m).nu_pos z.2).ne'
  have hp := (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne'
  field_simp [hp,hn] at hz ⊢
  linarith only [hz]

theorem loss_M (A : Model q m M i P r) (y : Gas) : A.D M y = y := by
  apply Lp.ext
  have he : density q M =ᵐ[volume] fun z => m.value z.2 := A.eq
  filter_upwards [A.loss M y, rate_congr he] with z hz hm
  rw [hz, hm]
  change MemoryPDE.nu m z.2 / MemoryPDE.nu m z.2 * y z = _
  rw [div_self ((MemoryPDE.frequency m).nu_pos _).ne', one_mul]

theorem rate_bound (A : Model q m M i P r) (g : Gas) :
    ∀ᵐ z : Phase, collisionRate (fun w => density q g (z.1,w)) z.2 /
      MemoryPDE.nu m z.2 ≤ ‖A.D‖ * ‖g‖ := by
  have h : MemLp (fun _ : Phase => (1:ℝ)) ∞ volume :=
    memLp_top_of_bound measurable_const.aestronglyMeasurable 1 (by simp)
  let y := h.toLp _
  have he : ∀ᵐ z, y z = 1 := h.coeFn_toLp
  have hy : ‖y‖ ≤ 1 := by
    apply Lp.norm_le_of_ae_bound_top zero_le_one
    filter_upwards [he] with z hz
    simp [hz]
  filter_upwards [A.loss g y, he, gas_le (A.D g y)] with z hz hw hb
  rw [hw,mul_one] at hz
  rw [← hz]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
    (hb.trans ((A.D.le_opNorm₂ g y).trans (mul_le_of_le_one_right (by positivity) hy))))

theorem rhs_nn {x : Gas} :
    (0 ≤ x) ↔ ∀ᵐ z : Phase, 0 ≤ rhs q m x z := by
  rw [← Lp.coeFn_nonneg]
  apply eventually_congr
  filter_upwards with z
  unfold rhs density
  rw [mul_nonneg_iff_of_pos_left ((MemoryPDE.frequency m).nu_pos _),
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _), zero_mul]
  rfl

theorem gain_nn (A : Model q m M i P r) {x : Gas} (hx : 0 ≤ x) :
    0 ≤ A.Q x x + A.D x x := by
  let f := fun z : Phase => max (density q x z) 0
  have he : f =ᵐ[volume] density q x := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr hx] with z hz
    exact max_eq_left (div_nonneg hz (Real.rpow_pos_of_pos (bracket_pos _) _).le)
  have hf : Measurable f := (SlowGas.measurable_density q x).max measurable_const
  apply (rhs_nn (q := q) (m := m)).mpr
  filter_upwards [A.collisionLaw x f hf he, A.lossLaw x x, rate_congr he, he,
    SlowGas.density_add q (A.Q x x) (A.D x x)] with z hq hd hr hz hsum
  have hg : 0 ≤ gain (fun w => f (z.1,w)) (fun w => f (z.1,w)) z.2 := by
    unfold gain
    have hnf (p : Phase) : 0 ≤ f p := le_max_right _ _
    refine mul_nonneg (by norm_num) (integral_nonneg fun w => integral_nonneg fun σ => ?_)
    exact mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (hnf _) (hnf _))
      (mul_nonneg (hnf _) (hnf _)))
  unfold rhs at *
  rw [hsum,mul_add,hq,hd,collision,hr,hz]
  linarith only [hg]

theorem J_nn (A : Model q m M i P r) {x : Gas} (hx : 0 ≤ x) : 0 ≤ A.J x := by
  apply (rhs_nn (q := q) (m := m)).mpr
  filter_upwards [A.incl x, (Lp.coeFn_nonneg _).mpr hx] with z hz hw
  rw [hz]
  exact div_nonneg hw (Real.rpow_pos_of_pos (bracket_pos _) _).le

variable (A)

def damp (R : ℝ) (y : Gas) := (1 + ‖A.D‖ * R) • y + A.κ • A.J y

def feed (R : ℝ) (k y : Gas) := A.frozen k y + A.damp R y

theorem gas_smul_nn {c : ℝ} {x : Gas} (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 ≤ c • x := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx, Lp.coeFn_smul c x] with z hz hs
  rw [hs]
  exact mul_nonneg hc hz

theorem feed_nn {k y : Gas} (hk : ‖k-M‖ ≤ R) (hk₀ : 0 ≤ k) (hy : 0 ≤ y) :
    0 ≤ A.feed R k y := by
  let x := P (k-M)
  have h₁ : 0 ≤ (‖A.D‖ * R) • y - A.D (k-M) y := by
    apply sub_nonneg.mpr
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [A.loss (k-M) y, A.rate_bound (k-M), (Lp.coeFn_nonneg _).mpr hy,
      Lp.coeFn_smul (‖A.D‖ * R) y] with z hz hb hw hs
    rw [hz, hs]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hk (norm_nonneg A.D))) hw
  have h₂ := gas_smul_nn (A.range x).1 (A.J_nn (posPart_nonneg (M + (2:ℝ) • i x)))
  have h₃ := gas_smul_nn (sub_nonneg.mpr (A.range x).2) (A.J_nn hy)
  have he : A.feed R k y =
      A.Q k k + A.D k k + ((‖A.D‖ * R) • y - A.D (k-M) y) +
      A.θ x • A.J (target M i x) + (A.κ-A.θ x) • A.J y := by
    have hd : A.D (k-M) y = A.D k y - y := by rw [map_sub, ← A.loss_M y]; simp [A.loss_M]
    unfold feed frozen damp x
    rw [map_sub (A.D k), map_sub A.J, smul_sub, add_smul, one_smul, hd, sub_smul]
    abel
  rw [he]
  exact add_nonneg (add_nonneg (add_nonneg (A.gain_nn hk₀) h₁) h₂) h₃

/-- Only the tail of K needs to be small. A bounded part is paid for
with a factor equal to the length of the time interval. -/
structure Kernel where
  tail : ℝ
  core : ℝ
  nn : 0 ≤ tail
  lt : tail < 1
  nonneg : 0 ≤ core
  split : ∀ f : Gas, ∃ g : Gas, ‖g‖ ≤ core * ‖f‖ ∧
    ‖A.linear f + f - A.J g‖ ≤ tail * ‖f‖

def gainLip (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) := 2 * ‖i‖ * ‖P‖

theorem gain_lip (x y : Gas) :
    ‖target M i (P (x-M)) - target M i (P (y-M))‖ ≤ gainLip i P * ‖x-y‖ := by
  have h := (lipschitzWith_posPart (α := Gas)).dist_le_mul
    (M + (2:ℝ) • i (P (x-M))) (M + (2:ℝ) • i (P (y-M)))
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub, ← smul_sub,
    ← map_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    at h
  refine h.trans ?_
  unfold gainLip
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((i.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg i))) (by norm_num)

include A in
theorem gain_le {x : Gas} (hx : ‖x-M‖ ≤ R) :
    ‖target M i (P (x-M)) - M‖ ≤ gainLip i P * R := by
  have h := gain_lip (M := M) (i := i) (P := P) x M
  have ht : target M i (P (M-M)) = M := by
    simp [target, posPart_eq_self.mpr (equilibrium_nonneg A.eq)]
  rw [ht] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx (by unfold gainLip; positivity))


def error (R : ℝ) (k l y z : Gas) :=
  A.Q (k-M) (k-l) + A.Q (k-l) (l-M) +
    A.D (k-M) ((k-l) - (y-z)) + A.D (k-l) (l-z) + (‖A.D‖ * R) • (y-z)

def correction (k l y z : Gas) :=
  let a := A.θ (P (k-M))
  let b := A.θ (P (l-M))
  let G := fun f => target M i (P (f-M))
  a • (G k-G l) + (a-b) • (G l-z) + (A.κ-a) • (y-z)

theorem sub_apply (B : SlowGas.Quadratic) (x y z : Gas) :
    B (x-y) z = B x z - B y z := by rw [map_sub]; rfl

theorem feed_sub (R : ℝ) (k l y z : Gas) :
    A.feed R k y - A.feed R l z = A.linear (k-l) + (k-l) +
      A.error R k l y z + A.J (A.correction k l y z) := by
  unfold feed frozen damp linear error correction
  simp only [map_add A.J, map_smul A.J, map_sub A.J, sub_apply, map_sub (A.Q _),
    map_sub (A.D _), A.loss_M, smul_sub, add_smul, one_smul, sub_smul]
  abel

def high (R : ℝ) := 2 * ‖A.Q‖ * R + 5 * ‖A.D‖ * R

def low (R : ℝ) :=
  A.κ * gainLip i P + r.K * ‖P‖ * ((gainLip i P + 1) * R) + A.κ

variable {k l y z : Gas} {e : ℝ}

theorem error_le (hk : ‖k-M‖ ≤ R) (hl : ‖l-M‖ ≤ R) (hz : ‖z-M‖ ≤ R)
    (hd : ‖k-l‖ ≤ e) (he : ‖y-z‖ ≤ e) :
    ‖A.error R k l y z‖ ≤ A.high R * e := by
  have hR := (norm_nonneg _).trans hk
  have he₀ := (norm_nonneg _).trans he
  have h₁ : ‖k-l-(y-z)‖ ≤ e+e := (norm_sub_le _ _).trans (add_le_add hd he)
  have h₂ : ‖l-z‖ ≤ R+R := by
    rw [← sub_sub_sub_cancel_right l z M]
    exact (norm_sub_le _ _).trans (add_le_add hl hz)
  have bil (B : SlowGas.Quadratic) {x w : Gas} {c d : ℝ}
      (hx : ‖x‖ ≤ c) (hw : ‖w‖ ≤ d) : ‖B x w‖ ≤ ‖B‖ * c * d :=
    (B.le_opNorm₂ _ _).trans (by have := (norm_nonneg _).trans hx; gcongr)
  have hs : ‖(‖A.D‖ * R) • (y-z)‖ ≤ ‖A.D‖ * R * e := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖A.D‖ * R)]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (bil A.Q hk hd) (bil A.Q hd hl))) (bil A.D hk h₁))) (bil A.D hd h₂))) hs).trans ?_)
  unfold high
  exact le_of_eq (by ring)

theorem correction_le (hl : ‖l-M‖ ≤ R) (hz : ‖z-M‖ ≤ R)
    (hd : ‖k-l‖ ≤ e) (he : ‖y-z‖ ≤ e) :
    ‖A.correction k l y z‖ ≤ A.low R * e := by
  let a := A.θ (P (k-M))
  let b := A.θ (P (l-M))
  let G := fun f => target M i (P (f-M))
  have hn : 0 ≤ gainLip i P := by unfold gainLip; positivity
  have h₁ : ‖a • (G k-G l)‖ ≤ A.κ * (gainLip i P * e) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (A.range _).1]
    exact mul_le_mul (A.range _).2
      ((gain_lip k l).trans (mul_le_mul_of_nonneg_left hd hn)) (norm_nonneg _) A.κnn
  have h₂ : ‖(a-b) • (G l-z)‖ ≤ r.K * (‖P‖ * e) * ((gainLip i P + 1) * R) := by
    have hθ := A.lip (P (k-M)) (P (l-M))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right] at hθ
    have hG : ‖G l-z‖ ≤ (gainLip i P + 1) * R := by
      rw [← sub_sub_sub_cancel_right (G l) z M, add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (A.gain_le hl) hz)
    rw [norm_smul]
    have ha : ‖a-b‖ ≤ r.K * (‖P‖ * e) := hθ.trans
      (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg P))) r.Knn)
    exact mul_le_mul ha hG (norm_nonneg _) ((norm_nonneg _).trans ha)
  have h₃ : ‖(A.κ-a) • (y-z)‖ ≤ A.κ * e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (A.range _).2)]
    exact mul_le_mul (sub_le_self _ (A.range _).1) he (norm_nonneg _) A.κnn
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans ?_)
  unfold low
  exact le_of_eq (by ring)


def Budget (x : Gas) (b c : ℝ) : Prop := ∃ g, ‖g‖ ≤ c ∧ ‖x - A.J g‖ ≤ b

namespace Kernel
variable {A} (W : A.Kernel)

def big (R : ℝ) := W.tail + A.high R
def little (R : ℝ) := W.core + A.low R

theorem feed_bound (hk : ‖k-M‖ ≤ R) (hl : ‖l-M‖ ≤ R) (hz : ‖z-M‖ ≤ R)
    (hd : ‖k-l‖ ≤ e) (he : ‖y-z‖ ≤ e) :
    A.Budget (A.feed R k y - A.feed R l z) (W.big R * e) (W.little R * e) := by
  obtain ⟨g,hg,hb⟩ := W.split (k-l)
  refine ⟨g + A.correction k l y z, ?_, ?_⟩
  · unfold little
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (hg.trans (mul_le_mul_of_nonneg_left hd W.nonneg)) (A.correction_le hl hz hd he))
  rw [A.feed_sub, map_add, add_sub_add_right_eq_sub, add_sub_right_comm]
  unfold big
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hd W.nn))
    (A.error_le hk hl hz hd he))

theorem big_nn (hR : 0 ≤ R) : 0 ≤ W.big R := by
  unfold big high
  have := W.nn
  positivity

theorem little_nn (hR : 0 ≤ R) : 0 ≤ W.little R := by
  unfold little low gainLip
  have := W.nonneg
  have := A.κnn
  have := r.Knn
  positivity

def factor (R τ : ℝ) := max (1/2:ℝ) (W.big R) + τ * W.little R

theorem factor_nn (hR : 0 ≤ R) (hτ : 0 ≤ τ) : 0 ≤ W.factor R τ :=
  add_nonneg (le_max_of_le_left (by norm_num)) (mul_nonneg hτ (W.little_nn hR))

theorem duration (hR : 0 ≤ R) (hs : W.big R < 1) : ∃ τ > 0, W.factor R τ < 1 := by
  let B := max (1/2:ℝ) (W.big R)
  have hB : B < 1 := max_lt (by norm_num) hs
  have hl := W.little_nn hR
  let τ := (1-B) / (W.little R + 1)
  have ht : 0 < τ := div_pos (sub_pos.mpr hB) (by positivity)
  refine ⟨τ,ht,?_⟩
  have he : τ * (W.little R + 1) = 1 - B := div_mul_cancel₀ _ (by positivity)
  change B + τ * W.little R < 1
  linarith
end Kernel

end Model
end ExactFluid.PositiveFlow
end
