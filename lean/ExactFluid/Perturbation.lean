-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Kinetic

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

def represents (q : ℝ) (F : Orbit) (f : Representative) : Prop :=
  Measurable (Function.uncurry f) ∧
    ∀ t : ℝ≥0, ∀ᵐ z : Phase, f t z = density q (F t) z

def rhs (f : Representative) (z : Phase) (t : ℝ) : ℝ :=
  let fv := fun w => f t (travel z.1 z.2 t, w)
  collision fv fv z.2

/-- The correction need not be nonnegative. Its source is the difference
of the full collision terms computed with simultaneous representatives. -/
def correction (q : ℝ) (F g : Orbit) : Prop :=
  ∀ (s : ℝ≥0) (a : Box), ∃ f d : Representative,
    represents q (translate a (tailOrbit F s)) f ∧
    represents q (translate a (tailOrbit g s)) d ∧
    integrates f (rhs f) ∧ integrates d (rhs (f+d) - rhs f)

theorem integrates.add {f g : Representative} {N M : Phase → ℝ → ℝ}
    (hf : integrates f N) (hg : integrates g M) : integrates (f+g) (N+M) := by
  filter_upwards [hf,hg] with z hz hz'
  intro T
  obtain ⟨hi,he⟩ := hz T
  obtain ⟨hj,hj'⟩ := hz' T
  refine ⟨hi.add hj, ?_⟩
  simp only [Pi.add_apply, he, hj', intervalIntegral.integral_add hi hj]
  ring

theorem represents.add {q : ℝ} {F G : Orbit} {f g : Representative}
    (hf : represents q F f) (hg : represents q G g) : represents q (F+G) (f+g) := by
  refine ⟨hf.1.add hg.1, fun t => ?_⟩
  filter_upwards [hf.2 t, hg.2 t, Lp.coeFn_add (F t) (G t)] with z h₁ h₂ h₃
  simp only [Pi.add_apply, h₁, h₂, density, h₃, add_div]

def signedMild (q : ℝ) (F : Orbit) : Prop :=
  ∀ (s : ℝ≥0) (a : Box), characteristic q (translate a (tailOrbit F s))

theorem correction.add {q : ℝ} {F g : Orbit} (h : correction q F g) :
    signedMild q (F+g) := by
  intro s a
  obtain ⟨f,d,hf,hd,h₁,h₂⟩ := h s a
  have he := h₁.add h₂
  rw [add_sub_cancel] at he
  rw [show translate a (tailOrbit (F+g) s) =
    translate a (tailOrbit F s) + translate a (tailOrbit g s) by
      funext t; exact map_add (shift a) _ _]
  exact ⟨f+d,(hf.add hd).1,(hf.add hd).2,he⟩

theorem signedMild.to_solution {q : ℝ} {G : Orbit} (h : signedMild q G)
    (hpos : ∀ t, nonnegative (G t)) (M : Gas) (B : ℝ) (hb : ∀ t, ‖G t - M‖ ≤ B) :
    solution q G := by
  refine ⟨hpos, fun T => ⟨B + ‖M‖,fun t _ => ?_⟩, h⟩
  exact (norm_le_norm_sub_add (G t) M).trans (add_le_add_left (hb t) _)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Source difference in the exponentially weighted path norm. -/
theorem correction_lipschitz (A : X →L[ℝ] Y) (Q : X →L[ℝ] X →L[ℝ] Y)
    (R : ℝ) (x y : X) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(A x + Q x x) - (A y + Q y y)‖ ≤ (‖A‖ + 2 * ‖Q‖ * R) * ‖x - y‖ := by
  rw [show A x + Q x x - (A y + Q y y) =
    A (x-y) + (Q (x-y) x + Q y (x-y)) by
      simp only [map_sub]
      change A x + Q x x - (A y + Q y y) = A x - A y + (Q x x - Q y x + (Q y x - Q y y))
      abel]
  apply (norm_add_le _ _).trans
  rw [add_mul]
  refine add_le_add (A.le_opNorm _) ((norm_add_le _ _).trans ?_)
  calc
    _ ≤ (‖Q‖ * ‖x-y‖) * R + (‖Q‖ * R) * ‖x-y‖ := by
      apply add_le_add
      · exact ((Q _).le_opNorm _).trans
          (mul_le_mul (Q.le_opNorm _) hx (norm_nonneg _) (by positivity))
      · exact ((Q _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

end ExactFluid
end
