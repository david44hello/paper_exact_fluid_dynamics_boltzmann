-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.Perturbation
public import ExactFluid.ShadowBall
public import ExactFluid.ShadowUnique
public import ExactFluid.Coordinates

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Tracking
variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def fast (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (x : Gas) := x - i (P x)

/-- Linear boundary problem in the exponential norm.
S is the source response with zero initial fast part. T propagates fast data.
The last two maps represent the linear and quadratic terms of the remainder
around the given trajectory, with the background Maxwellian subtracted. -/
structure Response (m : Maxwell) (q γ : ℝ) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (F : Orbit) (H Y : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  eval : ℝ≥0 → H →L[ℝ] Gas
  weighted : ∀ x (t : ℝ≥0), Real.exp (γ * (t:ℝ)) * ‖eval t x‖ ≤ ‖x‖
  S : Y →L[ℝ] H
  T : Gas →L[ℝ] H
  init : ∀ y b, fast i P (eval 0 (S y + T b)) = fast i P b
  sourceRep : ℝ≥0 → Box → Y → (Phase → ℝ → ℝ) → Prop
  linear : ∀ y b s a, ∀ N, sourceRep s a y N →
    ∀ d, represents q (translate a (tailOrbit (fun t => eval t (S y + T b)) s)) d →
    ∃ d' : Representative,
      represents q (translate a (tailOrbit (fun t => eval t (S y + T b)) s)) d' ∧
      integrates d' (linearRhs m d' + N)
  A : H →L[ℝ] Y
  B : H →L[ℝ] H →L[ℝ] Y
  densityRep : ∀ x s a, ∃ d, represents q (translate a (tailOrbit (fun t => eval t x) s)) d
  remainder : ∀ x s a f d,
    represents q (translate a (tailOrbit F s)) f →
    represents q (translate a (tailOrbit (fun t => eval t x) s)) d →
    sourceRep s a (A x + B x x) (rhs (f+d) - rhs f - linearRhs m d)
  congr : ∀ s a y N N' d, sourceRep s a y N → sourceRep s a y N' →
    integrates d (linearRhs m d + N) → integrates d (linearRhs m d + N')

variable {m : Maxwell} {q γ : ℝ} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {F : Orbit}

namespace Response

variable (L : Response m q γ i P F H Y)

def path (x : H) : Orbit := fun t => L.eval t x

theorem corrected (hF : solution q F) (x : H) (b : Gas)
    (hx : x = L.S (L.A x + L.B x x) + L.T b) : correction q F (L.path x) := by
  intro s a
  obtain ⟨f,hfm,hf,hfe⟩ := hF.2.2 s a
  have hfrep : represents q (translate a (tailOrbit F s)) f := ⟨hfm,hf⟩
  obtain ⟨d,hd⟩ := L.densityRep x s a
  have hy := L.remainder x s a f d hfrep hd
  let N := rhs (f+d) - rhs f - linearRhs m d
  rw [hx] at hd
  obtain ⟨d',hd',hint⟩ := L.linear _ b s a N hy d hd
  rw [← hx] at hd'
  have hy' := L.remainder x s a f d' hfrep hd'
  have hfin := L.congr s a _ N _ d' hy hy' hint
  rw [add_sub_cancel] at hfin
  exact ⟨f,d',hfrep,hd',hfe,hfin⟩

theorem follows (x : H) : tracks γ F (F + L.path x) := by
  refine ⟨‖x‖,norm_nonneg _,fun t => ?_⟩
  simp only [Pi.add_apply, dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact L.weighted x t

theorem uniform {R : ℝ} (hγ : 0 ≤ γ) (x : H) (hx : ‖x‖ ≤ R) (t : ℝ≥0) :
    ‖L.path x t‖ ≤ R := by
  have he : 1 ≤ Real.exp (γ * (t:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  exact (le_mul_of_one_le_left (norm_nonneg _) he).trans ((L.weighted x t).trans hx)

def originMap : H →L[ℝ] E := P.comp (L.eval 0)

theorem find_correction [CompleteSpace H] (M : Gas) (h : E → Gas)
    (hF : solution q F) (hfast : ∀ x, P (h x) = 0) (hi : ∀ x, P (i x) = x)
    (δ R : ℝ) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hh : ∀ x y, ‖h x - h y‖ ≤ δ * ‖x-y‖)
    (hinit : ‖L.T (h (P (F 0 - M)) - fast i P (F 0 - M))‖ ≤ R/2)
    (hs : ‖L.S‖ * (‖L.A‖ + 2 * ‖L.B‖ * R) + ‖L.T‖ * δ * ‖L.originMap‖ ≤ 1/2) :
    ∃ x : H, ‖x‖ ≤ R ∧ correction q F (L.path x) ∧
      fast i P ((F + L.path x) 0 - M) = h (P ((F + L.path x) 0 - M)) := by
  let a := P (F 0 - M)
  let b := fast i P (F 0 - M)
  obtain ⟨x,⟨hx,he⟩,_⟩ := ShadowBall.solve L.S L.T L.originMap h
    (fun y => L.A y + L.B y y) a b _ δ R hR hδ (by positivity)
    hh (correction_lipschitz L.A L.B R) (by simp) hinit hs
  refine ⟨x,hx,L.corrected hF x _ he,?_⟩
  have h₀ : fast i P (L.path x 0) = h (a+L.originMap x) - b := by
    change fast i P (L.eval 0 x) = _
    conv_lhs => rw [he]
    rw [L.init]
    have hb : P b = 0 := by unfold b fast; rw [map_sub,hi,sub_self]
    unfold fast
    rw [map_sub,hfast,hb,sub_zero,map_zero,sub_zero]
  have heq : (F + L.path x) 0 - M = (F 0 - M) + L.path x 0 := by
    simp only [Pi.add_apply]; abel
  rw [heq, map_add]
  change fast i P (F 0 - M + L.path x 0) = h (a+L.originMap x)
  rw [← sub_add_cancel (h (a+L.originMap x)) b, ← h₀]
  unfold b fast
  rw [map_add,map_add]
  abel

end Response

theorem unique {S : Set Gas} (G J : Orbit) (hg : partner q γ S F G)
    (hj : partner q γ S F J)
    (R1 : ∀ U V, solution q U → solution q V → U 0 = V 0 → U = V)
    (back : ∀ U V, solution q U → onGraph S U → solution q V → onGraph S V →
      ∃ a C : ℝ, a < γ ∧ 0 ≤ C ∧
        ∀ t : ℝ≥0, dist (U 0) (V 0) ≤ C * Real.exp (a * t) * dist (U t) (V t)) :
    G = J := by
  obtain ⟨a,C,ha,hC,hb⟩ := back G J hg.1 hg.2.1 hj.1 hj.2.1
  exact R1 G J hg.1 hj.1 (ShadowUnique.uniqueness F G J γ a C ha hC hb hg.2.2 hj.2.2)

end Tracking

end ExactFluid
end
