-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowGas
public import ExactFluid.AverageProjection
public import ExactFluid.ComplexGroup
public import ExactFluid.JordanSplit
public import ExactFluid.JordanBound

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace SlowGas
open Real (exp)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Complexify a real group, decompose the identity into generalized
eigenspaces, then take real parts. This treats multiple eigenvalues
and nontrivial Jordan blocks at every decay rate. -/
theorem group_bounds (S : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E)
    (h₀ : ∀ x, S 0 x = x) (hd : ∀ x t, HasDerivAt (fun s => S s x) (S t (B x)) t) :
    ∃ (n m : ℕ) (r : Fin n → ℝ) (P : Fin n → E →L[ℝ] E) (D : ℝ), 0 ≤ D ∧
      (∀ x, ∑ j, P j x = x) ∧
      ∀ j t, ‖(S t).comp (P j)‖ ≤ D * (1+|t|)^m * exp (-r j*t) := by
  obtain ⟨d,A,T,J,L,hl,ht,hz,hder⟩ := ComplexGroup.realize S B h₀ hd
  obtain ⟨n,m,z,F,hF,hg⟩ := JordanSplit.blocks A E J
  choose C hC hbound using fun j => JordanBound.growth A T hder hz (z j) m
  let P := fun j => L.comp (F j)
  let w := fun j => ‖L‖ * C j * ‖F j‖
  have hw (j) : 0 ≤ w j := by have := hC j; unfold w; positivity
  refine ⟨n,m,fun j => -(z j).re,P,∑ j, w j,Finset.sum_nonneg (fun j _ => hw j),?_,?_⟩
  · intro x
    have he : (∑ j, F j) x = ∑ j, F j x :=
      map_sum (ContinuousLinearMap.apply ℝ (Fin d → ℂ) x) F Finset.univ
    rw [hF] at he
    simp only [P,ContinuousLinearMap.comp_apply,← map_sum,← he,hl]
  intro j t
  have hle : w j ≤ ∑ i, w i :=
    Finset.single_le_sum (f:=w) (fun i _ => hw i) (Finset.mem_univ j)
  have hcj := hC j
  have hsum := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hw j)
  rw [neg_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖S t (L (F j x))‖ ≤ _
  rw [← ht]
  calc
    _ ≤ ‖L‖ * ‖T t (F j x)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C j * (1+|t|)^m * exp ((z j).re*t) * ‖F j x‖) :=
      mul_le_mul_of_nonneg_left (hbound j _ (hg j x) t) (norm_nonneg _)
    _ ≤ ‖L‖ * (C j * (1+|t|)^m * exp ((z j).re*t) * (‖F j‖ * ‖x‖)) := by
      gcongr
      exact (F j).le_opNorm _
    _ = w j * (1+|t|)^m * exp ((z j).re*t) * ‖x‖ := by unfold w; ring
    _ ≤ _ := by gcongr

/-- Average the finite-dimensional pieces, before composing with the
source projection. Thus there is no need to assume strong continuity
of translation in the polynomial supremum norm. -/
theorem equivariant_blocks (S : ℝ → E →L[ℝ] E) (B : E →L[ℝ] E)
    (h₀ : ∀ x, S 0 x = x) (hg : ∀ s t x, S s (S t x) = S (s+t) x)
    (hS : Continuous S) (hd : ∀ x t, HasDerivAt (fun s => S s x) (S t (B x)) t)
    (A : Box → E →L[ℝ] E) (hc : Continuous A) (hz : ∀ x, A 0 x = x)
    (ha : ∀ a b x, A (a+b) x = A a (A b x)) (hn : ∀ a x, ‖A a x‖ = ‖x‖)
    (hs : ∀ t a x, S t (A a x) = A a (S t x))
    (π : Gas →L[ℝ] E) (hp : ∀ a u, π (shiftL a u) = A a (π u)) :
    ∃ K : Blocks E, K.S = S ∧ K.total = π ∧
      ∀ a j f, K.project j (shiftL a f) = A a (K.project j f) := by
  obtain ⟨n,m,r,P,D,hD,hP,hb⟩ := group_bounds S B h₀ hd
  obtain ⟨Q,hQ,hcQ,hnQ⟩ := AverageProjection.average A hc hz ha hn S hs P hP
  have bound (j : Fin n) (t : ℝ) :
      ‖(S t).comp ((Q j).comp π)‖ ≤ D * ‖π‖ * (1+|t|)^m * exp (-r j*t) := by
    apply ((S t).comp (Q j)).opNorm_comp_le π |>.trans
    apply (mul_le_mul_of_nonneg_right ((hnQ j t).trans (hb j t)) (norm_nonneg π)).trans_eq
    ring
  refine ⟨⟨S,hS,h₀,hg,n,r,fun j => (Q j).comp π,D * ‖π‖,m,by positivity,bound⟩,rfl,?_,?_⟩
  · ext x
    have he : (∑ j, (Q j).comp π) x = ∑ j, Q j (π x) :=
      map_sum (ContinuousLinearMap.apply ℝ E x) (fun j => (Q j).comp π) Finset.univ
    exact he.trans (hQ _)
  intro a j f
  change Q j (π (shiftL a f)) = A a (Q j (π f))
  rw [hp,hcQ]

end SlowGas

end ExactFluid
end
