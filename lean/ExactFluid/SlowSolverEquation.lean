-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.OuterCutoff

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff.SlowSolver

open ExactFluid.Graph ExactFluid.Manifold MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {r : Rates} {A : E →L[ℝ] E} {πₛ : S →L[ℝ] E} {θ : E → ℝ}
variable {x y : ℝ → Disk E r} {n m : ℝ → S} {T U : ℝ}

/-- The coefficient θ already includes the amplitude γ + 2. -/
def field (A : E →L[ℝ] E) (πₛ : S →L[ℝ] E) (θ : E → ℝ) (v : E) (w : S) : E :=
  -(A v + θ v • v) - πₛ w

def rhs (A : E →L[ℝ] E) (πₛ : S →L[ℝ] E) (θ : E → ℝ)
    (x : ℝ → Disk E r) (n : ℝ → S) (s : ℝ) : E :=
  field A πₛ θ (x s).val (n s)

/-- Only the E-valued right hand side is integrated. In particular, a source
given by a measurable representative need not be continuous in the starred
norm or even Bochner measurable there. -/
def Equation (r : Rates) (A : E →L[ℝ] E) (πₛ : S →L[ℝ] E) (θ : E → ℝ)
    (T : ℝ) (x : ℝ → Disk E r) (n : ℝ → S) : Prop :=
  ∀ b ∈ Icc 0 T, IntervalIntegrable (rhs A πₛ θ x n) volume 0 b ∧
    (∫ s in (0:ℝ)..b, rhs A πₛ θ x n s) = (x b).val - (x 0).val

namespace Equation

theorem increment (h : Equation r A πₛ θ T x n) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable (rhs A πₛ θ x n) volume a b ∧
    (∫ s in a..b, rhs A πₛ θ x n s) = (x b).val - (x a).val := by
  obtain ⟨ia, ea⟩ := h a ha
  obtain ⟨ib, eb⟩ := h b hb
  refine ⟨ia.symm.trans ib, ?_⟩
  rw [← intervalIntegral.integral_interval_sub_left ib ia, ea, eb]
  abel

theorem restrict (h : Equation r A πₛ θ U x n) (htu : T ≤ U) :
    Equation r A πₛ θ T x n :=
  fun b hb => h b (Icc_subset_Icc_right htu hb)

theorem congr (h : Equation r A πₛ θ T x n) (hx : EqOn x y (Icc 0 T))
    (hn : EqOn n m (Icc 0 T)) : Equation r A πₛ θ T y m := by
  intro b hb
  have he : EqOn (rhs A πₛ θ x n) (rhs A πₛ θ y m) (uIcc 0 b) := by
    rw [uIcc_of_le hb.1]
    intro s hs
    have hs' := Icc_subset_Icc_right hb.2 hs
    simp only [rhs, hx hs', hn hs']
  obtain ⟨hi, hi'⟩ := h b hb
  refine ⟨hi.congr (he.mono uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr he, hi', hx hb, hx (left_mem_Icc.mpr (hb.1.trans hb.2))]

theorem shift (h : Equation r A πₛ θ (T + U) x n) (hu : 0 ≤ U)
    (hm : ∀ s ∈ Icc 0 T, m s = n (s + U)) :
    Equation r A πₛ θ T (fun s => x (s + U)) m := by
  apply Equation.congr (n := fun s => n (s + U)) (x := fun s => x (s + U))
    _ (fun _ _ => rfl) (fun s hs => (hm s hs).symm)
  intro b hb
  have hmem (s : ℝ) (hs : s ∈ Icc 0 T) : s + U ∈ Icc 0 (T + U) :=
    ⟨add_nonneg hs.1 hu, add_le_add_left hs.2 _⟩
  obtain ⟨hi, he⟩ := h.increment (hmem 0 (left_mem_Icc.mpr (hb.1.trans hb.2))) (hmem b hb)
  change IntervalIntegrable (fun s => rhs A πₛ θ x n (s + U)) volume 0 b ∧
    (∫ s in (0:ℝ)..b, rhs A πₛ θ x n (s + U)) = _
  rw [intervalIntegral.integral_comp_add_right]
  exact ⟨by simpa only [add_sub_cancel_right] using hi.comp_add_right U, he⟩

/-- Only the states must match. The source may jump at the joining time. -/
theorem splice (hx : Equation r A πₛ θ T x n) (hy : Equation r A πₛ θ U y m)
    (hT : 0 ≤ T) (hxy : x T = y 0) :
    Equation r A πₛ θ (T + U) (Graph.splice T x y) (Graph.splice T n m) := by
  have first : Equation r A πₛ θ T (Graph.splice T x y) (Graph.splice T n m) :=
    hx.congr (fun _ hs => by simp [Graph.splice, hs.2]) (fun _ hs => by simp [Graph.splice, hs.2])
  intro b hb
  by_cases h : b ≤ T
  · exact first b ⟨hb.1, h⟩
  have htb : T ≤ b := (lt_of_not_ge h).le
  obtain ⟨il, el⟩ := first T ⟨hT, le_rfl⟩
  obtain ⟨ir, er⟩ := hy (b - T) ⟨sub_nonneg.mpr htb, by linarith only [hb.2]⟩
  let f := rhs A πₛ θ (Graph.splice T x y) (Graph.splice T n m)
  have he : EqOn (fun s => rhs A πₛ θ y m (s - T)) f (uIoo T b) := by
    rw [uIoo_of_le htb]
    intro s hs
    simp [f, rhs, Graph.splice, not_le.mpr hs.1]
  have ir' : IntervalIntegrable (fun s => rhs A πₛ θ y m (s - T)) volume T b := by
    simpa only [zero_add, sub_add_cancel] using ir.comp_sub_right T
  have hi : IntervalIntegrable f volume T b := ir'.congr_uIoo he
  refine ⟨il.trans hi, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals il hi, el,
    ← intervalIntegral.integral_congr_uIoo he, intervalIntegral.integral_comp_sub_right, sub_self, er]
  simp only [Graph.splice, ite_eq_left le_rfl, ite_eq_right h, hxy]
  abel

/-- The integral of the speed controls all disjoint increments, also for
noncontinuous forcing. -/
theorem ac (h : Equation r A πₛ θ T x n) (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun s => (x s).val) 0 T := by
  have hi := (h T ⟨hT, le_rfl⟩).1
  have hc := hi.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := hc ε hε
  refine ⟨δ, hd, fun I hI hlen => lt_of_le_of_lt ?_ (hδ I hI hlen)⟩
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨ha, hb⟩ := hI.1 j hj
  rw [uIcc_of_le hT] at ha hb
  rw [dist_eq_norm, Real.dist_eq, ← (h.increment hb ha).2,
    intervalIntegral.integral_interval_sub_left (h _ ha).1.norm (h _ hb).1.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem ae_deriv [CompleteSpace E] (h : Equation r A πₛ θ T x n) (hT : 0 ≤ T) :
    ∀ᵐ s : ℝ, s ∈ Icc 0 T → HasDerivAt (fun u => (x u).val) (rhs A πₛ θ x n s) s := by
  have hd := (h T ⟨hT, le_rfl⟩).1.ae_hasDerivAt_integral
  rw [uIcc_of_le hT] at hd
  have h₀ : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  have h₁ : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff]
  filter_upwards [hd, h₀, h₁] with s hs h0 h1
  intro hmem
  apply ((hs hmem 0 ⟨le_rfl, hT⟩).add_const (x 0).val).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm h0))
    (lt_of_le_of_ne hmem.2 h1)] with u hu
  simp only [(h u hu).2, sub_add_cancel]

/-- In the Euclidean slow space the integral formulation is equivalent
to the absolutely continuous ODE with an almost-everywhere derivative.
Applying scalar FTC to each coordinate gives integrability for free,
even when n is specified only through its projection. -/
theorem iff_ac [FiniteDimensional ℝ E] (hT : 0 ≤ T) :
    Equation r A πₛ θ T x n ↔
      AbsolutelyContinuousOnInterval (fun s => (x s).val) 0 T ∧
      ∀ᵐ s : ℝ, s ∈ Icc 0 T → HasDerivAt (fun u => (x u).val) (rhs A πₛ θ x n s) s := by
  let _ := FiniteDimensional.completeSpace ℝ E
  refine ⟨fun h => ⟨h.ac hT, h.ae_deriv hT⟩, ?_⟩
  rintro ⟨hc, hd⟩ b hb
  let v := fun s => (x s).val
  let f := rhs A πₛ θ x n
  have hc' : AbsolutelyContinuousOnInterval v 0 b := hc.mono (by
    rw [uIcc_of_le hb.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right hb.2)
  have scalar (l : E →L[ℝ] ℝ) : IntervalIntegrable (fun s => l (f s)) volume 0 b ∧
      (∫ s in (0:ℝ)..b, l (f s)) = l (v b - v 0) := by
    have hl := l.lipschitzWith.comp_absolutelyContinuousOnInterval hc'
    have he : deriv (l ∘ v) =ᵐ[volume.restrict (uIoc 0 b)] fun s => l (f s) := by
      rw [uIoc_of_le hb.1]
      filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioc] with s hs hmem
      exact (l.hasFDerivAt.comp_hasDerivAt s (hs ⟨hmem.1.le, hmem.2.trans hb.2⟩)).deriv
    refine ⟨hl.intervalIntegrable_deriv.congr_ae he, ?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict he, hl.integral_deriv_eq_sub, map_sub]
    rfl
  let B := Module.finBasis ℝ E
  let l := fun j => (B.coord j).toContinuousLinearMap
  have hi : IntervalIntegrable f volume 0 b := by
    have he : f = ∑ j, (fun s => l j (f s) • B j) := by
      ext s
      rw [Finset.sum_apply]
      exact (B.sum_repr (f s)).symm
    rw [he]
    exact IntervalIntegrable.sum _ fun j _ => (scalar (l j)).1.smul_continuousOn continuousOn_const
  refine ⟨hi, B.ext_elem_iff.mpr fun j => ?_⟩
  change l j (∫ s in (0:ℝ)..b, f s) = l j (v b - v 0)
  rw [← (l j).intervalIntegral_comp_comm hi, (scalar (l j)).2]

end Equation
end ExactFluid.OuterCutoff.SlowSolver
