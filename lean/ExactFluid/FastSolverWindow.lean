-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverLinear
public import ExactFluid.FastSolverTransport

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

/-- Physical perturbation at elapsed time s. -/
def state (T : ℝ) (z : ℝ → Fast D.data) (s : ℝ) : Gas := (z (T-s)).val

def projected (D : SplitProjection.Split q m F) (T : ℝ) (n : ℝ → Gas) (s : ℝ) :=
  D.fastSrc (n (T-s))

def load (A : Model q m M D.i D.data r) (T : ℝ) (a : ℝ → ℝ) (n : ℝ → Gas)
    (z : ℝ → Fast D.data) :=
  force A (reverse T a) (projected D T n) (state T z)

/-- The forcing and solution are bounded on the closed window. Measurability
is intrinsic to the characteristic equation, which only sees the fast source. -/
structure Solves (A : Model q m M D.i D.data r) (T : ℝ) (a : ℝ → ℝ)
    (n : ℝ → Gas) (z : ℝ → Fast D.data) : Prop where
  time : 0 ≤ T
  damping : ∀ t ∈ Icc 0 T, a t ∈ Icc 0 A.κ
  continuous : ContinuousOn a (Icc 0 T)
  bound : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖z t‖ ≤ C ∧ ‖n t‖ ≤ C
  equation : Transport q m 0 T (state T z) (load A T a n z)

theorem flip {s : ℝ} (hs : s ∈ Icc 0 T) : T-s ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem fast_eq (A : Model q m M D.i D.data r)
    (hT : 0 ≤ T) (hk : ∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ)
    (hc : ContinuousOn k (Icc 0 T)) (ha : ∀ t ∈ Icc 0 T, a (T-t) = k t)
    (hb : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖(z (T-t)).val‖ ≤ C ∧ ‖n t‖ ≤ C) :
    Solves A T a (reverse T n) z ↔
      Transport q m 0 T (fun t => M + (z (T-t)).val)
        (fun t => A.fastForce D.src (z (T-t)).val (n t) (k t)) := by
  rw [Transport.background A.eq (g := fun s => (z (T-s)).val)]
  have heq : EqOn (load A T a (reverse T n) z)
      (fun t => A.fastForce D.src (z (T-t)).val (n t) (k t)) (Icc 0 T) := by
    intro s hs
    simp only [load,force,reverse,state,projected,sub_sub_cancel,ha s hs,Model.fastForce,
      inclusion_eq A]
    rfl
  constructor
  · exact fun h => h.equation.congrOn hT (fun _ _ => rfl) heq
  intro h
  have e (s) (hs : s ∈ Icc 0 T) : a s = k (T-s) := by
    simpa only [sub_sub_cancel] using ha _ (flip hs)
  refine ⟨hT,fun s hs => (e s hs).symm ▸ hk _ (flip hs),?_,?_,
    h.congrOn hT (fun _ _ => rfl) heq.symm⟩
  · exact (hc.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => flip hs)).congr (fun s hs => e s hs)
  · obtain ⟨C,hC⟩ := hb
    refine ⟨C,fun s hs => ?_⟩
    change ‖(z s).val‖ ≤ C ∧ _
    simpa only [reverse,sub_sub_cancel] using hC _ (flip hs)


namespace Solves

theorem fastZero (h : Solves A T a n z) (_ha : ∀ t ∈ Icc 0 T, 0 ≤ a t) :
    Solves A T a 0 0 := by
  refine ⟨h.time,h.damping,h.continuous,⟨0,by simp⟩,?_⟩
  have e := Transport.equilibrium A.eq 0 T
  have hzero := e.sub e
  rw [sub_self,sub_self] at hzero
  have hl : load A T a 0 0 = 0 := by
    funext s
    simp [load,force,Model.linear,projected,state]
  rw [hl]
  exact hzero

/-- Restrict old physical time to [d+s,d+t], then reset its clock.
The new paths need only agree on the corresponding ages. -/
theorem rebase (h : Solves A R a n z) {d s t : ℝ}
    (hs : 0 ≤ d+s) (hst : s ≤ t) (ht : d+t ≤ R)
    (he : ∀ u ∈ Icc s t, a (R-(d+u)) = a' (T-u) ∧ n (R-(d+u)) = n' (T-u) ∧
      z (R-(d+u)) = w (T-u)) :
    Transport q m s t (state T w) (load A T a' n' w) := by
  have hold := h.equation.restrict hs (by linarith : d+s ≤ d+t) ht
    (fun _ _ => rfl) (fun _ _ => rfl)
  apply (hold.timeShift (s := s) (t := t) d rfl rfl).congrOn hst
  · intro u hu
    simp only [state,(he u hu).2.2]
  · intro u hu
    obtain ⟨ha,hn,hz⟩ := he u hu
    simp only [load,force,projected,state,reverse,ha,hn,hz]

theorem window (h : Solves A R a n z) (hT : 0 ≤ T) (hU : 0 ≤ U) (hR : T+U ≤ R)
    (ha : ∀ t ∈ Icc 0 T, a' t = a (t+U))
    (hn : ∀ t ∈ Icc 0 T, n' t = n (t+U))
    (hz : ∀ t ∈ Icc 0 T, w t = z (t+U)) : Solves A T a' n' w := by
  have mem {s : ℝ} (hs : s ∈ Icc 0 T) : s+U ∈ Icc 0 R :=
    ⟨add_nonneg hs.1 hU, (add_le_add_left hs.2 _).trans hR⟩
  refine ⟨hT,?_,?_,?_,?_⟩
  · intro s hs
    rw [ha s hs]
    exact h.damping _ (mem hs)
  · exact (h.continuous.comp (continuous_id.add continuous_const).continuousOn
      (fun _ hs => mem hs)).congr (fun s hs => ha s hs)
  · obtain ⟨C,hC⟩ := h.bound
    refine ⟨C,fun s hs => ?_⟩
    rw [hn s hs,hz s hs]
    exact hC _ (mem hs)
  · apply h.rebase (d := R-(T+U)) (by linarith) hT (by linarith)
    intro s hs
    rw [show R - (R - (T+U) + s) = T-s+U by ring]
    exact ⟨(ha _ (flip hs)).symm,(hn _ (flip hs)).symm,(hz _ (flip hs)).symm⟩

theorem restrict (h : Solves A R a n z) (hT : 0 ≤ T) (hR : T ≤ R) :
    Solves A T a n z :=
  h.window hT le_rfl (by simpa) (by simp) (by simp) (by simp)

theorem congrOn (h : Solves A T a n z) (hz : EqOn z w (Icc 0 T)) :
    Solves A T a n w :=
  h.window h.time le_rfl (by simp) (by simp) (by simp) (fun s hs => by
    rw [add_zero,hz hs])

theorem fastRestrict (hT : 0 ≤ T) (hU : 0 ≤ U) (h : Solves A (T+U) a n z)
    (hn : ∀ t ∈ Icc 0 T, n' t = n (t+U)) :
    Solves A T (fun t => a (t+U)) n' (fun t => z (t+U)) :=
  h.window hT hU le_rfl (by simp) hn (by simp)

theorem right {X : Type} {x y : ℝ → X} (e : x T = y 0) (ht : T ≤ t) :
    splice T x y t = y (t-T) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [splice,e]
  · simp [splice,not_le.mpr h]

theorem glue (hT : 0 ≤ T) (hU : 0 ≤ U)
    (h : Solves A T a n z) (h' : Solves A U a' n' w)
    (hz : z T = w 0) (hn : n T = n' 0) (ha : a T = a' 0) :
    Solves A (T+U) (splice T a a') (splice T n n') (splice T z w) := by
  have mem {s} (hs : s ∈ Icc T (T+U)) : s-T ∈ Icc 0 U :=
    ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  refine ⟨add_nonneg hT hU,?_,?_,?_,?_⟩
  · intro s hs
    rcases le_total s T with hle|hle
    · simpa only [splice,ite_eq_left hle] using h.damping s ⟨hs.1,hle⟩
    · rw [right ha hle]
      exact h'.damping _ (mem ⟨hle,hs.2⟩)
  · rw [← Icc_union_Icc_eq_Icc hT (by linarith : T ≤ T+U)]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact h.continuous.congr (fun s hs => ite_eq_left hs.2)
    · exact (h'.continuous.comp (continuous_id.sub continuous_const).continuousOn
        (fun _ hs => mem hs)).congr (fun _ hs => right ha hs.1)
  · obtain ⟨C,hC⟩ := h.bound
    obtain ⟨B,hB⟩ := h'.bound
    refine ⟨max C B,fun s hs => ?_⟩
    rcases le_total s T with hle|hle
    · obtain ⟨h₁,h₂⟩ := hC s ⟨hs.1,hle⟩
      simpa only [splice,ite_eq_left hle] using
        And.intro (h₁.trans (le_max_left C B)) (h₂.trans (le_max_left C B))
    · rw [right hz hle,right hn hle]
      obtain ⟨h₁,h₂⟩ := hB _ (mem ⟨hle,hs.2⟩)
      exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _)⟩
  · apply Transport.join (b := U) _ _ hU (by linarith)
    · apply h'.rebase (d := 0) (by simp) hU (by simp)
      intro s hs
      have le : T ≤ T+U-s := by linarith [hs.2]
      rw [right ha le,right hn le,right hz le,zero_add,
        show T+U-s-T = U-s by ring]
      exact ⟨rfl,rfl,rfl⟩
    · apply h.rebase (d := -U) (by linarith) (by linarith) (by linarith)
      intro s hs
      have le : T+U-s ≤ T := by linarith [hs.1]
      simp only [splice,ite_eq_left le,show T-(-U+s) = T+U-s by ring,and_self]

end Solves
end ExactFluid.FastSolver
end
