-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveEquation

@[expose] public section

noncomputable section
namespace ExactFluid.PositiveFlow

/-! # Continuation from a uniform short-time solver
Signed initial states are allowed. Positivity propagates
from a nonnegative datum through each join. Bounds for the fast component
are always taken from the original initial state. -/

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

/-- Uniform short time estimates for signed data with preservation of positivity. -/
structure Short (A : Model q m M i P r) (R τ : ℝ) where
  pos : 0 < τ
  K : ℝ
  one : 1 ≤ K
  solve : ∀ {a b : ℝ}, a ≤ b → b ≤ a + τ → ∀ x : Gas, ‖x-M‖ ≤ R/2 →
    ∃ u, A.Piece R a b u ∧ u a = x
  stable : ∀ {a b : ℝ} {u v : ℝ → Gas}, a ≤ b → b ≤ a + τ →
    A.Solves a b u → A.Solves a b v →
    (∀ t ∈ Icc a b, ‖u t-M‖ ≤ R) → (∀ t ∈ Icc a b, ‖v t-M‖ ≤ R) →
    dist (u b) (v b) ≤ K * dist (u a) (v a)

namespace Short
variable (F : A.Short R τ)

theorem comparison (hu : A.Solves 0 T u) (hv : A.Solves 0 T v)
    (bu : ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ R) (bv : ∀ t ∈ Icc 0 T, ‖v t-M‖ ≤ R)
    (n : ℕ) (ht : t ∈ Icc 0 T) (hn : t ≤ n * τ) :
    dist (u t) (v t) ≤ F.K ^ n * dist (u 0) (v 0) := by
  induction n generalizing t with
  | zero =>
    have he : t = 0 := le_antisymm (by simpa using hn) ht.1
    simp [he]
  | succ n ih =>
    let s := max 0 (t-τ)
    have hs : s ≤ t := max_le ht.1 (sub_le_self _ F.pos.le)
    have hz : 0 ≤ s := le_max_left _ _
    have hstep : t ≤ s + τ := sub_le_iff_le_add.mp (le_max_right _ _)
    have hn' : s ≤ (n:ℝ)*τ := by
      apply max_le (mul_nonneg (Nat.cast_nonneg n) F.pos.le)
      push_cast at hn
      linarith
    have sub := Icc_subset_Icc hz ht.2
    have h₁ : A.Solves s t u :=
      Transport.restrict hu hz hs ht.2 (fun _ _ => rfl) (fun _ _ => rfl)
    have h₂ : A.Solves s t v :=
      Transport.restrict hv hz hs ht.2 (fun _ _ => rfl) (fun _ _ => rfl)
    apply (F.stable hs hstep h₁ h₂ (fun x hx => bu x (sub hx)) (fun x hx => bv x (sub hx))).trans
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih ⟨hz,hs.trans ht.2⟩ hn') (zero_le_one.trans F.one)

theorem count (F : A.Short R τ) (T : ℝ) : ∃ n : ℕ, T ≤ (n:ℝ)*τ := by
  obtain ⟨n,hn⟩ := exists_nat_ge (T/τ)
  exact ⟨n, (div_le_iff₀ F.pos).mp hn⟩

include F in
theorem unique (hu : A.Solves 0 T u) (hv : A.Solves 0 T v)
    (bu : ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ R) (bv : ∀ t ∈ Icc 0 T, ‖v t-M‖ ≤ R)
    (he : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  obtain ⟨n,hn⟩ := F.count T
  intro t ht
  have hh := F.comparison hu hv bu bv n ht (ht.2.trans hn)
  rw [he, dist_self, mul_zero] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

include F in
theorem overlap (f : Initial M i P r d → ℝ → Gas) (b : Initial M i P r d → ℝ)
    (hp : ∀ z, A.Piece R 0 (b z) (f z)) (he : ∀ z, f z 0 = z.val)
    (hb : ∀ z, b z ∈ Icc 0 T) : Positive.OverlapContinuous f b := by
  obtain ⟨n,hn⟩ := F.count T
  intro z ε hε
  have hc : Continuous (fun w : Initial M i P r d => F.K ^ n * dist w.val z.val) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show
    F.K ^ n * dist z.val z.val < ε by simpa using hε))] with w hw
  intro t ht
  have ht' := (le_min_iff.mp ht.2)
  have p := (hp w).restrict rfl ht.1 ht'.2 (v := f w) (fun _ _ => rfl)
  have q' := (hp z).restrict rfl ht.1 ht'.1 (v := f z) (fun _ _ => rfl)
  have h := F.comparison p.solves q'.solves p.bound q'.bound n ⟨ht.1,le_rfl⟩
    (ht'.1.trans ((hb z).2.trans hn))
  rw [he, he] at h
  exact h.trans_lt hw


variable (D : A.Split L) (h : A.Sizes D.πs R d)

include F h in
theorem extend (h₀ : ‖fast M i P (u 0)‖ ≤ d) (p : A.Piece R 0 a u) (ha : 0 ≤ a)
    (hx : ‖slow M P u a‖ ≤ 3*r.δ) (hab : a ≤ b) (hb : b ≤ a + τ) :
    ∃ w, A.Piece R 0 b w ∧ EqOn u w (Icc 0 a) := by
  have hf := D.small h ha p h₀ a ⟨ha,le_rfl⟩
  obtain ⟨v,hv,he⟩ := F.solve hab hb (u a) (h.restart hx hf)
  exact p.append hv ha hab he.symm

/-- Reach a prescribed horizon or a point on the far side of the sphere.
An earlier crossing and return is harmless. The first contact is taken
only after this finite construction. -/
def Reach (A : Model q m M i P r) (R T : ℝ) (x : Gas) :=
  ∃ a ∈ Icc 0 T, ∃ u, A.Piece R 0 a u ∧ u 0 = x ∧
    (a = T ∨ 3*r.δ ≤ ‖slow M P u a‖)

include F h in
theorem reach {S : Set Gas} (z : Positive.Data M i P S (3*r.δ) d) (n : ℕ) (hT : 0 ≤ T) (hn : T ≤ (n:ℝ)*τ) :
    Reach A R T z.val := by
  induction n generalizing T with
  | zero =>
    have he : T = 0 := le_antisymm (by simpa using hn) hT
    obtain ⟨u,hu,h₀⟩ := F.solve hT (by rw [he]; exact le_add_of_nonneg_right F.pos.le)
      z.val (h.restart z.property.2.1 (z.property.2.2.trans h.start_le))
    exact ⟨T,⟨hT,le_rfl⟩,u,hu,h₀,Or.inl rfl⟩
  | succ n ih =>
    let b := max 0 (T-τ)
    have hb : b ≤ T := max_le hT (sub_le_self _ F.pos.le)
    have hn' : b ≤ (n:ℝ)*τ := by
      apply max_le (mul_nonneg (Nat.cast_nonneg n) F.pos.le)
      push_cast at hn
      linarith
    obtain ⟨a,ha,u,hu,h₀,he⟩ := ih (le_max_left _ _) hn'
    by_cases hx : 3*r.δ ≤ ‖slow M P u a‖
    · exact ⟨a,⟨ha.1,ha.2.trans hb⟩,u,hu,h₀,Or.inr hx⟩
    have hab := he.resolve_right hx
    have ht : T ≤ a + τ := by rw [hab]; exact sub_le_iff_le_add.mp (le_max_right _ _)
    have hz : ‖fast M i P (u 0)‖ ≤ d := by rw [h₀]; exact z.property.2.2
    obtain ⟨w,hw,hw₀⟩ := F.extend D h hz hu ha.1 (le_of_not_ge hx) (ha.2.trans hb) ht
    exact ⟨T,⟨hT,le_rfl⟩,w,hw,(hw₀ ⟨le_rfl,ha.1⟩).symm.trans h₀,Or.inl rfl⟩

include F h in
theorem through_exit {S : Set Gas} (z : Positive.Data M i P S (3*r.δ) d) (hT : 0 ≤ T) :
    ∃ t u, A.Piece R 0 (t+τ) u ∧ u 0 = z.val ∧
      Positive.IsStop (3*r.δ) T (slow M P u) t ∧
      ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ := by
  obtain ⟨n,hn⟩ := F.count T
  obtain ⟨a,ha,u,hu,h₀,he⟩ := F.reach D h z n hT hn
  have hx : ‖slow M P u 0‖ ≤ 3*r.δ := by unfold slow; rw [h₀]; exact z.property.2.1
  obtain ⟨t,hta,stop⟩ := Positive.exists_stop hx ha (D.continuous h ha.1 hu) he
  have ht := stop.time.1
  have hz : ‖fast M i P (u 0)‖ ≤ d := by rw [h₀]; exact z.property.2.2
  have cut := hu.restrict rfl ht hta (v := u) (fun _ _ => rfl)
  have ht' := le_add_of_nonneg_right (a := t) F.pos.le
  obtain ⟨v,hv,agree⟩ := F.extend D h hz cut ht stop.inside ht' le_rfl
  have hv₀ := (agree ⟨le_rfl,ht⟩).symm.trans h₀
  have same (s : ℝ) (hs : s ∈ Icc 0 t) : slow M P v s = slow M P u s := by
    unfold slow
    rw [agree hs]
  refine ⟨t,v,hv,hv₀,⟨stop.time,?_,?_,?_⟩,D.small h (ht.trans ht') hv ?_⟩
  · intro s hs
    rw [same _ ⟨hs.1,hs.2.le⟩]
    exact stop.before s hs
  · rw [same _ ⟨ht,le_rfl⟩]
    exact stop.inside
  · rw [same _ ⟨ht,le_rfl⟩]
    exact stop.hit
  · rw [hv₀]
    exact z.property.2.2

include F h in
theorem lifespans [CompleteSpace E] : Lifespans L M A.retract d := by
  intro T hT
  choose t f hp he hs hz using fun z : Initial M i P r d => F.through_exit D h z hT.le
  let b := fun z => min T (t z+τ)
  have hb (z) : b z ∈ Icc 0 T :=
    ⟨le_min hT.le (add_nonneg (hs z).time.1 F.pos.le), min_le_left _ _⟩
  have hpiece (z) : A.Piece R 0 (b z) (f z) :=
    (hp z).restrict rfl (hb z).1 (min_le_right _ _) (fun _ _ => rfl)
  refine ⟨⟨f,b,he,hb,?_,F.overlap f b hpiece he hb,
    fun z => D.continuous h (hb z).1 (hpiece z),
    fun z => D.growth h (hb z).1 (hpiece z), ?_, ?_⟩⟩
  · intro z
    by_cases ht : T ≤ t z + τ
    · exact Or.inl (min_eq_left ht)
    · have hlt := lt_of_not_ge ht
      have ht' := lt_add_of_pos_right (t z) F.pos
      exact Or.inr ⟨t z, ⟨(hs z).time.1,lt_min (ht'.trans hlt) ht'⟩,
        (hs z).hit (ht'.trans hlt)⟩
  · intro z
    apply D.projects h (hb z).1 (hpiece z)
    rw [he]
    exact z.property.2.2
  · intro z s hmem
    exact ⟨(hpiece z).positive (by rw [he]; exact z.property.1) s hmem, hz z s ⟨hmem.1,hmem.2.trans (min_le_right _ _)⟩⟩


/- The uncapped alternative. The global branch is one path with all
finite restrictions, obtained by uniqueness on the overlaps. -/
include F h in
theorem alternative {S : Set Gas} (z : Positive.Data M i P S (3*r.δ) d) :
    (∃ t u, 0 ≤ t ∧ A.Piece R 0 (t+τ) u ∧ u 0 = z.val ∧
      (∀ s ∈ Ico 0 t, ‖slow M P u s‖ < 3*r.δ) ∧ ‖slow M P u t‖ = 3*r.δ ∧
      ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ) ∨
    ∃ u, u 0 = z.val ∧ ∀ T ≥ (0:ℝ), A.Piece R 0 T u ∧
      ‖slow M P u T‖ < 3*r.δ ∧ ‖fast M i P (u T)‖ ≤ r.δ := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hex
  have pieces (T : ℝ) (ht : 0 ≤ T) :
      ∃ u, A.Piece R 0 T u ∧ u 0 = z.val ∧ ‖slow M P u T‖ < 3*r.δ := by
    obtain ⟨t,u,hp,he,hs,hz⟩ := F.through_exit D h z ht
    have lt : ‖slow M P u t‖ < 3*r.δ :=
      hs.inside.lt_of_ne (fun hh => hex ⟨t,u,hs.time.1,hp,he,hs.before,hh,hz⟩)
    have et : t = T := hs.time.2.eq_or_lt.resolve_right fun hh => lt.ne (hs.hit hh)
    subst t
    exact ⟨u,hp.restrict rfl ht (le_add_of_nonneg_right F.pos.le) (fun _ _ => rfl),he,lt⟩
  choose f hp he hl using pieces
  let u (s : ℝ) := if hs : 0 ≤ s then f s hs s else z.val
  have hu : u 0 = z.val := by simp [u,he]
  refine ⟨u,hu,fun T ht => ?_⟩
  have eq : EqOn (f T ht) u (Icc 0 T) := by
    intro s hs
    have p := (hp T ht).restrict rfl hs.1 hs.2 (v := f T ht) (fun _ _ => rfl)
    have k := hp s hs.1
    have hh := F.unique p.solves k.solves p.bound k.bound ((he T ht).trans (he s hs.1).symm)
    simp only [u,dite_eq_left hs.1]
    exact hh ⟨hs.1,le_rfl⟩
  have p := (hp T ht).restrict rfl ht le_rfl eq
  refine ⟨p,?_,D.small h ht p ?_ T ⟨ht,le_rfl⟩⟩
  · unfold slow
    rw [← eq ⟨ht,le_rfl⟩]
    exact hl T ht
  · rw [hu]
    exact z.property.2.2

end Short
end Model
end ExactFluid.PositiveFlow
end
