-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveEquation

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


/-! ## Linear projection and reconstruction
Construct Model.Split using the undamped linear
projection, the lift of a forced slow curve and the meanings of the two
forced graph equations. No modified trajectory is an input. -/

theorem Transport.sub (h : Transport q m a b u H) (k : Transport q m a b v K) :
    Transport q m a b (u-v) (H-K) := by
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  obtain ⟨g,l,hg,hl,hv,hk,hd⟩ := k
  refine ⟨f-g,j-l,hf.sub hg,hj.sub hl,fun t ht => ?_,fun t ht => ?_,?_⟩
  · filter_upwards [hu t ht,hv t ht,Lp.coeFn_sub (u t) (v t)] with z hz hw hs
    simp only [Pi.sub_apply,density] at *
    rw [hz,hw,hs,sub_div]
  · filter_upwards [hh t ht,hk t ht,Lp.coeFn_sub (H t) (K t)] with z hz hw hs
    simp only [Pi.sub_apply,rhs,density] at *
    rw [hz,hw,hs,sub_div,mul_sub]
  filter_upwards [he,hd] with z hz hw
  intro t ht
  refine ⟨(hz t ht).1.sub (hw t ht).1,?_⟩
  simp only [Pi.sub_apply]
  rw [(hz t ht).2,(hw t ht).2,intervalIntegral.integral_sub (hz t ht).1 (hw t ht).1]
  abel

theorem Transport.add (h : Transport q m a b u H) (k : Transport q m a b v K) :
    Transport q m a b (u+v) (H+K) := by
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  obtain ⟨g,l,hg,hl,hv,hk,hd⟩ := k
  refine ⟨f+g,j+l,hf.add hg,hj.add hl,fun t ht => ?_,fun t ht => ?_,?_⟩
  · filter_upwards [hu t ht,hv t ht,Lp.coeFn_add (u t) (v t)] with z hz hw hs
    simp only [Pi.add_apply,density] at *
    rw [hz,hw,hs,add_div]
  · filter_upwards [hh t ht,hk t ht,Lp.coeFn_add (H t) (K t)] with z hz hw hs
    simp only [Pi.add_apply,rhs,density] at *
    rw [hz,hw,hs,add_div,mul_add]
  filter_upwards [he,hd] with z hz hw
  intro t ht
  refine ⟨(hz t ht).1.add (hw t ht).1,?_⟩
  simp only [Pi.add_apply]
  rw [(hz t ht).2,(hw t ht).2,intervalIntegral.integral_add (hz t ht).1 (hw t ht).1]
  abel

namespace Model
variable {A : Model q m M i P r}

def IntegralCurve (T : ℝ) (x V : ℝ → E) : Prop :=
  ∀ t ∈ Icc 0 T, IntervalIntegrable V volume 0 t ∧
    x t = x 0 + ∫ s in (0:ℝ)..t, V s

def BoundedPair (M : Gas) (T : ℝ) (u n : ℝ → Gas) : Prop :=
   ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ C ∧ ‖n t‖ ≤ C

def reverse (T : ℝ) {X : Type} (n : ℝ → X) (s : ℝ) := n (T-s)

/-- Fast equation in physical time with an independently prescribed source n.
Here z is the perturbation in the kernel. We retain the stationary background
on the left to use the same transport identity as for the full gas. -/
def fastForce (A : Model q m M i P r) (πs : Gas →L[ℝ] E)
    (z n : Gas) (k : ℝ) := A.linear z + (n - A.J (i (πs n))) - k • A.J z

/-- Joint measurability of physical paths gives measurable slow
forcing in both directions of the modified equation. -/
structure Projectable (A : Model q m M i P r) (πs : Gas →L[ℝ] E) : Prop where
  driven : ∀ {T : ℝ} {k : ℝ → ℝ} {u n : ℝ → Gas}, 0 ≤ T →
    ContinuousOn k (Icc 0 T) → ContinuousOn (slow M P u) (Icc 0 T) →
    Transport q m 0 T u (A.drive u k n) →
    StronglyMeasurable ((Icc 0 T).indicator (fun t => k t • slow M P u t + πs (n t)))
  noise : ∀ {T : ℝ} {k : ℝ → ℝ} {u : ℝ → Gas}, 0 ≤ T →
    ContinuousOn k (Icc 0 T) → ContinuousOn (slow M P u) (Icc 0 T) →
    Joint 0 T (fun t => u t - i (slow M P u t)) →
    StronglyMeasurable ((Icc 0 T).indicator (fun t => k t • slow M P u t + πs (A.noise u t)))

structure Spectral (A : Model q m M i P r) (L : Dynamics r P Gas) where
  B : E →L[ℝ] E
  πs : Gas →L[ℝ] E
  measurable : A.Projectable πs
  compatible : ∀ f, πs (A.J f) = P f
  adapted : ∀ x, -(A.κ - 2) * ‖x‖ ^ 2 ≤ ⟪B x, x⟫
  θ_eq : ∀ x : Disk E r, L.θ x = A.θ x.val
  N_eq : ∀ (x : Disk E r) (z : Fast P), ‖z‖ ≤ r.δ →
    L.N x z = A.source (i x.val + z.val)
  project : ∀ {T : ℝ} {u n : ℝ → Gas}, 0 ≤ T → BoundedPair M T u n →
    Transport q m 0 T u (fun t => A.linear (u t-M) + n t) →
      IntegralCurve T (slow M P u) (fun t => B (slow M P u t) + πs (n t))
  lift : ∀ {T : ℝ} {x w : ℝ → E}, 0 ≤ T →
    IntegralCurve T x (fun t => B (x t) + w t) →
    StronglyMeasurable ((Icc 0 T).indicator w) →
      Transport q m 0 T (fun t => i (x t)) (fun t => A.linear (i (x t)) + A.J (i (w t)))
  slow_eq : ∀ {T : ℝ} {x : ℝ → Disk E r} {n : ℝ → Gas}, 0 ≤ T →
    (∀ t ∈ Icc 0 T, ‖n t‖ ≤ r.ε*r.δ) →
    let y := fun t => (x (T-t)).val
    L.Slow T x (reverse T n) ↔
      IntegralCurve T y (fun t => B (y t) + L.θ (x (T-t)) • y t + πs (n t))
  fast_eq : ∀ {T : ℝ} {z : ℝ → Fast P} {n : ℝ → Gas} {a k : ℝ → ℝ}, 0 ≤ T →
    (∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ) → ContinuousOn k (Icc 0 T) →
    (∀ t ∈ Icc 0 T, a (T-t) = k t) →
    (∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖(z (T-t)).val‖ ≤ C ∧ ‖n t‖ ≤ C) →
    (L.Fast T a (reverse T n) z ↔
      Transport q m 0 T (fun t => M + (z (T-t)).val)
        (fun t => A.fastForce πs (z (T-t)).val (n t) (k t)))

namespace Spectral
variable (D : Spectral A L) {k a' : ℝ → ℝ} {n : ℝ → Gas}

theorem continuous {x V : ℝ → E} (ht : 0 ≤ T) (hx : IntegralCurve T x V) :
    ContinuousOn x (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hx T ⟨ht,le_rfl⟩).1 (a := 0) left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  exact (continuousOn_const.add hc).congr fun t hm => (hx t hm).2

theorem integral_congr (ht : 0 ≤ T) {x y V W : ℝ → E} (hx : EqOn x y (Icc 0 T))
    (hv : EqOn V W (Icc 0 T)) (h : IntegralCurve T x V) : IntegralCurve T y W := by
  intro t hm
  have he : V =ᵐ[volume.restrict (uIoc 0 t)] W := by
    rw [uIoc_of_le hm.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hv ⟨hs.1.le,hs.2.trans hm.2⟩
  refine ⟨(h t hm).1.congr_ae he,?_⟩
  rw [← hx hm,← hx ⟨le_rfl,ht⟩,← intervalIntegral.integral_congr_ae_restrict he,(h t hm).2]

def total (A : Model q m M i P r) (u : ℝ → Gas) (k : ℝ → ℝ) (n : ℝ → Gas) (t : ℝ) :=
  n t + k t • A.J ((2:ℝ) • i (slow M P u t) - (u t-M))

theorem total_bound (hk : ∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ) (hb : BoundedPair M T u n) :
    BoundedPair M T u (total A u k n) := by
  obtain ⟨C,hC⟩ := hb
  let R := ‖(2:ℝ)‖ * (‖i‖ * (‖P‖ * C)) + C
  refine ⟨max C (C + A.κ * (‖A.J‖*R)),fun t hm =>
    ⟨(hC t hm).1.trans (le_max_left _ _),le_max_of_le_right ?_⟩⟩
  have hx : ‖slow M P u t‖ ≤ ‖P‖ * C :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t hm).1 (norm_nonneg P))
  have hz : ‖(2:ℝ) • i (slow M P u t) - (u t-M)‖ ≤ R := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hC t hm).1)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((i.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg i))) (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add (hC t hm).2 ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hk t hm).1]
  exact mul_le_mul (hk t hm).2 ((A.J.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg A.J))) (norm_nonneg _) A.κnn


theorem projected (ht : 0 ≤ T) (hk : ∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ)
    (hb : BoundedPair M T u n) (he : Transport q m 0 T u (A.drive u k n)) :
    IntegralCurve T (slow M P u) (velocity (M := M) (P := P) D.B D.πs u k n) := by
  have hm := D.project ht (total_bound hk hb) (by
    rw [show (fun t => A.linear (u t-M) + total A u k n t) = A.drive u k n by
      funext t; simp only [total, drive,driven,slow,add_assoc]]
    exact he)
  have eq (t : ℝ) : D.πs (total A u k n t) = D.πs (n t) + k t • slow M P u t := by
    rw [total,map_add,map_smul,D.compatible,map_sub,map_smul,A.retract,two_smul]
    unfold slow
    rw [add_sub_cancel_right]
  have hh : (fun t => D.B (slow M P u t) + D.πs (total A u k n t)) =
      velocity (M := M) (P := P) D.B D.πs u k n := by
    funext t
    rw [eq,velocity]
    abel
  rwa [hh] at hm

def inc (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (M : Gas) (u : ℝ → Gas) (t : ℝ) :=
  i (slow M P u t)

def liftRhs (u : ℝ → Gas) (k : ℝ → ℝ) (n : ℝ → Gas) (t : ℝ) :=
  A.linear (inc i P M u t) + A.J (i (k t • slow M P u t + D.πs (n t)))

theorem lifted (ht : 0 ≤ T)
    (hs : IntegralCurve T (slow M P u) (velocity (M := M) (P := P) D.B D.πs u k n)) :
    StronglyMeasurable ((Icc 0 T).indicator (fun t => k t • slow M P u t + D.πs (n t))) →
    Transport q m 0 T (inc i P M u) (D.liftRhs u k n) := by
  intro hmeas
  refine D.lift (x := slow M P u) (w := fun t => k t • slow M P u t + D.πs (n t)) ht ?_ hmeas
  unfold velocity at hs
  simpa only [add_assoc] using hs

theorem complement (f n : Gas) (k : ℝ) :
    A.fastForce D.πs (f - i (P f)) n k =
      A.driven k n f - (A.linear (i (P f)) + A.J (i (k • P f + D.πs n))) := by
  have hsub : A.Q (f - i (P f)) M = A.Q f M - A.Q (i (P f)) M := by rw [map_sub]; rfl
  unfold fastForce driven linear
  rw [hsub,map_sub (A.Q M),two_smul,map_sub A.J,map_sub A.J,map_add A.J,
    map_add i,map_smul i,map_add A.J,map_smul A.J,smul_sub,smul_sub,smul_add]
  abel

theorem fast_iff (ht : 0 ≤ T) (hk : ∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ)
    (hc : ContinuousOn k (Icc 0 T)) (ha : ∀ t ∈ Icc 0 T, a' (T-t) = k t)
    (hb : BoundedPair M T u n) :
    L.Fast T a' (reverse T n) (reversePath r M A.retract T u).z ↔
      Transport q m 0 T (u - inc i P M u) (A.drive u k n - D.liftRhs u k n) := by
  let z := (reversePath r M A.retract T u).z
  have hz (t : ℝ) : (z (T-t)).val = fast M i P (u t) := by
    simp only [z,reversePath,sub_sub_cancel,ExactFluid.Manifold.residual,fast]
  have hf : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖(z (T-t)).val‖ ≤ C ∧ ‖n t‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨max (C + ‖i‖*(‖P‖*C)) C,fun t hm =>
      ⟨le_max_of_le_left ?_,(hC t hm).2.trans (le_max_right _ _)⟩⟩
    rw [hz,fast]
    exact (norm_sub_le _ _).trans (add_le_add (hC t hm).1 ((i.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC t hm).1 (norm_nonneg P))) (norm_nonneg i))))
  refine (D.fast_eq ht hk hc ha hf).trans ?_
  have h₁ : (fun t => M + (z (T-t)).val) = u - inc i P M u := by
    funext t
    rw [hz,Pi.sub_apply,inc,slow,fast]
    abel
  have h₂ : (fun t => A.fastForce D.πs (z (T-t)).val (n t) (k t)) =
      A.drive u k n - D.liftRhs u k n := by
    funext t
    rw [hz,fast,D.complement]
    rfl
  rw [h₁,h₂]


theorem inside (hx : ∀ t ∈ Icc 0 T, ‖slow M P u t‖ ≤ 3*r.δ)
    (t : ℝ) (hm : t ∈ Icc 0 T) :
    ((reversePath r M A.retract T u).x (T-t)).val = slow M P u t := by
  have hh : ‖P (u t-M)‖ ≤ 3*r.δ := hx t hm
  simp only [reversePath,sub_sub_cancel,clip_of_le hh,slow]

theorem slow_iff (ht : 0 ≤ T) (hx : ∀ t ∈ Icc 0 T, ‖slow M P u t‖ ≤ 3*r.δ)
    (hn : ∀ t ∈ Icc 0 T, ‖n t‖ ≤ r.ε*r.δ) :
    L.Slow T (reversePath r M A.retract T u).x (reverse T n) ↔
      IntegralCurve T (slow M P u)
        (velocity (M := M) (P := P) D.B D.πs u (A.θ ∘ slow M P u) n) := by
  let x := (reversePath r M A.retract T u).x
  let y := fun t => (x (T-t)).val
  have he : EqOn y (slow M P u) (Icc 0 T) := fun t hm => inside (A := A) hx t hm
  have hv : EqOn (fun t => D.B (y t) + L.θ (x (T-t)) • y t + D.πs (n t))
      (velocity (M := M) (P := P) D.B D.πs u (A.θ ∘ slow M P u) n) (Icc 0 T) := by
    intro t hm
    dsimp only [velocity,Function.comp_apply]
    rw [D.θ_eq,show (x (T-t)).val = slow M P u t from he hm,he hm]
  have hh := D.slow_eq (x := x) ht hn
  exact hh.trans ⟨integral_congr ht he hv,integral_congr ht he.symm hv.symm⟩

include D in
theorem confined (ht : 0 ≤ T) (hx : ∀ t ∈ Icc 0 T, ‖slow M P u t‖ ≤ 3*r.δ)
    (hz : ∀ t ∈ Icc 0 T, ‖fast M i P (u t)‖ ≤ r.δ)
    (hn : ∀ t ∈ Icc 0 T, ‖n t‖ ≤ r.ε*r.δ)
    (hnoise : EqOn (A.noise u) n (Icc 0 T)) :
    Transport q m 0 T u (A.drive u (A.θ ∘ slow M P u) n) ↔
    L.Slow T (reversePath r M A.retract T u).x (reverse T n) ∧
      L.Fast T (L.θ ∘ (reversePath r M A.retract T u).x) (reverse T n)
        (reversePath r M A.retract T u).z := by
  let x := slow M P u
  let k := A.θ ∘ x
  let p := reversePath r M A.retract T u
  have hk (t) (_ : t ∈ Icc 0 T) : k t ∈ Icc 0 A.κ := A.range _
  have ha (t) (hm : t ∈ Icc 0 T) : (L.θ ∘ p.x) (T-t) = k t := by
    rw [Function.comp_apply,D.θ_eq]
    exact congrArg A.θ (inside (A := A) hx t hm)
  have hθ : Continuous A.θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K,r.Knn⟩) A.lip).continuous
  have hb : BoundedPair M T u n := by
    refine ⟨max (r.δ + ‖i‖*(3*r.δ)) (r.ε*r.δ),fun t hm =>
      ⟨le_max_of_le_left ?_,(hn t hm).trans (le_max_right _ _)⟩⟩
    exact (norm_le_norm_sub_add (u t-M) (i (x t))).trans
      (add_le_add (hz t hm) ((i.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hx t hm) (norm_nonneg i))))
  rw [D.slow_iff ht hx hn]
  constructor
  · intro he
    have hs := D.projected ht hk hb he
    have hc : ContinuousOn k (Icc 0 T) := hθ.comp_continuousOn (continuous ht hs)
    exact ⟨hs,(D.fast_iff ht hk hc ha hb).mpr (he.sub (D.lifted ht hs
      (D.measurable.driven ht hc (continuous ht hs) he)))⟩
  · rintro ⟨hs,hf⟩
    have hc : ContinuousOn k (Icc 0 T) := hθ.comp_continuousOn (continuous ht hs)
    have hz' := (D.fast_iff ht hk hc ha hb).mp hf
    have hmeas := D.measurable.noise ht hc (continuous ht hs) hz'.joint
    have heq : EqOn (fun t => k t • slow M P u t + D.πs (A.noise u t))
        (fun t => k t • slow M P u t + D.πs (n t)) (Icc 0 T) := by
      intro t h
      dsimp only
      rw [hnoise h]
    rw [Set.indicator_congr heq] at hmeas
    have hh := hz'.add (D.lifted ht hs hmeas)
    simpa only [k,x,sub_add_cancel] using hh

/-- Supply the graph bridge from linear identities alone. -/
def split : A.Split L where
  B := D.B
  πs := D.πs
  adapted := D.adapted
  θ_eq := D.θ_eq
  N_eq := D.N_eq
  project := by
    intro T u k n ht hk hc hb he
    have hs := D.projected ht hk hb he
    have ha (t) (_ : t ∈ Icc 0 T) : reverse T k (T-t) = k t := by simp [reverse]
    exact ⟨hs,(D.fast_iff ht hk hc ha hb).mpr (he.sub (D.lifted ht hs
      (D.measurable.driven ht hc (continuous ht hs) he)))⟩
  disk := fun ht hx hz _ hn hnoise => D.confined ht hx hz hn hnoise

end Spectral

end Model
end ExactFluid.PositiveFlow
end
