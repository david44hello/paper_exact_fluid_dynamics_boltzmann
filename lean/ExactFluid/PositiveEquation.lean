-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Manifold
public import ExactFluid.SlowGas
public import ExactFluid.MemoryPDE

@[expose] public section

noncomputable section
namespace ExactFluid.PositiveFlow

/-! # Positive forward evolution for the modified equation
Time is physical, with a pointwise supremum over
the closed time interval. Only the phase-space norm is essential.
-/

open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold
open scoped NNReal ENNReal RealInnerProductSpace
open SlowGas (flow Rep flow_preserves)

variable {q a b c s t : ℝ} {m : Maxwell} {M : Gas}
variable {u v w H K : ℝ → Gas}

/-- The starred source has been divided by the Maxwellian collision frequency. -/
def rhs (q : ℝ) (m : Maxwell) (g : Gas) (z : Phase) :=
  MemoryPDE.nu m z.2 * density q g z

def Joint (a b : ℝ) (u : ℝ → Gas) : Prop :=
  ∃ f : Rep, Measurable (Function.uncurry f) ∧
    ∀ t ∈ Icc a b, ∀ᵐ z : Phase, f t z = u t z

/-- On a fixed characteristic use a single null set for all times.
The spatial representative at each fixed time is allowed its own null set. -/
def Transport (q : ℝ) (m : Maxwell) (a b : ℝ) (u H : ℝ → Gas) : Prop :=
  ∃ f j : Rep, Measurable (Function.uncurry f) ∧ Measurable (Function.uncurry j) ∧
    (∀ t ∈ Icc a b, ∀ᵐ z, f t z = density q (u t) z) ∧
    (∀ t ∈ Icc a b, ∀ᵐ z, j t z = rhs q m (H t) z) ∧
    ∀ᵐ z : Phase, ∀ t ∈ Icc a b,
      IntervalIntegrable (fun s => j s (flow s z)) volume a t ∧
      f t (flow t z) = f a (flow a z) + ∫ s in a..t, j s (flow s z)

namespace Transport
theorem joint (h : Transport q m a b u H) : Joint a b u := by
  obtain ⟨f, _, hf, _, hu, _⟩ := h
  refine ⟨fun t z => f t z * bracket z.2 ^ q, ?_, fun t ht => ?_⟩
  · exact hf.mul (by unfold bracket; fun_prop)
  · filter_upwards [hu t ht] with z hz
    rw [hz, density, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (bracket_pos _) _).ne']

theorem restrict (h : Transport q m a b u H) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hu : EqOn u v (Icc s t)) (hh : EqOn H K (Icc s t)) : Transport q m s t v K := by
  obtain ⟨f, j, hf, hj, hfu, hjh, he⟩ := h
  have sub := Icc_subset_Icc has htb
  refine ⟨f, j, hf, hj, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · rw [← hu hr]
    exact hfu r (sub hr)
  · rw [← hh hr]
    exact hjh r (sub hr)
  filter_upwards [he] with z hz
  intro r hr
  have hs := hz s (sub ⟨le_rfl,hst⟩)
  have hrt := hz r (sub hr)
  refine ⟨hs.1.symm.trans hrt.1, ?_⟩
  rw [hrt.2, hs.2, ← intervalIntegral.integral_interval_sub_left hrt.1 hs.1]
  abel

theorem join (h : Transport q m a b u H) (k : Transport q m b c u H)
    (hab : a ≤ b) (hbc : b ≤ c) : Transport q m a c u H := by
  obtain ⟨f, j, hf, hj, hfu, hjh, he⟩ := h
  obtain ⟨g, l, hg, hl, hgu, hlh, hd⟩ := k
  let splice (p r : Rep) : Rep := fun t => if t ≤ b then p t else r t
  have meas {p r : Rep} (hp : Measurable (Function.uncurry p))
      (hr : Measurable (Function.uncurry r)) : Measurable (Function.uncurry (splice p r)) := by
    unfold Function.uncurry splice
    simp only [ite_apply]
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hp hr
  refine ⟨splice f g, splice j l, meas hf hg, meas hj hl, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · by_cases h : t ≤ b
    · simpa only [splice, ite_eq_left h] using hfu t ⟨ht.1,h⟩
    · simpa only [splice, ite_eq_right h] using hgu t ⟨le_of_not_ge h,ht.2⟩
  · by_cases h : t ≤ b
    · simpa only [splice, ite_eq_left h] using hjh t ⟨ht.1,h⟩
    · simpa only [splice, ite_eq_right h] using hlh t ⟨le_of_not_ge h,ht.2⟩
  filter_upwards [he, hd, (flow_preserves b).quasiMeasurePreserving.ae (hfu b ⟨hab,le_rfl⟩),
    (flow_preserves b).quasiMeasurePreserving.ae (hgu b ⟨le_rfl,hbc⟩)] with z hz hw hfz hgz
  have left (r : ℝ) (hr : r ∈ Icc a b) :
      IntervalIntegrable (fun s => splice j l s (flow s z)) volume a r ∧
      splice f g r (flow r z) = splice f g a (flow a z) +
        ∫ s in a..r, splice j l s (flow s z) := by
    have eq : (fun s => j s (flow s z)) =ᵐ[volume.restrict (uIoc a r)]
        (fun s => splice j l s (flow s z)) := by
      rw [uIoc_of_le hr.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [splice, ite_eq_left (hs.2.trans hr.2)]
    refine ⟨(hz r hr).1.congr_ae eq, ?_⟩
    rw [← intervalIntegral.integral_congr_ae_restrict eq]
    simpa only [splice, ite_eq_left hr.2, ite_eq_left hab] using (hz r hr).2
  intro t ht
  by_cases h : t ≤ b
  · exact left t ⟨ht.1,h⟩
  have eq : (fun s => l s (flow s z)) =ᵐ[volume.restrict (uIoc b t)]
      (fun s => splice j l s (flow s z)) := by
    rw [uIoc_of_le (le_of_not_ge h)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp only [splice, ite_eq_right (not_le.mpr hs.1)]
  have ha := left b ⟨hab,le_rfl⟩
  have hb := hw t ⟨le_of_not_ge h,ht.2⟩
  have hi := hb.1.congr_ae eq
  refine ⟨ha.1.trans hi, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals ha.1 hi, ← add_assoc, ← ha.2,
    ← intervalIntegral.integral_congr_ae_restrict eq]
  simp only [splice, ite_eq_right h, ite_eq_left le_rfl, hb.2, hfz, hgz]

end Transport

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {r : Rates} {R d τ T : ℝ}
variable {L : Dynamics r P Gas}

def slow (M : Gas) (P : Gas →L[ℝ] E) (u : ℝ → Gas) (t : ℝ) := P (u t - M)

def fast (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (x : Gas) :=
  x - M - i (P (x - M))

def target (M : Gas) (i : E →L[ℝ] Gas) (x : E) := (M + (2:ℝ) • i x)⁺
def rho (M : Gas) (i : E →L[ℝ] Gas) (x : E) := (M + (2:ℝ) • i x)⁻

/-- Q, multiplication by the loss frequency, and the inclusion into the
starred space. The coefficient θ already includes κ. -/
structure Model (q : ℝ) (m : Maxwell) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (r : Rates) where
  Q : SlowGas.Quadratic
  D : SlowGas.Quadratic
  J : Gas →L[ℝ] Gas
  θ : E → ℝ
  κ : ℝ
  eq : equilibrium q m M
  retract : ∀ x, P (i x) = x
  collisionLaw : ∀ g : Gas, ∀ f : Phase → ℝ, Measurable f → (∀ᵐ z, f z = density q g z) →
    ∀ᵐ z, rhs q m (Q g g) z = collision (fun w => f (z.1,w)) (fun w => f (z.1,w)) z.2
  lossLaw : ∀ g y : Gas, ∀ᵐ z, rhs q m (D g y) z =
    collisionRate (fun w => density q g (z.1,w)) z.2 * density q y z
  incl : ∀ g : Gas, ∀ᵐ z, rhs q m (J g) z = density q g z
  range : ∀ x, θ x ∈ Icc 0 κ
  off : ∀ x, ‖x‖ ≤ r.δ → θ x = 0
  on : ∀ x, 2 * r.δ ≤ ‖x‖ → θ x = κ
  lip : ∀ x y, dist (θ x) (θ y) ≤ r.K * dist x y

namespace Model
variable (A : Model q m M i P r)

def force (g : Gas) := A.Q g g + A.θ (P (g - M)) • A.J (target M i (P (g - M)) - g)

/-- Input k freezes both the gain and the loss coefficient. -/
def frozen (k y : Gas) :=
  A.Q k k + A.D k (k-y) + A.θ (P (k-M)) • A.J (target M i (P (k-M)) - y)

@[simp] theorem diagonal (g : Gas) : A.frozen g g = A.force g := by simp [frozen, force]

def Solves (a b : ℝ) (u : ℝ → Gas) := Transport q m a b u (A.force ∘ u)
def Step (a b : ℝ) (k u : ℝ → Gas) := Transport q m a b u (fun t => A.frozen (k t) (u t))

/-- The enlarged bound is imposed on the full state. -/
structure Piece (R a b : ℝ) (u : ℝ → Gas) : Prop where
  solves : A.Solves a b u
  bound : ∀ t ∈ Icc a b, ‖u t - M‖ ≤ R
  positive : 0 ≤ u a → ∀ t ∈ Icc a b, 0 ≤ u t

variable {A} in
theorem Piece.restrict (h : A.Piece R a b u) (has : a = s) (hst : s ≤ t) (htb : t ≤ b)
    (hu : EqOn u v (Icc s t)) : A.Piece R s t v := by
  subst s
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb
  refine ⟨Transport.restrict h.solves le_rfl hst htb hu (fun _ hx => congrArg A.force (hu hx)),
    fun x hx => ?_, fun h₀ x hx => ?_⟩
  · rw [← hu hx]
    exact h.bound x (sub hx)
  · rw [← hu hx]
    exact h.positive (by rw [hu ⟨le_rfl,hst⟩]; exact h₀) x (sub hx)

variable {A} in
theorem Piece.append (h : A.Piece R a b u) (k : A.Piece R b c v)
    (hab : a ≤ b) (hbc : b ≤ c) (he : u b = v b) :
    ∃ w, A.Piece R a c w ∧ EqOn u w (Icc a b) := by
  let w x := if x ≤ b then u x else v x
  have left : EqOn u w (Icc a b) := fun _ hx => (ite_eq_left hx.2).symm
  have right : EqOn v w (Icc b c) := by
    intro x hx
    by_cases hx' : x ≤ b
    · rw [show x = b from le_antisymm hx' hx.1]
      simp [w, he]
    · exact (ite_eq_right hx').symm
  have h₁ := h.restrict rfl hab le_rfl left
  have h₂ := k.restrict rfl hbc le_rfl right
  refine ⟨w, ⟨Transport.join h₁.solves h₂.solves hab hbc, ?_, ?_⟩, left⟩
  · intro x hx
    exact (le_total x b).elim (fun p => h₁.bound _ ⟨hx.1,p⟩) (fun p => h₂.bound _ ⟨p,hx.2⟩)
  · intro h₀ x hx
    have hb := h₁.positive h₀ b ⟨hab,le_rfl⟩
    exact (le_total x b).elim (fun p => h₁.positive h₀ _ ⟨hx.1,p⟩)
      (fun p => h₂.positive hb _ ⟨p,hx.2⟩)

def source (f : Gas) := A.Q f f + A.θ (P f) • A.J (rho M i (P f))

def linear (f : Gas) := A.Q M f + A.Q f M

def driven (k : ℝ) (n f : Gas) :=
  A.linear f + n + k • A.J ((2:ℝ) • i (P f) - f)

theorem equilibrium_zero : A.Q M M = 0 := by
  have h := A.collisionLaw M (fun z => m.value z.2)
    ((SlowGas.maxwell_measurable m).comp measurable_snd)
    (by filter_upwards [A.eq] with z hz using hz.symm)
  apply SlowGas.density_ext q
  filter_upwards [h] with z hz
  rw [SlowGas.maxwell_collision] at hz
  exact (mul_eq_zero.mp hz).resolve_left ((MemoryPDE.frequency m).nu_pos z.2).ne' |>.trans
    (by simp [density])

theorem split_force (g : Gas) :
    A.force g = A.driven (A.θ (P (g-M))) (A.source (g-M)) (g-M) := by
  have ht : target M i (P (g-M)) - g =
      rho M i (P (g-M)) + ((2:ℝ) • i (P (g-M)) - (g-M)) := by
    unfold target rho
    rw [sub_eq_iff_eq_add.mp (posPart_sub_negPart (M + (2:ℝ) • i (P (g-M))))]
    abel
  unfold force driven linear source
  rw [ht, map_add, smul_add]
  have hs (x : Gas) : A.Q (g-M) x = A.Q g x - A.Q M x := by rw [map_sub]; rfl
  rw [hs M, hs (g-M), map_sub (A.Q g), map_sub (A.Q M), A.equilibrium_zero]
  abel


theorem κnn : 0 ≤ A.κ := (A.range 0).1.trans (A.range 0).2

def drive (u : ℝ → Gas) (k : ℝ → ℝ) (n : ℝ → Gas) (t : ℝ) :=
  A.driven (k t) (n t) (u t-M)

def noise (u : ℝ → Gas) (t : ℝ) := A.source (u t-M)

theorem solves_iff :
    A.Solves 0 T u ↔ Transport q m 0 T u
      (A.drive u (A.θ ∘ slow M P u) (A.noise u)) := by
  unfold Solves
  rw [show A.force ∘ u = A.drive u (A.θ ∘ slow M P u) (A.noise u) from
    funext fun t => A.split_force (u t)]

def velocity (B : E →L[ℝ] E) (πs : Gas →L[ℝ] E) (u : ℝ → Gas)
    (k : ℝ → ℝ) (n : ℝ → Gas) (t : ℝ) :=
  B (slow M P u t) + k t • slow M P u t + πs (n t)

/-- Linear spectral inputs, with independent damping and external source.
The slow projection acts on starred sources. The last field specifies the
meaning of the two forced solution predicates on the closed slow disk. -/
structure Split (L : Dynamics r P Gas) where
  B : E →L[ℝ] E
  πs : Gas →L[ℝ] E
  adapted : ∀ x, -(A.κ - 2) * ‖x‖ ^ 2 ≤ ⟪B x, x⟫
  θ_eq : ∀ x : Disk E r, L.θ x = A.θ x.val
  N_eq : ∀ (x : Disk E r) (z : Fast P), ‖z‖ ≤ r.δ →
    L.N x z = A.source (i x.val + z.val)
  project : ∀ {T : ℝ} {u : ℝ → Gas} {k : ℝ → ℝ} {n : ℝ → Gas}, 0 ≤ T → (∀ t ∈ Icc 0 T, k t ∈ Icc 0 A.κ) →
    ContinuousOn k (Icc 0 T) →
    (∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ C ∧ ‖n t‖ ≤ C) →
    Transport q m 0 T u (A.drive u k n) →
    let V := velocity (M := M) (P := P) B πs u k n
    (∀ t ∈ Icc 0 T, IntervalIntegrable V volume 0 t ∧
      slow M P u t = slow M P u 0 + ∫ s in (0:ℝ)..t, V s) ∧
    L.Fast T (fun t => k (T-t)) (fun t => n (T-t)) (reversePath r M A.retract T u).z
  disk : ∀ {T u}, 0 ≤ T → (∀ t ∈ Icc 0 T, ‖slow M P u t‖ ≤ 3*r.δ) →
    (∀ t ∈ Icc 0 T, ‖fast M i P (u t)‖ ≤ r.δ) →
    ∀ n : ℝ → Gas, (∀ t ∈ Icc 0 T, ‖n t‖ ≤ r.ε * r.δ) → EqOn (A.noise u) n (Icc 0 T) →
    let p := reversePath r M A.retract T u
    Transport q m 0 T u (A.drive u (A.θ ∘ slow M P u) n) ↔
      L.Slow T p.x (fun t => n (T-t)) ∧ L.Fast T (L.θ ∘ p.x) (fun t => n (T-t)) p.z

/-- Numerical choices at a fixed δ. The tail is needed on the enlarged
ball, which may extend past the exit sphere. -/
structure Sizes (πs : Gas →L[ℝ] E) (R d : ℝ) where
  tail : ℝ
  tail_nn : 0 ≤ tail
  budget : ℝ
  budget_nn : 0 ≤ budget
  rho_le : ∀ x, ‖x‖ ≤ ‖P‖ * R → ‖rho M i x‖ ≤ tail
  source_le : ‖A.Q‖ * R * R + A.κ * (‖A.J‖ * tail) ≤ budget
  small : ‖πs‖ * budget ≤ 2*r.δ
  fast_le : r.C * (d + budget) ≤ r.δ
  start_le : d ≤ r.δ
  box : ‖i‖ * (3*r.δ) + r.δ ≤ R / 2

variable {A} {πs : Gas →L[ℝ] E}

theorem Sizes.Rpos (h : A.Sizes πs R d) : 0 < R := by
  have := mul_nonneg (norm_nonneg i) (radius_pos r).le
  linarith [h.box,r.δpos]

theorem Sizes.source (h : A.Sizes πs R d) {f : Gas} (hf : ‖f‖ ≤ R) :
    ‖A.source f‖ ≤ h.budget := by
  have hr := h.Rpos
  have hp := (P.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg P))
  have ht := h.rho_le (P f) hp
  refine (norm_add_le _ _).trans (le_trans ?_ h.source_le)
  refine add_le_add ((A.Q.le_opNorm₂ f f).trans ?_) ?_
  · gcongr
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (A.range _).1]
    exact mul_le_mul (A.range _).2
      ((A.J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
      (norm_nonneg _) A.κnn

theorem Sizes.restart (h : A.Sizes πs R d) {x : Gas} (hx : ‖P (x-M)‖ ≤ 3*r.δ)
    (hz : ‖fast M i P x‖ ≤ r.δ) : ‖x-M‖ ≤ R / 2 := by
  have he : i (P (x-M)) + fast M i P x = x-M := by unfold fast; abel
  exact le_trans (show ‖x-M‖ ≤ ‖i (P (x-M))‖ + ‖fast M i P x‖ by
    simpa only [he] using norm_add_le (i (P (x-M))) (fast M i P x))
    ((add_le_add ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg i))) hz).trans
      h.box)

namespace Split
variable (D : A.Split L) (h : A.Sizes D.πs R d)

def rate (u : ℝ → Gas) :=
  velocity (M := M) (P := P) D.B D.πs u (A.θ ∘ slow M P u) (A.noise u)

/- First project with zero damping. This proves continuity of the actual
coefficient without presupposing regularity of the trajectory. -/
include h in
theorem damping_continuous (ht : 0 ≤ T) (p : A.Piece R 0 T u) :
    ContinuousOn (A.θ ∘ slow M P u) (Icc 0 T) := by
  let v t := (2:ℝ) • i (slow M P u t) - (u t - M)
  let n t := A.noise u t + A.θ (slow M P u t) • A.J (v t)
  have hn : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ C ∧ ‖n t‖ ≤ C := by
    let Z := ‖(2:ℝ)‖ * (‖i‖ * (‖P‖ * R)) + R
    refine ⟨max R (h.budget + A.κ*(‖A.J‖*Z)),fun t hm =>
      ⟨(p.bound t hm).trans (le_max_left _ _),le_max_of_le_right ?_⟩⟩
    have hs : ‖slow M P u t‖ ≤ ‖P‖ * R :=
      (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.bound t hm) (norm_nonneg P))
    have hv : ‖v t‖ ≤ Z := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (p.bound t hm))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((i.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg i))) (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add (h.source (p.bound t hm)) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (A.range _).1]
    exact mul_le_mul (A.range _).2 ((A.J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg A.J))) (norm_nonneg _) A.κnn
  have he : Transport q m 0 T u (A.drive u 0 n) := by
    rw [show A.drive u 0 n = A.drive u (A.θ ∘ slow M P u) (A.noise u) by
      funext t
      simp only [drive,driven,Pi.zero_apply,zero_smul,add_zero,n,v,slow,Function.comp_apply,
        add_assoc]]
    exact A.solves_iff.mp p.solves
  have eq := (D.project ht (fun _ _ => ⟨le_rfl,A.κnn⟩) continuousOn_const hn he).1
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (eq T ⟨ht,le_rfl⟩).1 (a := 0) left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  have hθ : Continuous A.θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K,r.Knn⟩) A.lip).continuous
  exact hθ.comp_continuousOn ((continuousOn_const.add hc).congr fun t hm => (eq t hm).2)

include h in
theorem equations (ht : 0 ≤ T) (p : A.Piece R 0 T u) :
    (∀ t ∈ Icc 0 T, IntervalIntegrable (D.rate u) volume 0 t ∧
      slow M P u t = slow M P u 0 + ∫ s in (0:ℝ)..t, D.rate u s) ∧
    L.Fast T (fun t => A.θ (slow M P u (T-t))) (fun t => A.noise u (T-t))
      (reversePath r M A.retract T u).z :=
  D.project ht (fun _ _ => A.range _) (D.damping_continuous h ht p) ⟨max R h.budget, fun t ht' =>
    ⟨(p.bound t ht').trans (le_max_left _ _),
      (h.source (p.bound t ht')).trans (le_max_right _ _)⟩⟩ (A.solves_iff.mp p.solves)

/- Estimate from time zero even when the piece was constructed by gluing. -/
include h in
theorem decay (ht : 0 ≤ T) (p : A.Piece R 0 T u) (t : ℝ) (ht' : t ∈ Icc 0 T) :
    ‖fast M i P (u t)‖ ≤
      r.C * (Real.exp (-r.ν * t) * ‖fast M i P (u 0)‖ + h.budget) := by
  have hf := (D.equations h ht p).2
  have hz := L.fastZero hf (fun _ _ => (A.range _).1)
  have he := L.fastEstimate hf hz (T-t) ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩
    h.budget h.budget_nn
  simp only [Pi.zero_apply, dist_zero_right, dist_self, zero_mul, add_zero] at he
  have hh := he (by
    intro s hs
    have hex : Real.exp (-r.ν * (s - (T-t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (r.μpos.le.trans r.fast)) (sub_nonneg.mpr hs.1))
    exact (mul_le_of_le_one_left (norm_nonneg _) hex).trans
      (h.source (p.bound (T-s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht'.2]⟩)))
  simp only [reversePath, sub_sub_cancel, sub_self] at hh
  exact hh

include h in
theorem small (ht : 0 ≤ T) (p : A.Piece R 0 T u) (h₀ : ‖fast M i P (u 0)‖ ≤ d)
    (t : ℝ) (ht' : t ∈ Icc 0 T) : ‖fast M i P (u t)‖ ≤ r.δ := by
  have hex : Real.exp (-r.ν*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r.μpos.le.trans r.fast)) ht'.1)
  exact (D.decay h ht p t ht').trans ((mul_le_mul_of_nonneg_left
    (add_le_add_left ((mul_le_of_le_one_left (norm_nonneg _) hex).trans h₀) _) r.Cpos.le).trans
      h.fast_le)


def speed (R budget : ℝ) := (‖D.B‖ + A.κ) * (‖P‖ * R) + ‖D.πs‖ * budget

include h in
theorem speed_bound (p : A.Piece R 0 T u) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖D.rate u t‖ ≤ D.speed R h.budget := by
  have hp : ‖slow M P u t‖ ≤ ‖P‖ * R :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (p.bound t ht) (norm_nonneg _))
  unfold speed
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (D.B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  · rw [norm_smul, Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (A.range _).1]
    exact mul_le_mul (A.range _).2 hp (norm_nonneg _) A.κnn
  · exact (D.πs.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (h.source (p.bound t ht)) (norm_nonneg _))

include h in
theorem ac (ht : 0 ≤ T) (p : A.Piece R 0 T u) :
    AbsolutelyContinuousOnInterval (slow M P u) 0 T := by
  have eq := (D.equations h ht p).1
  have hn := (norm_nonneg _).trans (D.speed_bound h p 0 ⟨le_rfl,ht⟩)
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨D.speed R h.budget,hn⟩)
  rw [uIcc_of_le ht]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, Real.dist_eq, (eq x hx).2, (eq y hy).2, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (eq x hx).1 (eq y hy).1]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun z hz =>
    D.speed_bound h p z (uIcc_subset_Icc hy hx (uIoc_subset_uIcc hz))

include h in
theorem continuous (ht : 0 ≤ T) (p : A.Piece R 0 T u) :
    ContinuousOn (slow M P u) (Icc 0 T) := by
  simpa only [uIcc_of_le ht] using (D.ac h ht p).continuousOn

variable [CompleteSpace E]
include h in
theorem derivative (ht : 0 ≤ T) (p : A.Piece R 0 T u) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt (slow M P u) (D.rate u t) t := by
  have eq := (D.equations h ht p).1
  have hi := (eq T ⟨ht,le_rfl⟩).1.ae_hasDerivAt_integral
  rw [uIcc_of_le ht] at hi
  filter_upwards [hi, volume.ae_ne (0:ℝ), volume.ae_ne T] with t h₁ h₂ h₃
  intro hmem
  refine ((h₁ hmem 0 ⟨le_rfl,ht⟩).const_add (slow M P u 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hmem.1 (Ne.symm h₂))
    (lt_of_le_of_ne hmem.2 h₃)] with x hx
  exact (eq x hx).2

omit [CompleteSpace E] in
include h in
theorem outward (p : A.Piece R 0 T u) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hx : 2*r.δ ≤ ‖slow M P u t‖) :
    ‖slow M P u t‖ ^ 2 ≤ ⟪slow M P u t, D.rate u t⟫ := by
  let x := slow M P u t
  let y := D.πs (A.noise u t)
  have hy : ‖y‖ ≤ ‖x‖ := (D.πs.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (h.source (p.bound t ht)) (norm_nonneg _)).trans
      (h.small.trans hx))
  have hh : -⟪y,x⟫ ≤ ‖x‖ ^ 2 := by
    rw [sq]
    exact (neg_le_abs _).trans ((Real.norm_eq_abs _).ge.trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))))
  change ‖x‖ ^ 2 ≤ ⟪x, D.B x + A.θ x • x + y⟫
  rw [real_inner_comm, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, A.on _ hx]
  nlinarith only [D.adapted x,hh]

include h in
theorem growth (ht : 0 ≤ T) (p : A.Piece R 0 T u) :
    Positive.RadialGrowth (slow M P u) T (2*r.δ) (4*r.δ) := by
  apply Positive.RadialGrowth.of_ac (D.ac h ht p)
  filter_upwards [D.derivative h ht p] with t hd
  intro hmem hx
  rw [(hd hmem).norm_sq.deriv]
  exact mul_le_mul_of_nonneg_left (D.outward h p t hmem hx.1) (by norm_num)


end Split

theorem transport_iff (ht : 0 ≤ T) (he : EqOn H K (Icc 0 T)) :
    Transport q m 0 T u H ↔ Transport q m 0 T u K :=
  ⟨fun h => h.restrict le_rfl ht le_rfl (fun _ _ => rfl) he,
    fun h => h.restrict le_rfl ht le_rfl (fun _ _ => rfl) he.symm⟩

theorem Split.modified_iff (D : A.Split L) (ht : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, ‖slow M P u t‖ ≤ 3*r.δ)
    (hz : ∀ t ∈ Icc 0 T, ‖fast M i P (u t)‖ ≤ r.δ) :
    A.Solves 0 T u ↔ modified L M A.retract T u := by
  let p := reversePath r M A.retract T u
  let n := fun t => L.forcing p.x p.z (T-t)
  have hn : EqOn (A.noise u) n (Icc 0 T) := by
    intro t ht'
    have hh : ‖p.z (T-t)‖ ≤ r.δ := by
      simp only [p, reversePath, sub_sub_cancel]
      exact hz t ht'
    dsimp only [n, Graph.System.forcing]
    rw [D.N_eq _ _ hh]
    have ht'' : ‖P (u t-M)‖ ≤ 3*r.δ := hx t ht'
    simp only [p, reversePath, sub_sub_cancel, clip_of_le ht'', ExactFluid.Manifold.residual, noise]
    congr 1
    abel
  have hn' (t : ℝ) (ht' : t ∈ Icc 0 T) : ‖n t‖ ≤ r.ε * r.δ := by
    apply L.source
    simp only [p,reversePath,sub_sub_cancel]
    exact hz t ht'
  have hd := D.disk ht hx hz n hn' hn
  dsimp only at hd
  rw [A.solves_iff, transport_iff (H := A.drive u (A.θ ∘ slow M P u) (A.noise u))
    (K := A.drive u (A.θ ∘ slow M P u) n) ht
    (by intro x h; unfold drive; rw [hn h]), hd]
  simp only [n, sub_sub_cancel]
  rfl

theorem Split.projects (D : A.Split L) (h : A.Sizes D.πs R d)
    (ht : 0 ≤ T) (p : A.Piece R 0 T u) (h₀ : ‖fast M i P (u 0)‖ ≤ d) :
    Projects L M A.retract T u := by
  intro b hb hx
  exact (D.modified_iff hb.1 hx (fun t ht' => D.small h ht p h₀ t ⟨ht'.1,ht'.2.trans hb.2⟩)).mp
    (p.restrict rfl hb.1 hb.2 (fun _ _ => rfl)).solves

theorem characteristic_iff (A : Model q m M i P r) :
    CharacteristicOn q T u ↔ Transport q m 0 T u (fun t => A.Q (u t) (u t)) := by
  have hzero (z : Phase) : flow 0 z = z := by simp [flow, SlowGas.travel_zero]
  constructor
  · rintro ⟨f, hf, hu, he⟩
    let j : Rep := fun s z =>
      collision (fun w => f s (z.1,w)) (fun w => f s (z.1,w)) z.2
    refine ⟨f, j, hf, ?_, hu, fun t ht => ?_, ?_⟩
    · exact SlowGas.collision_measurable (fun p : ℝ × Phase => fun w => f p.1 (p.2.1,w))
        (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
        (fun p => p.2.2) measurable_snd.snd
    · filter_upwards [A.collisionLaw _ (f t) (hf.comp (measurable_const.prodMk measurable_id))
        (hu t ht)] with z hz using hz.symm
    filter_upwards [he] with z hz
    intro t ht
    rw [hzero]
    exact hz t ht
  · rintro ⟨f, j, hf, hj, hu, hh, he⟩
    have hm : MeasurableSet {p : ℝ × Phase | j p.1 (flow p.1 p.2) = SlowGas.rhs f p.2 p.1} :=
      measurableSet_eq_fun (hj.comp (measurable_fst.prodMk SlowGas.measurable_flow))
        (SlowGas.rhs_measurable hf)
    have hk : ∀ᵐ z : Phase, (fun s => j s (flow s z)) =ᵐ[volume.restrict (Icc 0 T)]
        SlowGas.rhs f z := by
      refine (Measure.ae_ae_comm (p := fun s z => j s (flow s z) = SlowGas.rhs f z s) hm).mp ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hl := A.collisionLaw _ (f s) (hf.comp (measurable_const.prodMk measurable_id)) (hu s hs)
      filter_upwards [(flow_preserves s).quasiMeasurePreserving.ae (hh s hs),
        (flow_preserves s).quasiMeasurePreserving.ae hl] with z hz hw
      exact hz.trans hw
    refine ⟨f, hf, hu, ?_⟩
    filter_upwards [he, hk] with z hz hw
    intro t ht
    have e : (fun s => j s (flow s z)) =ᵐ[volume.restrict (uIoc 0 t)] SlowGas.rhs f z := by
      rw [uIoc_of_le ht.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0:ℝ) t ⊆ Icc 0 T from fun _ hs => ⟨hs.1.le,hs.2.trans ht.2⟩) hw
    have hv := (hz t ht).2
    rw [hzero, intervalIntegral.integral_congr_ae_restrict e] at hv
    exact ⟨(hz t ht).1.congr_ae e, hv⟩

theorem Split.reduction (D : A.Split L) : Reduction q M A.retract L := by
  intro T hT u hx hz
  rw [← D.modified_iff hT (fun t ht => (hx t ht).trans (delta_le_radius _)) hz,
    A.characteristic_iff]
  apply transport_iff hT
  intro t ht
  simp only [Function.comp_apply, force, A.off _ (hx t ht), zero_smul, add_zero]


end Model
end ExactFluid.PositiveFlow
end
