-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib
public import ExactFluid.Coordinates
public import ExactFluid.Graph
public import ExactFluid.GraphRate
public import ExactFluid.Positive

@[expose] public section

noncomputable section
namespace ExactFluid.Manifold

/-! # The kinetic manifold, Theorem 2.1 (i), (ii), (iv)

The slow parameter lives in the closed ball of radius 3δ. We use age t
in Graph.Path, physical forward time in Orbit and the shooting problem.
The fast coordinate lies in the kernel of the actual projection on Gas.

Use theorem_2_1 for the construction from finite forced solvers, or
of_lifespans to supply one local continuation family for positivity and
invariance. The variant of_velocity_decay obtains the tail bound from the
weighted slow inclusion. All three return Conclusions for a global map h.
For tracking use Conclusions.signed, Conclusions.signed_solution and
Conclusions.backward. The exposed Lipschitz constant is r.factor.
-/

open ExactFluid.Graph Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {r : Rates}

abbrev Disk (E : Type) [NormedAddCommGroup E] (r : Rates) :=
  Positive.Disk E (3 * r.δ)

abbrev Fast (P : Gas →L[ℝ] E) := ↥P.ker

omit [InnerProductSpace ℝ E] in
theorem disk_bound (x : Disk E r) : ‖x.val‖ ≤ 3 * r.δ := Positive.disk_norm x

omit [InnerProductSpace ℝ E] in
theorem diameter (x y : Disk E r) : dist x y ≤ 6 * r.δ := by
  change dist x.val y.val ≤ _
  apply (dist_le_norm_add_norm _ _).trans
  linarith only [disk_bound x, disk_bound y]

theorem radius_pos (r : Rates) : 0 < 3 * r.δ := mul_pos (by norm_num) r.δpos

/-- Radial projection, including the boundary. -/
def clip (r : Rates) (x : E) : Disk E r :=
  ⟨if ‖x‖ ≤ 3 * r.δ then x else ((3 * r.δ) / ‖x‖) • x, by
    rw [Metric.mem_closedBall, dist_zero_right]
    split
    · assumption
    · rename_i h
      have hr := radius_pos r
      have hx := hr.trans (lt_of_not_ge h)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx.le),
        div_mul_cancel₀ _ hx.ne']⟩

@[simp] theorem clip_of_le {x : E} (hx : ‖x‖ ≤ 3 * r.δ) : (clip r x).val = x :=
  by simp [clip, hx]

@[simp] theorem clip_disk (x : Disk E r) : clip r x.val = x :=
  Subtype.ext (clip_of_le (disk_bound x))

@[simp] theorem clip_zero (r : Rates) : (clip r (0 : E)).val = 0 :=
  clip_of_le (by rw [norm_zero]; exact (radius_pos r).le)

theorem clip_variational (r : Rates) (x : E) (y : Disk E r) :
    ⟪x - (clip r x).val, y.val - (clip r x).val⟫ ≤ 0 := by
  by_cases h : ‖x‖ ≤ 3 * r.δ
  · simp [clip_of_le h]
  have hr := radius_pos r
  have hx := hr.trans (lt_of_not_ge h)
  let c := 3 * r.δ / ‖x‖
  have hc : c * ‖x‖ = 3 * r.δ := div_mul_cancel₀ _ hx.ne'
  have hc1 : c ≤ 1 := (div_le_one hx).mpr (lt_of_not_ge h).le
  have he : (clip r x).val = c • x := by simp [clip, h, c]
  rw [he, show x - c • x = (1 - c) • x by rw [sub_smul, one_smul],
    real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc1)
  apply sub_nonpos.mpr
  calc
    _ ≤ ‖x‖ * ‖y.val‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (3 * r.δ) := mul_le_mul_of_nonneg_left (disk_bound y) hx.le
    _ = _ := by rw [← hc]; ring

theorem clip_lipschitz (r : Rates) : LipschitzWith 1 (clip (E := E) r) := by
  apply LipschitzWith.mk_one
  intro x y
  let p := (clip r x).val
  let q := (clip r y).val
  change dist p q ≤ dist x y
  rw [dist_eq_norm, dist_eq_norm]
  have h₁ : ⟪x - p, q - p⟫ ≤ 0 := clip_variational r x (clip r y)
  have h₂ : ⟪y - q, p - q⟫ ≤ 0 := clip_variational r y (clip r x)
  have h₃ := real_inner_le_norm (x - y) (p - q)
  have h₄ := real_inner_self_eq_norm_sq (p - q)
  rw [← neg_sub p q, inner_neg_right, inner_sub_left] at h₁
  rw [inner_sub_left] at h₂ h₃ h₄
  by_cases h : ‖p - q‖ = 0
  · rw [h]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  linarith only [h₁, h₂, h₃, h₄]

/-- Isometric slow action induced by a spatial translation. -/
def diskAction (A : E →ₗᵢ[ℝ] E) (x : Disk E r) : Disk E r :=
  ⟨A x.val, by rw [Metric.mem_closedBall, dist_zero_right, A.norm_map]; exact disk_bound x⟩

theorem clip_action (r : Rates) (A : E →ₗᵢ[ℝ] E) (x : E) :
    clip r (A x) = diskAction A (clip r x) := by
  apply Subtype.ext
  simp only [clip, diskAction, A.norm_map]
  split <;> simp

variable {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}

/-- Extend the graph to all of E while keeping the fast projection zero. -/
def extend (g : Disk E r → Fast P) (x : E) : Gas := (g (clip r x)).val

theorem extend_kernel (g : Disk E r → Fast P) (x : E) : P (extend g x) = 0 :=
  (g (clip r x)).property

@[simp] theorem extend_disk (g : Disk E r → Fast P) (x : Disk E r) :
    extend g x.val = (g x).val := by simp [extend]

theorem extend_lipschitz {g : Disk E r → Fast P} {k : ℝ≥0} (hg : LipschitzWith k g) :
    LipschitzWith k (extend g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (hg.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left ((clip_lipschitz r).dist_le_mul x y |>.trans_eq
      (by simp)) k.coe_nonneg)

theorem coordinate (M : Gas) (hi : ∀ x, P (i x) = x) {h : E → Gas}
    (hk : ∀ x, P (h x) = 0) (x : E) : P (M + i x + h x - M) = x := by
  rw [add_assoc, add_sub_cancel_left, map_add, hi, hk, add_zero]

theorem mem_iff (hi : ∀ x, P (i x) = x) {h : E → Gas} (hk : ∀ x, P (h x) = 0)
    {v : Gas} {δ : ℝ} : v ∈ graphSet M i h δ ↔
    ‖P (v - M)‖ < δ ∧ v - M - i (P (v - M)) = h (P (v - M)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only
    rw [coordinate M hi hk, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
    simpa only [Metric.mem_ball, dist_zero_right, and_true] using hx
  · rintro ⟨hx, he⟩
    refine ⟨P (v - M), by rwa [Metric.mem_ball, dist_zero_right], ?_⟩
    dsimp only
    rw [← he]
    abel

/-! ## Time reversal and projection of the physical solutions -/

variable {S : Type} [NormedAddCommGroup S]

abbrev Dynamics (r : Rates) (P : Gas →L[ℝ] E) (S : Type) [NormedAddCommGroup S] :=
  Graph.System r (Disk E r) (Fast P) S

abbrev History (r : Rates) (P : Gas →L[ℝ] E) := Graph.Path (Disk E r) (Fast P)

variable {L : Dynamics r P S} {g : Disk E r → Fast P} {q : ℝ}

/-- Fast component of a perturbation. -/
def residual (hi : ∀ x, P (i x) = x) (f : Gas) : Fast P :=
  ⟨f - i (P f), by change P _ = 0; rw [map_sub, hi, sub_self]⟩

/-- End the interval at age zero. The clipping is inactive on confined paths. -/
def reversePath (r : Rates) (M : Gas) (hi : ∀ x, P (i x) = x)
    (T : ℝ) (v : ℝ → Gas) : History r P :=
  ⟨fun t => clip r (P (v (T-t) - M)), fun t => residual hi (v (T-t) - M)⟩

/-- Projected modified equation, without a size or sign requirement. -/
def modified (L : Dynamics r P S) (M : Gas) (hi : ∀ x, P (i x) = x)
    (T : ℝ) (v : ℝ → Gas) : Prop :=
  let p := reversePath r M hi T v
  L.Slow T p.x (L.forcing p.x p.z) ∧
    L.Fast T (L.θ ∘ p.x) (L.forcing p.x p.z) p.z

theorem segment_of_modified {hi : ∀ x, P (i x) = x} {T : ℝ} {v : ℝ → Gas}
    (hv : modified L M hi T v)
    (hb : ∀ t ∈ Icc 0 T, ‖v t - M - i (P (v t - M))‖ ≤ r.δ) :
    L.Segment T (reversePath r M hi T v) :=
  ⟨fun t ht => hb (T-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, hv.1, hv.2⟩

theorem reconstruct {hi : ∀ x, P (i x) = x} {T t : ℝ} {v : ℝ → Gas}
    (hb : ‖P (v (T-t) - M)‖ ≤ 3 * r.δ) :
    M + i ((reversePath r M hi T v).x t).val + ((reversePath r M hi T v).z t).val =
      v (T-t) := by
  simp only [reversePath, clip_of_le hb, residual]
  abel

/-- Transfer Lemma 2.5 to the actual norm and comparison interface for shooting. -/
theorem shooting_comparison (hg : L.Properties g) (M : Gas) (hi : ∀ x, P (i x) = x) :
    Positive.Comparison M i P (3 * r.δ) r.δ (modified L M hi)
      (fun x => M + i x + extend g x)
      (fun T => 4 * r.C * r.δ * Real.exp (-r.μ * T)) := by
  intro T hT v hv hb
  have h := hg.comparison hT.le (segment_of_modified hv (fun t ht => (hb t ht).2))
  dsimp only
  rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub]
  change dist (v (T - 0) - M - i (P (v (T - 0) - M))) (extend g (P (v (T - 0) - M))) ≤ _ at h
  rw [sub_zero, dist_eq_norm] at h
  exact h

abbrev Signed (q : ℝ) (G : Orbit) :=
  ∀ (s : ℝ≥0) (a : Box), characteristic q (translate a (tailOrbit G s))

def liftTime (G : Orbit) (t : ℝ) : Gas := G t.toNNReal

theorem liftTime_coe (G : Orbit) (t : ℝ≥0) : liftTime G t = G t := by simp [liftTime]

theorem delta_le_radius (r : Rates) : r.δ ≤ 3 * r.δ := by linarith [r.δpos]

/-- Splitting the signed characteristic equation inside the cutoff. Only
projects actual confined solutions, independently of any graph. -/
def Splits (q : ℝ) (M : Gas) (hi : ∀ x, P (i x) = x) (L : Dynamics r P S) : Prop :=
  ∀ G : Orbit, Signed q G → ∀ T : ℝ≥0,
    (∀ t ≤ T, ‖P (G t - M)‖ < r.δ) →
    (∀ t ≤ T, ‖G t - M - i (P (G t - M))‖ ≤ r.δ) →
      modified L M hi T (liftTime G)

theorem segment_of_signed {hi : ∀ x, P (i x) = x} (sp : Splits q M hi L)
    {G : Orbit} (hG : Signed q G) {T : ℝ≥0}
    (hx : ∀ t ≤ T, ‖P (G t - M)‖ < r.δ)
    (hz : ∀ t ≤ T, ‖G t - M - i (P (G t - M))‖ ≤ r.δ) :
    L.Segment T (reversePath r M hi T (liftTime G)) := by
  apply segment_of_modified (sp G hG T hx hz)
  intro t ht
  exact hz t.toNNReal (by exact_mod_cast (show (t.toNNReal : ℝ) ≤ (T : ℝ) by
    rw [Real.coe_toNNReal _ ht.1]; exact ht.2))

/-- An explicit uniform tube for the signed tracking partner. -/
def nearRadius (r : Rates) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) : ℝ :=
  r.δ / (1 + ‖P‖ + ‖i‖ * ‖P‖)

theorem nearRadius_pos (r : Rates) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) :
    0 < nearRadius r i P := div_pos r.δpos (by positivity)

theorem near_bounds {v : Gas} (h : dist v M < nearRadius r i P) :
    ‖P (v - M)‖ < r.δ ∧ ‖v - M - i (P (v - M))‖ ≤ r.δ := by
  rw [nearRadius, dist_eq_norm, lt_div_iff₀ (by positivity)] at h
  have hx := P.le_opNorm (v - M)
  have hv := norm_nonneg (v - M)
  have hP := mul_nonneg (norm_nonneg P) hv
  have hi := mul_nonneg (norm_nonneg i) hP
  constructor
  · linarith only [hx, hv, hi, h]
  · apply (norm_sub_le _ _).trans
    have hz := (i.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg i))
    linarith only [hz, hP, h]

theorem graph_at_old {hi : ∀ x, P (i x) = x} {G : Orbit} {T : ℝ≥0}
    (h0 : G 0 ∈ graphSet M i (extend g) r.δ) :
    (reversePath r M hi T (liftTime G)).z T =
      g ((reversePath r M hi T (liftTime G)).x T) := by
  have hh := ((mem_iff hi (extend_kernel g)).mp h0).2
  apply Subtype.ext
  simpa only [reversePath, sub_self, liftTime, Real.toNNReal_zero, residual, extend] using hh

theorem graph_at_new {hi : ∀ x, P (i x) = x} {G : Orbit} {T : ℝ≥0}
    (hx : ‖P (G T - M)‖ < r.δ)
    (hh : (reversePath r M hi T (liftTime G)).z 0 =
      g ((reversePath r M hi T (liftTime G)).x 0)) :
    G T ∈ graphSet M i (extend g) r.δ := by
  apply (mem_iff hi (extend_kernel g)).mpr
  refine ⟨hx, ?_⟩
  simpa only [reversePath, sub_zero, liftTime_coe, residual, extend] using
    congrArg Subtype.val hh

/-- Forward invariance for signed trajectories confined in the inner box. -/
theorem confined_forward {hi : ∀ x, P (i x) = x} (hg : L.Properties g) (join : L.Joins)
    (sp : Splits q M hi L) {G : Orbit} (hG : Signed q G)
    (h0 : G 0 ∈ graphSet M i (extend g) r.δ) {T : ℝ≥0}
    (hx : ∀ t ≤ T, ‖P (G t - M)‖ < r.δ)
    (hz : ∀ t ≤ T, ‖G t - M - i (P (G t - M))‖ ≤ r.δ) :
    G T ∈ graphSet M i (extend g) r.δ := by
  have hp := segment_of_signed sp hG hx hz
  exact graph_at_new (hi := hi) (hx T le_rfl)
    (hg.forward join hp (graph_at_old h0) ⟨le_rfl, T.coe_nonneg⟩)

/-- The sign of the candidate is unrestricted. The radius only depends on
the projection, inclusion and δ. -/
theorem signed_invariance {hi : ∀ x, P (i x) = x} (hg : L.Properties g) (join : L.Joins)
    (sp : Splits q M hi L) (G : Orbit)
    (hG : ∀ s a, characteristic q (translate a (tailOrbit G s)))
    (h0 : G 0 ∈ graphSet M i (extend g) r.δ)
    (hnear : ∀ t, dist (G t) M < nearRadius r i P) :
    onGraph (graphSet M i (extend g) r.δ) G :=
  fun _ => confined_forward hg join sp hG h0
    (fun t _ => (near_bounds (hnear t)).1) (fun t _ => (near_bounds (hnear t)).2)

/-! ## Maxwellians in the actual kinetic equation -/

theorem angular_probability : IsProbabilityMeasure uniformSphere := by
  have : NeZero (volume : Measure Velocity).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  unfold uniformSphere
  infer_instance

theorem collision_energy (v w u : Velocity) (σ : Direction) :
    let c := (1 / 2 : ℝ) • (v + w)
    let d := (‖v - w‖ / 2) • σ.val
    ‖c + d - u‖ ^ 2 + ‖c - d - u‖ ^ 2 = ‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 := by
  intro c d
  have hs : ‖σ.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using σ.property
  have hc : c - u = (1 / 2 : ℝ) • ((v - u) + (w - u)) := by unfold c; module
  have hd : ‖d‖ = ‖(v - u) - (w - u)‖ / 2 := by
    unfold d
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hs, mul_one, sub_sub_sub_cancel_right]
  rw [show c + d - u = c - u + d by abel, show c - d - u = c - u - d by abel,
    parallelogram_law_with_norm ℝ, hc, hd, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [parallelogram_law_with_norm ℝ (v - u) (w - u)]

theorem detailed_balance (m : Maxwell) (v w : Velocity) (σ : Direction) :
    let c := (1 / 2 : ℝ) • (v + w)
    let d := (‖v - w‖ / 2) • σ.val
    m.value (c+d) * m.value (c-d) = m.value v * m.value w := by
  intro c d
  let A := m.mass / (2 * Real.pi * m.temperature) ^ (3 / 2 : ℝ)
  have prod (a b : Velocity) : m.value a * m.value b = A^2 *
      Real.exp (-(‖a - m.mean‖^2 + ‖b - m.mean‖^2) / (2*m.temperature)) := by
    unfold Maxwell.value A
    rw [mul_mul_mul_comm, ← Real.exp_add, ← add_div, ← neg_add, ← sq]
  have he : ‖c+d-m.mean‖^2 + ‖c-d-m.mean‖^2 =
      ‖v-m.mean‖^2 + ‖w-m.mean‖^2 := collision_energy v w m.mean σ
  rw [prod, prod v w, he]

theorem collision_maxwell (m : Maxwell) (v : Velocity) : collision m.value m.value v = 0 := by
  have := angular_probability
  have point (w : Velocity) (σ : Direction) :
      let c := (1 / 2 : ℝ) • (v + w)
      let d := (‖v - w‖ / 2) • σ.val
      ‖v - w‖ * (m.value (c+d) * m.value (c-d) + m.value (c+d) * m.value (c-d)) =
        (‖v-w‖ * m.value w) * (2 * m.value v) := by
    dsimp only
    have h := detailed_balance m v w σ
    dsimp only at h
    rw [h]
    ring
  dsimp only [collision, gain, collisionRate]
  dsimp only at point
  simp_rw [point]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_mul_const]
  ring

theorem equilibrium_shift {m : Maxwell} (h : equilibrium q m M) (a : Box) :
    shift a M = M := by
  have he := (origin_preserves a).quasiMeasurePreserving.ae h
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving M (origin_preserves a), he, h] with z hz h₁ h₂
  have hb := Real.rpow_pos_of_pos (bracket_pos z.2) q
  have heq : M (origin a z) / (bracket z.2 ^ q) = M z / (bracket z.2 ^ q) :=
    h₁.trans h₂.symm
  exact hz.trans ((div_left_inj₀ hb.ne').mp heq)

theorem equilibrium_characteristic {m : Maxwell} (h : equilibrium q m M) :
    characteristic q (fun _ => M) := by
  refine ⟨fun _ z => m.value z.2, ?_, fun _ => h.mono (fun _ he => he.symm), ?_⟩
  · have hc : Continuous m.value := by unfold Maxwell.value; fun_prop
    exact (hc.comp (continuous_snd.comp continuous_snd)).measurable
  · filter_upwards with z
    intro T
    simp [collision_maxwell]

theorem equilibrium_signed {m : Maxwell} (h : equilibrium q m M) :
    Signed q (fun _ => M) := by
  intro s a
  change characteristic q (fun _ => shift a M)
  rw [equilibrium_shift h]
  exact equilibrium_characteristic h

theorem equilibrium_on_graph {hi : ∀ x, P (i x) = x} (hg : L.Properties g)
    (sp : Splits q M hi L) {v : Gas} {m : Maxwell} (hv : equilibrium q m v)
    (hne : dist v M < nearRadius r i P) :
    v ∈ graphSet M i (extend g) r.δ := by
  obtain ⟨hx, hz⟩ := near_bounds hne
  have hp : L.Past ⟨fun _ => clip r (P (v-M)), fun _ => residual hi (v-M)⟩ := by
    intro T hT
    have hseg := segment_of_signed sp (equilibrium_signed hv) (T := ⟨T,hT⟩)
      (fun _ _ => hx) (fun _ _ => hz)
    exact hseg
  have h := hg.equilibrium _ _ hp
  exact (mem_iff hi (extend_kernel g)).mpr ⟨hx, congrArg Subtype.val h.symm⟩

theorem extend_zero {hi : ∀ x, P (i x) = x} (hg : L.Properties g)
    (sp : Splits q M hi L) {m : Maxwell} (hm : equilibrium q m M) :
    extend g 0 = 0 := by
  have h := equilibrium_on_graph hg sp hm (by rw [dist_self]; exact nearRadius_pos _ _ _)
  have hz := ((mem_iff hi (extend_kernel g)).mp h).2
  simpa only [sub_self, map_zero] using hz.symm

/-! ## Tangency, from the local quadratic source and the two rates -/

/-- A quadratic estimate only inside the unmodified slow ball. -/
def Quadratic (L : Dynamics r P S) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Disk E r) (z : Fast P),
    ‖x.val‖ ≤ r.δ → ‖z‖ ≤ r.δ → ‖L.N x z‖ ≤ A * (‖x.val‖ + ‖z‖)^2

theorem quadratic_box (h : Quadratic L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Disk E r) (z : Fast P), ‖z‖ ≤ r.δ →
      ‖L.N x z‖ ≤ A * (‖x.val‖ + ‖z‖)^2 := by
  obtain ⟨C, hC, hn⟩ := h
  have hd := r.δpos
  have he := r.εnn
  refine ⟨max C (r.ε / r.δ), hC.trans (le_max_left _ _), ?_⟩
  intro x z hz
  rcases le_total ‖x.val‖ r.δ with hx | hx
  · exact (hn x z hx hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · apply (L.source _ _ hz).trans
    calc
      _ = r.ε / r.δ * r.δ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right _ _)
        (pow_le_pow_left₀ hd.le (hx.trans (le_add_of_nonneg_right (norm_nonneg z))) 2)
        (sq_nonneg _) (hC.trans (le_max_left _ _))

/-- The least upper bound of the scalar envelope in GraphRate.tangent. -/
def envelope (r : Rates) (x : ℝ) : ℝ :=
  ⨆ t : ℝ≥0, Real.exp (-r.ν * t) * (min (x * Real.exp (r.μ * t)) r.δ)^2

theorem envelope_le (r : Rates) {x B : ℝ}
    (h : ∀ t ≥ 0, Real.exp (-r.ν * t) * (min (x * Real.exp (r.μ * t)) r.δ)^2 ≤ B) :
    envelope r x ≤ B :=
  ciSup_le (fun t : ℝ≥0 => h t t.coe_nonneg)

theorem le_envelope (r : Rates) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    Real.exp (-r.ν * t) * (min (x * Real.exp (r.μ * t)) r.δ)^2 ≤ envelope r x := by
  unfold envelope
  refine le_ciSup (f := fun s : ℝ≥0 =>
    Real.exp (-r.ν * s) * (min (x * Real.exp (r.μ * s)) r.δ)^2) ?_ ⟨t, ht⟩
  refine ⟨r.δ ^ 2, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hm := le_min (mul_nonneg hx (Real.exp_pos (r.μ * (s : ℝ))).le) r.δpos.le
  have ht' : Real.exp (-r.ν * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (r.μpos.le.trans r.fast)) s.coe_nonneg)
  exact (mul_le_of_le_one_left (sq_nonneg _) ht').trans
    (pow_le_pow_left₀ hm (min_le_right _ _) 2)

theorem envelope_nonneg (r : Rates) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ envelope r x :=
  (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).trans (le_envelope r hx (t := 0) le_rfl)

theorem envelope_tangent (hgap : r.μ < r.ν) :
    Tendsto (fun x => envelope r x / x) (𝓝[>] 0) (𝓝 0) := by
  apply GraphRate.tangent _ r.μ r.ν r.δ r.μpos hgap r.δpos
  intro x hx B hB
  rw [abs_of_nonneg (envelope_nonneg r hx.le)]
  exact envelope_le r hB

theorem past_source_bound {p : History r P} (hp : L.Past p) {B : ℝ} (hb : 0 ≤ B)
    (hn : ∀ t ≥ 0, Real.exp (-r.ν * t) * ‖L.N (p.x t) (p.z t)‖ ≤ B) :
    ‖p.z 0‖ ≤ r.C * B := by
  have hlim : Tendsto (fun T => r.C * (Real.exp (-r.μ * T) * r.δ + B)) atTop (𝓝 (r.C * B)) := by
    simpa only [zero_mul, zero_add] using
      ((r.decay_tendsto.mul_const r.δ).add_const B).const_mul r.C
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hf := (hp T hT).fast
  have hz := L.fastZero hf (fun _ _ => L.θnn _)
  have h := L.fastEstimate hf hz 0 ⟨le_rfl, hT⟩ B hb
  simp only [Pi.zero_apply, dist_zero_right, sub_zero, dist_self, zero_mul, add_zero] at h
  apply (h (fun t ht => hn t ht.1)).trans
  have hd := r.decay_le (t := 0) hT
  rw [sub_zero, mul_zero, Real.exp_zero, mul_one] at hd
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul hd ((hp T hT).bound T ⟨hT, le_rfl⟩) (norm_nonneg _) (Real.exp_pos _).le) B)
    r.Cpos.le

def zeroHistory (r : Rates) (P : Gas →L[ℝ] E) : History r P :=
  ⟨fun _ => clip r 0, fun _ => 0⟩

theorem zero_past {hi : ∀ x, P (i x) = x} (sp : Splits q M hi L)
    {m : Maxwell} (hm : equilibrium q m M) : L.Past (zeroHistory r P) := by
  intro T hT
  have h := segment_of_signed sp (equilibrium_signed hm) (T := ⟨T,hT⟩)
    (fun _ _ => by simpa using r.δpos) (fun _ _ => by simpa using r.δpos.le)
  have he : reversePath r M hi T (liftTime (fun _ => M)) = zeroHistory r P := by
    have he0 : residual hi 0 = 0 := by apply Subtype.ext; simp [residual]
    simp [reversePath, zeroHistory, liftTime, he0]
  rw [← he]
  exact h

theorem past_size (hs : r.Small) {p : History r P} (hp : L.Past p)
    (hzero : L.Past (zeroHistory r P)) {t : ℝ} (ht : 0 ≤ t) :
    ‖(p.x t).val‖ + ‖p.z t‖ ≤
      4 * min (‖(p.x 0).val‖ * Real.exp (r.μ * t)) r.δ := by
  have h := hp.error_le hzero hs ht
  change dist (p.x t).val (clip r (0:E)).val + dist (p.z t) 0 ≤
    2 * dist (p.x 0).val (clip r (0:E)).val * Real.exp (r.μ * t) at h
  rw [clip_zero, dist_zero_right, dist_zero_right, dist_zero_right] at h
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · linarith only [h, norm_nonneg (p.x t).val, norm_nonneg (p.z t)]
  · linarith only [disk_bound (p.x t), (hp t ht).bound t ⟨ht, le_rfl⟩]

theorem envelope_bound (hs : r.Small) (hg : L.Properties g) (hzero : L.Past (zeroHistory r P))
    (hq : Quadratic L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 3 * r.δ →
      ‖extend g x‖ ≤ C * envelope r ‖x‖ := by
  obtain ⟨A, hA, hn⟩ := quadratic_box hq
  have := r.Cpos
  refine ⟨r.C * (A * 16), by positivity, ?_⟩
  intro x hx
  obtain ⟨p, hp, he, hz, _⟩ := hg.backward (clip r x)
  have hx0 : (p.x 0).val = x := by rw [he, clip_of_le hx]
  change ‖g (clip r x)‖ ≤ _
  rw [← hz, mul_assoc r.C]
  apply past_source_bound hp (mul_nonneg (by positivity) (envelope_nonneg r (norm_nonneg _)))
  intro t ht
  have hsize := past_size hs hp hzero ht
  rw [hx0] at hsize
  have hr := hn (p.x t) (p.z t) ((hp t ht).bound t ⟨ht, le_rfl⟩)
  calc
    _ ≤ Real.exp (-r.ν*t) * (A * (4 * min (‖x‖ * Real.exp (r.μ*t)) r.δ)^2) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hsize 2) hA)) (Real.exp_pos _).le
    _ = A * 16 * (Real.exp (-r.ν*t) * (min (‖x‖ * Real.exp (r.μ*t)) r.δ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_envelope r (norm_nonneg _) ht) (by positivity)

theorem tangency (hs : r.Small) (hgap : r.μ < r.ν) (hg : L.Properties g)
    (hzero : L.Past (zeroHistory r P)) (hq : Quadratic L) (h0 : extend g 0 = 0) :
    Asymptotics.IsLittleO (𝓝 (0 : E)) (extend g) (fun x => x) := by
  obtain ⟨C, _, hc⟩ := envelope_bound hs hg hzero hq
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun x => C * (envelope r x / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (envelope_tangent hgap).const_mul C
  obtain ⟨d, hd, he⟩ := Metric.mem_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hε))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hd, Metric.ball_mem_nhds (0 : E) (radius_pos r)]
    with x hx hx'
  rw [Metric.mem_ball, dist_zero_right] at hx hx'
  by_cases h : x = 0
  · simp [h, h0]
  have hp := norm_pos_iff.mpr h
  have ht' : C * (envelope r ‖x‖ / ‖x‖) < ε :=
    he (show ‖x‖ ∈ Metric.ball (0:ℝ) d ∩ Ioi 0 from
      ⟨by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hp.le] using hx, hp⟩)
  rw [← mul_div_assoc] at ht'
  exact (hc x hx'.le).trans ((div_lt_iff₀ hp).mp ht').le

/-! ## Positivity by shooting and translation symmetry -/

/-- Clipping estimates on the enlarged ball and the forward continuation
input to shooting. No family of graph states appears in these assumptions. -/
def Shooting (M : Gas) (hi : ∀ x, P (i x) = x) (L : Dynamics r P S) : Prop :=
  Positive.Brouwer E 1 ∧ ∃ (η d : ℝ) (k : ℝ≥0),
    (∀ x ∈ Metric.closedBall (0 : E) (4*r.δ), ‖(M + i x)⁻‖ ≤ η) ∧
    LipschitzOnWith k (fun x => (M + i x)⁻) (Metric.closedBall 0 (4*r.δ)) ∧
    ‖P‖₊ * k < 1 ∧ ‖P‖ * η ≤ 4*r.δ - 3*r.δ ∧ η + ‖i‖ * (‖P‖ * η) ≤ d ∧
    ∀ T > (0 : ℝ), ∃ flow, Positive.Forward M i P (Ici 0) (3*r.δ) d r.δ T
      (modified L M hi) flow

theorem positive_on_disk [FiniteDimensional ℝ E] {hi : ∀ x, P (i x) = x}
    (hg : L.Properties g) (shoot : Shooting M hi L) {x : E} (hx : ‖x‖ < 3 * r.δ) :
    nonnegative (M + i x + extend g x) := by
  obtain ⟨hB, η, d, k, hη, hl, hk, hsize, hd, hf⟩ := shoot
  have h := Positive.graph_positive M i P hi (extend g) (radius_pos r) (by linarith [r.δpos])
    (hB.of_unit (radius_pos r)) hη hl hk hsize hd hf (shooting_comparison hg M hi) r.μpos hx
  exact (Lp.coeFn_nonneg _).mpr h

theorem graph_nonnegative [FiniteDimensional ℝ E] {hi : ∀ x, P (i x) = x}
    (hg : L.Properties g) (shoot : Shooting M hi L) :
    ∀ v ∈ graphSet M i (extend g) r.δ, nonnegative v := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact positive_on_disk hg shoot (hx.trans_le (delta_le_radius r))

/-- Restriction of the physical translation to the fast kernel. -/
def fastShift (a : Box) (A : E →ₗᵢ[ℝ] E)
    (hp : ∀ f, P (shift a f) = A (P f)) (z : Fast P) : Fast P :=
  ⟨shift a z.val, by
    change P (shift a z.val) = 0
    rw [hp, show P z.val = 0 from z.property, map_zero]⟩

/-- Translation covariance of the kinetic splitting and the projected
equations. The symmetry concerns arbitrary finite solution segments. -/
structure Translations (i : E →L[ℝ] Gas) (L : Dynamics r P S)
    (A : Box → E →ₗᵢ[ℝ] E) : Prop where
  include_map : ∀ a x, shift a (i x) = i (A a x)
  project : ∀ a f, P (shift a f) = A a (P f)
  equations : ∀ a, L.Symmetry (diskAction (A a)) (fastShift a (A a) (project a))

variable {A : Box → E →ₗᵢ[ℝ] E}

theorem shift_extend (hg : L.Properties g) (sym : Translations i L A) (a : Box) (x : E) :
    extend g (A a x) = shift a (extend g x) := by
  unfold extend
  rw [clip_action, hg.equivariant (sym.equations a)]
  rfl

theorem graph_translation {m : Maxwell} (hm : equilibrium q m M)
    (hg : L.Properties g) (sym : Translations i L A) :
    translationInvariant (graphSet M i (extend g) r.δ) := by
  rintro a _ ⟨x, hx, rfl⟩
  refine ⟨A a x, ?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right, LinearIsometry.norm_map] using hx
  · dsimp only
    rw [map_add, map_add, equilibrium_shift hm, sym.include_map, shift_extend hg sym]

/-! ## Continuation for the original equation -/

/-- A short-time a priori estimate for nonnegative bounded solutions.
It is used at each restart. It is uniform over the indicated initial box
and does not require the fast norm to be continuous in time. -/
def ShortControl (q : ℝ) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (r : Rates) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∀ G : Orbit, solution q G →
    ‖G 0 - M - i (P (G 0 - M))‖ ≤ r.radius →
    ∀ T ≤ τ, (∀ t ≤ T, ‖P (G t - M)‖ < r.δ) → ‖G T - M - i (P (G T - M))‖ ≤ r.δ

theorem fast_of_mem {hi : ∀ x, P (i x) = x} (hg : L.Properties g) {v : Gas}
    (hv : v ∈ graphSet M i (extend g) r.δ) :
    ‖v - M - i (P (v - M))‖ ≤ r.radius := by
  rw [((mem_iff hi (extend_kernel g)).mp hv).2]
  exact hg.small (clip r (P (v - M)))

/-- Apply a fixed time step in NNReal, with a possibly shorter last step. -/
theorem continue_steps {τ : ℝ≥0} (hτ : 0 < τ) {Q : ℝ≥0 → Prop} {T : ℝ≥0}
    (h0 : Q 0) (step : ∀ s ≤ T, Q s → ∀ u ≤ τ, s + u ≤ T → Q (s + u)) : Q T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T / τ)
  have aux : ∀ k : ℕ, ∀ t ≤ T, t ≤ (k : ℝ≥0) * τ → Q t := by
    intro k
    induction k with
    | zero =>
      intro t _ ht
      have ht' : t = 0 := by simpa using ht
      rwa [ht']
    | succ k ih =>
      intro t ht h
      let s := (k : ℝ≥0) * τ
      rcases le_total t s with he | he
      · exact ih _ ht he
      have hu : t - s ≤ τ := by
        rw [tsub_le_iff_right, add_comm]
        simpa only [Nat.cast_succ, add_mul, one_mul] using h
      have hs := he.trans ht
      have hh := step s hs (ih s hs le_rfl) (t-s) hu (by rwa [add_tsub_cancel_of_le he])
      rwa [add_tsub_cancel_of_le he] at hh
  exact aux n T le_rfl ((div_lt_iff₀ hτ).mp hn).le

/-- Part (ii) up to any time through which the slow parameter stays in the
open δ-ball. -/
theorem continuation {hi : ∀ x, P (i x) = x} (hg : L.Properties g) (join : L.Joins)
    (sp : Splits q M hi L) (short : ShortControl q M i P r)
    {G : Orbit} (hG : solution q G) (h0 : G 0 ∈ graphSet M i (extend g) r.δ)
    {T : ℝ≥0} (hx : ∀ t ≤ T, ‖P (G t - M)‖ < r.δ) :
    G T ∈ graphSet M i (extend g) r.δ := by
  obtain ⟨τ, hτ, bound⟩ := short
  apply continue_steps (Q := fun t => G t ∈ graphSet M i (extend g) r.δ) hτ h0
  intro s _ hs u hu hsu
  have hF := hG.restart s
  have hs0 : tailOrbit G s 0 ∈ graphSet M i (extend g) r.δ := by simpa [tailOrbit]
  have hx' : ∀ t ≤ u, ‖P (tailOrbit G s t - M)‖ < r.δ :=
    fun t ht => hx _ ((add_le_add_right ht s).trans hsu)
  exact confined_forward hg join sp hF.2.2 hs0 hx'
    (fun t ht => bound _ hF (fast_of_mem (hi := hi) hg hs0) t (ht.trans hu)
      (fun w hw => hx' w (hw.trans ht)))

/-- A quantitative consequence of companion stability. The solution from
each nonnegative small datum is global, unique in the solution class, and
uniformly bounded by a constant times its initial distance from M. -/
def Stable (q : ℝ) (M : Gas) : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ v : Gas, nonnegative v → dist v M < ρ →
    ∃ G : Orbit, solution q G ∧ G 0 = v ∧ (∀ t, dist (G t) M ≤ C * dist v M) ∧
      ∀ H : Orbit, solution q H → H 0 = v → H = G

theorem Global.stays {U : Set Gas} (h : Global q M U) :
    ∃ ρ > (0:ℝ), ∀ G : Orbit, solution q G → G 0 ∈ U → dist (G 0) M < ρ → onGraph U G := by
  obtain ⟨ρ, hρ, h⟩ := h
  refine ⟨ρ, hρ, ?_⟩
  intro G hG h0 hr
  obtain ⟨H, _, _, hh, hu⟩ := h (G 0) h0 hr
  rwa [hu _ hG rfl]

theorem global_near [FiniteDimensional ℝ E] {hi : ∀ x, P (i x) = x}
    (hg : L.Properties g) (join : L.Joins) (sp : Splits q M hi L)
    (shoot : Shooting M hi L) (st : Stable q M) : Global q M (graphSet M i (extend g) r.δ) := by
  obtain ⟨ρ, C, hρ, hC, hs⟩ := st
  refine ⟨min ρ (nearRadius r i P / C), lt_min hρ (div_pos (nearRadius_pos _ _ _) hC), ?_⟩
  intro v hv hnear
  obtain ⟨hr, hc⟩ := lt_min_iff.mp hnear
  obtain ⟨G, hG, h0, hb, hu⟩ := hs v (graph_nonnegative hg shoot v hv) hr
  have hsmall : C * dist v M < nearRadius r i P := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hc
  exact ⟨G, hG, h0, signed_invariance hg join sp G hG.2.2 (by rwa [h0])
    (fun t => (hb t).trans_lt hsmall), hu⟩

/-! ## Backwards bound for two trajectories on the graph -/

theorem slow_backwards (hs : r.Small) (hg : L.Properties g)
    {T : ℝ} (hT : 0 ≤ T) {p q' : History r P} (hp : L.Segment T p) (hq : L.Segment T q')
    (ep : ∀ t ∈ Icc 0 T, p.z t = g (p.x t)) (eq : ∀ t ∈ Icc 0 T, q'.z t = g (q'.x t)) :
    dist (p.x T) (q'.x T) ≤ 2 * dist (p.x 0) (q'.x 0) * Real.exp (r.μ * T) := by
  let w := fun t => Real.exp (-r.μ*t) * dist (p.x t) (q'.x t)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : w t ≤ 6 * r.δ := by
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r.μpos.le) ht.1)
    exact (mul_le_of_le_one_left dist_nonneg he).trans (L.diam _ _)
  have hsm : 4 * r.slowGain < 1 := by unfold Rates.Small at hs; linarith [r.fastGain_nn]
  have hw (t : ℝ) (_ : t ∈ Icc 0 T) : 0 ≤ w t := mul_nonneg (Real.exp_pos _).le dist_nonneg
  have hb' := Graph.absorb (I := Icc 0 T) (w := w) (d := 0) (b := dist (p.x 0) (q'.x 0)) ⟨0, le_rfl, hT⟩
    hw hb hsm
  rw [← discounted_le_iff]
  suffices h : ∀ t ∈ Icc 0 T, w t ≤ 2 * dist (p.x 0) (q'.x 0) + 2 * r.slowGain * 0 by
    simpa only [mul_zero, add_zero] using h T ⟨hT, le_rfl⟩
  apply hb'
  intro A ha hA t ht
  have he := r.εnn
  have step : ∀ s ∈ Icc 0 t,
      dist (L.forcing p.x p.z s) (L.forcing q'.x q'.z s) ≤
        r.ε * (2*A) * Real.exp (r.μ*s) := by
    intro s hst
    have hst' : s ∈ Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
    apply (L.sourceLip _ _ _ _ (hp.bound s hst') (hq.bound s hst')).trans
    rw [ep s hst', eq s hst', mul_assoc r.ε]
    apply mul_le_mul_of_nonneg_left _ he
    have hlip : dist (g (p.x s)) (g (q'.x s)) ≤ dist (p.x s) (q'.x s) :=
      (hg.lip.dist_le_mul _ _).trans (mul_le_of_le_one_left dist_nonneg (r.factor_lt_one hs).le)
    linarith only [hlip, discounted_le_iff.mp (hA s hst')]
  apply (Graph.System.slow_response hp.slow hq.slow ht (D := r.ε * (2*A))
    (by positivity) step).trans
  unfold Rates.slowGain
  exact le_of_eq (by ring)

theorem dist_graph (hs : r.Small) (hg : L.Properties g) (hi : ∀ x, P (i x) = x)
    {v w : Gas} (hv : v ∈ graphSet M i (extend g) r.δ)
    (hw : w ∈ graphSet M i (extend g) r.δ) :
    dist v w ≤ (‖i‖ + 1) * dist (P (v-M)) (P (w-M)) := by
  obtain ⟨x, _, rfl⟩ := hv
  obtain ⟨y, _, rfl⟩ := hw
  dsimp only
  rw [coordinate M hi (extend_kernel g), coordinate M hi (extend_kernel g), dist_eq_norm,
    add_sub_add_comm, add_sub_add_left_eq_sub, ← map_sub, add_mul, one_mul, dist_eq_norm]
  have he : dist (extend g x) (extend g y) ≤ dist x y :=
    ((extend_lipschitz hg.lip).dist_le_mul x y).trans
      (mul_le_of_le_one_left dist_nonneg (r.factor_lt_one hs).le)
  rw [dist_eq_norm, dist_eq_norm] at he
  exact (norm_add_le _ _).trans (add_le_add (i.le_opNorm _) he)

theorem projected_graph {hi : ∀ x, P (i x) = x} (hs : r.Small) (hg : L.Properties g)
    (sp : Splits q M hi L) {G : Orbit} (hG : Signed q G)
    (h : onGraph (graphSet M i (extend g) r.δ) G) (T : ℝ≥0) :
    let p := reversePath r M hi T (liftTime G)
    L.Segment T p ∧ ∀ t ∈ Icc (0:ℝ) T, p.z t = g (p.x t) := by
  have hm (s) := (mem_iff hi (extend_kernel g)).mp (h s)
  refine ⟨segment_of_signed sp hG (fun t _ => (hm t).1)
    (fun t _ => (fast_of_mem (hi := hi) hg (h t)).trans (r.radius_le hs)), ?_⟩
  intro t _
  exact Subtype.ext (hm ((T : ℝ) - t).toNNReal).2

def backConstant (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) : ℝ :=
  (‖i‖ + 1) * 2 * ‖P‖

theorem backward_zero {hi : ∀ x, P (i x) = x} (hs : r.Small) (hg : L.Properties g)
    (sp : Splits q M hi L) {G H : Orbit} (hG : Signed q G) (hH : Signed q H)
    (gG : onGraph (graphSet M i (extend g) r.δ) G)
    (gH : onGraph (graphSet M i (extend g) r.δ) H) (T : ℝ≥0) :
    dist (G 0) (H 0) ≤ backConstant i P * Real.exp (r.μ * T) * dist (G T) (H T) := by
  obtain ⟨hp, ep⟩ := projected_graph hs hg sp hG gG T
  obtain ⟨hq, eq⟩ := projected_graph hs hg sp hH gH T
  have h := slow_backwards hs hg T.coe_nonneg hp hq ep eq
  have hclip (V : Orbit) (hv : onGraph (graphSet M i (extend g) r.δ) V) (s : ℝ≥0) :
      (clip r (P (V s-M))).val = P (V s-M) :=
    clip_of_le (((mem_iff hi (extend_kernel g)).mp (hv s)).1.le.trans (delta_le_radius r))
  simp only [reversePath, sub_self, sub_zero, liftTime, Real.toNNReal_zero, Real.toNNReal_coe,
    Subtype.dist_eq, hclip G gG, hclip H gH] at h
  have hP : dist (P (G T - M)) (P (H T - M)) ≤ ‖P‖ * dist (G T) (H T) := by
    rw [dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right, dist_eq_norm]
    exact P.le_opNorm _
  apply (dist_graph hs hg hi (gG 0) (gH 0)).trans
  calc
    _ ≤ (‖i‖ + 1) * (2 * (‖P‖ * dist (G T) (H T)) * Real.exp (r.μ * T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply h.trans
      gcongr
    _ = _ := by unfold backConstant; ring

theorem signed_restart {G : Orbit} (h : Signed q G) (s : ℝ≥0) : Signed q (tailOrbit G s) := by
  intro t a
  rw [show tailOrbit (tailOrbit G s) t = tailOrbit G (s+t) by
    funext u; simp [tailOrbit, add_assoc]]
  exact h _ _

/-- Exponent μ can be chosen strictly below the tracking exponent. -/
theorem backward {hi : ∀ x, P (i x) = x} (hs : r.Small) (hg : L.Properties g)
    (sp : Splits q M hi L) {G H : Orbit} (hG : Signed q G) (hH : Signed q H)
    (gG : onGraph (graphSet M i (extend g) r.δ) G)
    (gH : onGraph (graphSet M i (extend g) r.δ) H) {s t : ℝ≥0} (hst : s ≤ t) :
    dist (G s) (H s) ≤ backConstant i P * Real.exp (r.μ * ((t:ℝ)-s)) * dist (G t) (H t) := by
  have h := backward_zero hs hg sp (signed_restart hG s) (signed_restart hH s)
    (fun u => gG (s+u)) (fun u => gH (s+u)) (t-s)
  simpa only [tailOrbit, add_zero, add_tsub_cancel_of_le hst, NNReal.coe_sub hst] using h

/-! ## Statement on graphSet and construction from the finite solvers -/

/-- Theorem 2.1 (i), (ii), (iv), together with the bounds for tracking.
The map is globally defined and takes values in the kernel at every point.
The set in the conclusion only uses the open δ-ball. -/
structure Conclusions (q : ℝ) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (A : Box → E →ₗᵢ[ℝ] E) (r : Rates) (h : E → Gas) : Prop where
  kernel : ∀ x, P (h x) = 0
  zero : h 0 = 0
  bound : ∀ x, ‖h x‖ ≤ r.radius
  lip : LipschitzWith r.factor h
  tangent : Asymptotics.IsLittleO (𝓝 (0 : E)) h (fun x => x)
  positive : ∀ v ∈ graphSet M i h r.δ, nonnegative v
  maxwell : ∀ {v : Gas} {m : Maxwell}, equilibrium q m v → dist v M < nearRadius r i P →
    v ∈ graphSet M i h r.δ
  continuation : ∀ {F : Orbit}, solution q F → F 0 ∈ graphSet M i h r.δ →
    ∀ {T : ℝ≥0}, (∀ t ≤ T, ‖P (F t - M)‖ < r.δ) → F T ∈ graphSet M i h r.δ
  global_near : Global q M (graphSet M i h r.δ)
  commutes : ∀ a x, h (A a x) = shift a (h x)
  invariant : translationInvariant (graphSet M i h r.δ)
  signed : ∀ G : Orbit, (∀ s a, characteristic q (translate a (tailOrbit G s))) →
    G 0 ∈ graphSet M i h r.δ → (∀ t, dist (G t) M < nearRadius r i P) →
    onGraph (graphSet M i h r.δ) G
  backward : ∀ {G H : Orbit}, Signed q G → Signed q H →
    onGraph (graphSet M i h r.δ) G → onGraph (graphSet M i h r.δ) H →
    ∀ {s t : ℝ≥0}, s ≤ t →
    dist (G s) (H s) ≤ backConstant i P * Real.exp (r.μ * ((t:ℝ)-s)) * dist (G t) (H t)

namespace Conclusions
variable {h : E → Gas}

theorem norm_sub_le (c : Conclusions q M i P A r h) (x y : E) :
    ‖h x - h y‖ ≤ (r.factor : ℝ) * ‖x-y‖ := by
  simpa only [dist_eq_norm] using c.lip.dist_le_mul x y

theorem lip_on (c : Conclusions q M i P A r h) :
    ∀ x ∈ Metric.ball (0:E) r.δ, ∀ y ∈ Metric.ball (0:E) r.δ,
      ‖h x - h y‖ ≤ (r.factor : ℝ) * ‖x-y‖ := fun x _ y _ => c.norm_sub_le x y

theorem mem (c : Conclusions q M i P A r h) (hi : ∀ x, P (i x) = x) (v : Gas) :
    v ∈ graphSet M i h r.δ ↔
      ‖P (v - M)‖ < r.δ ∧ v - M - i (P (v - M)) = h (P (v - M)) :=
  mem_iff hi c.kernel

theorem nearby_maxwellians (c : Conclusions q M i P A r h) :
    ∃ ρ > (0:ℝ), ∀ v : Gas, (∃ m, equilibrium q m v) → dist v M < ρ →
      v ∈ graphSet M i h r.δ := by
  refine ⟨nearRadius r i P, nearRadius_pos _ _ _, ?_⟩
  rintro v ⟨m, hm⟩ hv
  exact c.maxwell hm hv

theorem stays (c : Conclusions q M i P A r h) :
    ∃ ρ > (0:ℝ), ∀ G : Orbit, solution q G → G 0 ∈ graphSet M i h r.δ →
      dist (G 0) M < ρ → onGraph (graphSet M i h r.δ) G :=
  c.global_near.stays

/-- Uniform closeness first gives graph membership for a signed candidate.
The sign then follows from part (i) and the same bound supplies local boundedness. -/
theorem signed_solution (c : Conclusions q M i P A r h) (G : Orbit)
    (hG : ∀ s a, characteristic q (translate a (tailOrbit G s)))
    (h0 : G 0 ∈ graphSet M i h r.δ) (hnear : ∀ t, dist (G t) M < nearRadius r i P) :
    solution q G ∧ onGraph (graphSet M i h r.δ) G := by
  have hs := c.signed G hG h0 hnear
  refine ⟨⟨fun t => c.positive _ (hs t), fun _ => ⟨nearRadius r i P + ‖M‖, ?_⟩, hG⟩, hs⟩
  intro t _
  exact (norm_le_norm_sub_add _ M).trans (add_le_add_left
    (by rw [← dist_eq_norm]; exact (hnear t).le) _)

/-- This signature uses only Gas and the chosen parameters. -/
theorem signed_radius (c : Conclusions q M i P A r h) :
    ∃ ρ > (0:ℝ), ∀ G : Orbit, (∀ s a, characteristic q (translate a (tailOrbit G s))) →
      G 0 ∈ graphSet M i h r.δ → (∀ t, dist (G t) M < ρ) →
      onGraph (graphSet M i h r.δ) G :=
  ⟨nearRadius r i P, nearRadius_pos _ _ _, c.signed⟩

end Conclusions

/-- Specialize a constructed abstract graph to kinetic states. -/
theorem specialize [FiniteDimensional ℝ E] {m : Maxwell}
    (hm : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (hs : r.Small) (hgap : r.μ < r.ν) (hg : L.Properties g)
    (join : L.Joins) (sp : Splits q M hi L) (hq : Quadratic L)
    (sym : Translations i L A) (shoot : Shooting M hi L)
    (short : ShortControl q M i P r) (st : Stable q M) :
    Conclusions q M i P A r (extend g) where
  kernel := extend_kernel g
  zero := extend_zero hg sp hm
  bound x := hg.small (clip r x)
  lip := extend_lipschitz hg.lip
  tangent := tangency hs hgap hg (zero_past sp hm) hq (extend_zero hg sp hm)
  positive := graph_nonnegative hg shoot
  maxwell := equilibrium_on_graph hg sp
  continuation := continuation hg join sp short
  global_near := global_near hg join sp shoot st
  commutes := shift_extend hg sym
  invariant := graph_translation hm hg sym
  signed := signed_invariance hg join sp
  backward := backward hs hg sp

/-- Main construction. The assumptions involve the two forced equations,
the projection of kinetic solutions, shooting data and ordinary local and
near-equilibrium estimates. There is no input about an invariant graph. -/
theorem theorem_2_1 [FiniteDimensional ℝ E] [NormedSpace ℝ S] [CompleteSpace S]
    {m : Maxwell} (hm : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (hs : r.Small) (hgap : r.μ < r.ν)
    (aut : L.Autonomous) (slow : L.FiniteSlow) (fast : L.ForcedFast)
    (join : L.Joins) (sp : Splits q M hi L) (hq : Quadratic L)
    (sym : Translations i L A) (shoot : Shooting M hi L)
    (short : ShortControl q M i P r) (st : Stable q M) :
    ∃ h : E → Gas, Conclusions q M i P A r h := by
  let : CompleteSpace (Fast P) := P.isClosed_ker.isComplete.completeSpace_coe
  obtain ⟨g, hg, _⟩ := Graph.System.invariant_graph_of_finite hs aut slow fast
  exact ⟨extend g, specialize hm hi hs hgap hg join sp hq sym shoot short st⟩

/-! ## Sufficient PDE inputs for the construction

The following lemmas allow one to use the same finite modified flows for
both shooting and continuation. Only the finite uniqueness theorem for
nonnegative solutions is needed to identify a prescribed full orbit.
-/

theorem FiniteUnique.endpoint (u : FiniteUnique q) {T : ℝ} (ht : 0 ≤ T) {v w : ℝ → Gas}
    (hv : FiniteSolution q T v) (hw : FiniteSolution q T w) (he : v 0 = w 0) : v T = w T := by
  rcases ht.eq_or_lt with h | h
  · rwa [← h]
  · exact u T h v w hv hw he

theorem signed_finite {G : Orbit} (hG : Signed q G) (T : ℝ) :
    CharacteristicOn q T (liftTime G) := by
  have hc := hG 0 0
  rw [show translate 0 (tailOrbit G 0) = G by funext t; simp [translate, tailOrbit, shift_zero]]
    at hc
  obtain ⟨f, hf, hv, he⟩ := hc
  refine ⟨f, hf, ?_, ?_⟩
  · intro t ht
    simpa only [liftTime, Real.coe_toNNReal _ ht.1] using hv t.toNNReal
  · filter_upwards [he] with z hz
    intro t ht
    simpa only [Real.coe_toNNReal _ ht.1] using hz t.toNNReal

theorem finite_solution {G : Orbit} (hG : solution q G) (T : ℝ) :
    FiniteSolution q T (liftTime G) := by
  obtain ⟨C, hc⟩ := hG.2.1 T.toNNReal
  exact ⟨signed_finite hG.2.2 T, fun t _ => hG.1 t.toNNReal, C,
    fun t ht => hc _ (Real.toNNReal_mono ht.2)⟩

theorem solution_unique (u : FiniteUnique q) {G H : Orbit}
    (hG : solution q G) (hH : solution q H) (he : G 0 = H 0) : G = H := by
  funext t
  have h := u.endpoint t.coe_nonneg (finite_solution hG _) (finite_solution hH _)
    (by simpa only [liftTime, Real.toNNReal_zero] using he)
  simpa only [liftTime_coe] using h

/-- Equivalence of the projected and kinetic equations inside the inactive
cutoff. It concerns arbitrary confined paths, including signed paths. -/
def Reduction (q : ℝ) (M : Gas) (hi : ∀ x, P (i x) = x) (L : Dynamics r P S) : Prop :=
  ∀ T ≥ (0 : ℝ), ∀ v : ℝ → Gas,
    (∀ t ∈ Icc 0 T, ‖P (v t - M)‖ ≤ r.δ) →
    (∀ t ∈ Icc 0 T, ‖v t - M - i (P (v t - M))‖ ≤ r.δ) →
      (CharacteristicOn q T v ↔ modified L M hi T v)

theorem Reduction.splits {hi : ∀ x, P (i x) = x} (red : Reduction q M hi L) :
    Splits q M hi L := by
  intro G hG T hx hz
  have hle (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) : t.toNNReal ≤ T := by
    exact_mod_cast (show (t.toNNReal : ℝ) ≤ (T:ℝ) by rw [Real.coe_toNNReal _ ht.1]; exact ht.2)
  exact (red T T.coe_nonneg (liftTime G) (fun t ht => (hx _ (hle t ht)).le)
    (fun t ht => hz _ (hle t ht))).mp (signed_finite hG _)

/-- The quantitative stability input with the solution's own Maxwellian.
K controls the change of Maxwellian with the initial datum. -/
def Companion (q : ℝ) (M : Gas) : Prop :=
  ∃ ρ C K rate : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ K ∧ 0 < rate ∧
    ∀ v : Gas, nonnegative v → dist v M < ρ →
      ∃ (G : Orbit) (m : Maxwell) (N : Gas), solution q G ∧ G 0 = v ∧ equilibrium q m N ∧
        dist N M ≤ K * dist v M ∧
        ∀ t : ℝ≥0, dist (G t) N ≤ C * Real.exp (-rate * t) * dist v N

theorem Companion.stable (hc : Companion q M) (u : FiniteUnique q) : Stable q M := by
  obtain ⟨ρ, C, K, l, hρ, hC, hK, hl, he⟩ := hc
  refine ⟨ρ, C * (1 + K) + K + 1, hρ, by positivity, ?_⟩
  intro v hv hr
  obtain ⟨G, _, N, hG, h0, _, hNM, hdec⟩ := he v hv hr
  refine ⟨G, hG, h0, ?_, fun H hH hH0 => solution_unique u hH hG (hH0.trans h0.symm)⟩
  intro t
  have hvN : dist v N ≤ (1 + K) * dist v M := by
    rw [add_mul, one_mul]
    apply (dist_triangle v M N).trans
    rw [dist_comm M N]
    exact add_le_add_right hNM _
  have hel : Real.exp (-l * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) t.coe_nonneg)
  have hGN := (hdec t).trans (mul_le_mul (mul_le_of_le_one_right hC hel) hvN dist_nonneg hC)
  apply (dist_triangle (G t) N M).trans
  linarith only [hGN, hNM, dist_nonneg (x := v) (y := M)]

/-- An admissible initial state in the continuation lemma. -/
abbrev Initial (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (r : Rates) (d : ℝ) :=
  Positive.Data M i P (Ici 0) (3 * r.δ) d

/-- Projection is required only up to horizons inside the slow disk. Paths
may overshoot the disk on the rest of their lifespans. -/
def Projects (L : Dynamics r P S) (M : Gas) (hi : ∀ x, P (i x) = x)
    (a : ℝ) (v : ℝ → Gas) : Prop :=
  ∀ b ∈ Icc 0 a, (∀ t ∈ Icc 0 b, ‖P (v t - M)‖ ≤ 3 * r.δ) → modified L M hi b v

/-- Local modified solutions and estimates of Lemma 2.4, at one horizon.
This is data for all positive initial states in the smaller fast box. -/
structure LocalFlow (L : Dynamics r P S) (M : Gas) (hi : ∀ x, P (i x) = x)
    (d T : ℝ) where
  flow : Initial M i P r d → ℝ → Gas
  lifespan : Initial M i P r d → ℝ
  start : ∀ z, flow z 0 = z.val
  times : ∀ z, lifespan z ∈ Icc 0 T
  cover : ∀ z, lifespan z = T ∨
    ∃ t ∈ Ico 0 (lifespan z), ‖P (flow z t - M)‖ = 3 * r.δ
  overlap : Positive.OverlapContinuous flow lifespan
  path : ∀ z, ContinuousOn (fun t => P (flow z t - M)) (Icc 0 (lifespan z))
  growth : ∀ z, Positive.RadialGrowth (fun t => P (flow z t - M)) (lifespan z)
    (2*r.δ) (4*r.δ)
  projects : ∀ z, Projects L M hi (lifespan z) (flow z)
  bounds : ∀ z, ∀ t ∈ Icc 0 (lifespan z),
    0 ≤ flow z t ∧ ‖flow z t - M - i (P (flow z t - M))‖ ≤ r.δ

namespace LocalFlow

variable {hi : ∀ x, P (i x) = x} {d T : ℝ} (f : LocalFlow L M hi d T)

theorem forward : Positive.Forward M i P (Ici 0) (3*r.δ) d r.δ T (modified L M hi) f.flow := by
  have hh := Positive.Forward.of_lifespans (M := M) (ι := i) (π := P) (K := Ici 0)
    (R := 3*r.δ) (d := d) (D := r.δ) (T := T) (flow := f.flow)
    (Solves := Projects L M hi) (lo := 2*r.δ) (hi := 4*r.δ)
    f.lifespan (by linarith [r.δpos]) (by linarith [r.δpos]) (by linarith [r.δpos])
    f.start f.times f.cover f.overlap f.path f.growth f.projects f.bounds
  refine ⟨hh.start, hh.window, hh.crosses, ?_⟩
  intro z hb
  obtain ⟨hp, hz⟩ := hh.continuation z hb
  have hT := (f.times z).1.trans (f.times z).2
  exact ⟨hp T ⟨hT, le_rfl⟩ (fun t ht => (hb t ht).le), hz⟩

/-- Stop at first contact with the unmodified radius. The larger-radius
continuation window always extends at least that far. -/
theorem inner_stop (z : Initial M i P r d) (hz : ‖P (z.val - M)‖ ≤ r.δ) :
    ∃ t ≤ f.lifespan z, Positive.IsStop r.δ T (fun s => P (f.flow z s - M)) t := by
  let u := fun s => P (f.flow z s - M)
  have h0 : ‖u 0‖ ≤ r.δ := by simpa only [u, f.start] using hz
  rcases f.cover z with h | ⟨a, ha, he⟩
  · exact Positive.exists_stop (u := u) h0 (f.times z) (f.path z) (Or.inl h)
  · have haT : a ∈ Icc (0:ℝ) T := ⟨ha.1, ha.2.le.trans (f.times z).2⟩
    have ha' : r.δ ≤ ‖u a‖ := (delta_le_radius r).trans he.ge
    obtain ⟨t, ht, stop⟩ := Positive.exists_stop (u := u) h0 haT
      ((f.path z).mono (Icc_subset_Icc_right ha.2.le)) (Or.inr ha')
    exact ⟨t, ht.trans ha.2.le, stop⟩

theorem original (red : Reduction q M hi L) (z : Initial M i P r d)
    {t : ℝ} (ht : t ∈ Icc 0 (f.lifespan z))
    (hin : ∀ s ∈ Icc 0 t, ‖P (f.flow z s - M)‖ ≤ r.δ) :
    FiniteSolution q t (f.flow z) := by
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) := f.bounds z s ⟨hs.1, hs.2.trans ht.2⟩
  have hm := f.projects z t ht (fun s hs => (hin s hs).trans (delta_le_radius r))
  refine ⟨(red t ht.1 (f.flow z) hin (fun s hs => (hb s hs).2)).mpr hm,
    fun s hs => (Lp.coeFn_nonneg _).mpr (hb s hs).1,
    ‖M‖ + ‖i‖ * r.δ + r.δ, ?_⟩
  intro s hs
  let x := P (f.flow z s - M)
  have he : f.flow z s = (M + i x) + (f.flow z s - M - i x) := by abel
  have hx : ‖i x‖ ≤ ‖i‖ * r.δ :=
    (i.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hin s hs) (norm_nonneg i))
  calc
    _ = ‖(M + i x) + (f.flow z s - M - i x)‖ := congrArg norm he
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add_right hx _)) (hb s hs).2)

include f in
/-- Nonnegative finite uniqueness identifies the prescribed solution up to
the first inner contact, where the cutoff is still zero. A strict interior
bound on the prescribed solution rules out contact before T. -/
theorem identify (red : Reduction q M hi L) (u : FiniteUnique q)
    (z : Initial M i P r d) {G : Orbit} (hG : solution q G) (h0 : z.val = G 0)
    (hx : ∀ t ∈ Icc 0 T, ‖P (liftTime G t - M)‖ < r.δ) :
    ‖liftTime G T - M - i (P (liftTime G T - M))‖ ≤ r.δ := by
  have hT := (f.times z).1.trans (f.times z).2
  have hz : ‖P (z.val - M)‖ ≤ r.δ := by
    simpa [h0, liftTime] using (hx 0 ⟨le_rfl, hT⟩).le
  obtain ⟨t, ht, stop⟩ := f.inner_stop z hz
  have hin (s : ℝ) (hs : s ∈ Icc 0 t) : ‖P (f.flow z s - M)‖ ≤ r.δ := by
    rcases hs.2.eq_or_lt with e | e
    · subst s; exact stop.inside
    · exact (stop.before s ⟨hs.1, e⟩).le
  have he := u.endpoint stop.time.1 (f.original red z ⟨stop.time.1, ht⟩ hin)
    (finite_solution hG t) (by simp [f.start, h0, liftTime])
  have heT : t = T := by
    apply stop.time.2.eq_or_lt.resolve_right
    intro hlt
    have hh : ‖P (f.flow z t - M)‖ = r.δ := stop.hit hlt
    rw [he] at hh
    exact (hx t stop.time).ne hh
  rw [← heT, ← he]
  exact (f.bounds z t ⟨stop.time.1, ht⟩).2

end LocalFlow

/-- A common initial fast bound d for the shooting and continuation steps. -/
def Lifespans (L : Dynamics r P S) (M : Gas) (hi : ∀ x, P (i x) = x) (d : ℝ) : Prop :=
  ∀ T > (0 : ℝ), Nonempty (LocalFlow L M hi d T)

/-- Derive the step estimate by first contact and finite uniqueness.
In fact the argument works at any fixed positive horizon. -/
theorem Lifespans.short {hi : ∀ x, P (i x) = x} {d : ℝ} (life : Lifespans L M hi d)
    (hs : r.Small) (hd : r.radius ≤ d) (red : Reduction q M hi L) (u : FiniteUnique q) :
    ShortControl q M i P r := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro G hG hz T _ hx
  rcases T.coe_nonneg.eq_or_lt with h | h
  · have h0 : T = 0 := NNReal.eq h.symm
    rw [h0]
    exact hz.trans (r.radius_le hs)
  obtain ⟨f⟩ := life T h
  let z : Initial M i P r d := ⟨G 0, (Lp.coeFn_nonneg _).mp (hG.1 0),
    (hx 0 zero_le).le.trans (delta_le_radius r), hz.trans hd⟩
  have hin (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) : ‖P (liftTime G t - M)‖ < r.δ := by
    apply hx t.toNNReal
    exact_mod_cast (show (t.toNNReal : ℝ) ≤ (T:ℝ) by rw [Real.coe_toNNReal _ ht.1]; exact ht.2)
  simpa only [liftTime_coe] using f.identify red u z hG rfl hin

theorem equilibrium_nonneg {m : Maxwell} (hm : equilibrium q m M) : 0 ≤ M := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [hm] with z hz
  have hh : 0 < M z / bracket z.2 ^ q := (m.value_pos _).trans_eq hz.symm
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q)).mp hh).le.trans'
    (by simp)

/-- The single tail Lipschitz input for ρ from the modified equation.
The numerical bounds refer to its rescaling to the enlarged disk. -/
def Tail (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (r : Rates) (d : ℝ) : Prop :=
  ∃ l : ℝ≥0,
    LipschitzOnWith l (fun x => (M + (2 : ℝ) • i x)⁻) (Metric.closedBall 0 (2 * r.δ)) ∧
    let k := l * ‖(2 : ℝ)⁻¹‖₊
    let η := (k : ℝ) * (4 * r.δ)
    ‖P‖₊ * k < 1 ∧ ‖P‖ * η ≤ r.δ ∧ η + ‖i‖ * (‖P‖ * η) ≤ d

theorem Lifespans.shooting {hi : ∀ x, P (i x) = x} {d : ℝ} (life : Lifespans L M hi d)
    (hM : 0 ≤ M) (brouwer : Positive.Brouwer E 1) (tail : Tail M i P r d) :
    Shooting M hi L := by
  obtain ⟨l, hl, hdata⟩ := tail
  let k := l * ‖(2 : ℝ)⁻¹‖₊
  let η := (k : ℝ) * (4 * r.δ)
  have hk : LipschitzOnWith k (fun x => (M + i x)⁻) (Metric.closedBall 0 (4 * r.δ)) :=
    Positive.tail_lipschitz_of_rho M i hl
  refine ⟨brouwer, η, d, k, ?_, hk, hdata.1, ?_, hdata.2.2, ?_⟩
  · intro x hx
    have h := hk.dist_le_mul x hx 0 (Metric.mem_closedBall_self (by linarith [r.δpos]))
    simp only [map_zero, add_zero, negPart_eq_zero.mpr hM, dist_zero_right] at h
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact h.trans (mul_le_mul_of_nonneg_left hx k.coe_nonneg)
  · exact hdata.2.1.trans (by linarith)
  · intro T hT
    obtain ⟨f⟩ := life T hT
    exact ⟨f.flow, f.forward⟩

/-- Theorem 2.1 (i), (ii), (iv) using a single family of finite local
flows, the small tail estimate, and companion stability. -/
theorem of_lifespans [FiniteDimensional ℝ E] [NormedSpace ℝ S] [CompleteSpace S]
    {m : Maxwell} (hm : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (hs : r.Small) (hgap : r.μ < r.ν)
    (aut : L.Autonomous) (slow : L.FiniteSlow) (fast : L.ForcedFast)
    (join : L.Joins) (red : Reduction q M hi L) (hq : Quadratic L)
    (sym : Translations i L A) (brouwer : Positive.Brouwer E 1)
    {d : ℝ} (hd : r.radius ≤ d) (tail : Tail M i P r d) (life : Lifespans L M hi d)
    (u : FiniteUnique q) (comp : Companion q M) :
    ∃ h : E → Gas, Conclusions q M i P A r h :=
  theorem_2_1 hm hi hs hgap aut slow fast join red.splits hq sym
    (life.shooting (equilibrium_nonneg hm) brouwer tail)
    (life.short hs hd red u) (comp.stable u)

/-! ## From velocity decay of the slow inclusion to the clipping estimate -/

/-- The elements of Gas already contain the weight. This is uniform decay of
the weighted slow unit ball outside bounded sets of velocities. -/
def VelocityDecay (i : E →L[ℝ] Gas) : Prop :=
  ∀ ε > (0:ℝ), ∃ R ≥ (0:ℝ), ∀ x, ∀ᵐ z : Phase, R ≤ ‖z.2‖ → ‖i x z‖ ≤ ε * ‖x‖

theorem ae_gas_norm (f : Gas) : ∀ᵐ z : Phase, ‖f z‖ ≤ ‖f‖ := by
  simp only [← eNorm_le_iff_norm_le, Lp.eNorm_def,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ae_le_eLpNormEssSup

theorem ae_negPart (f : Gas) : ∀ᵐ z : Phase, (f⁻) z = (f z)⁻ := by
  change ∀ᵐ z : Phase, ((-f) ⊔ (0:Gas)) z = -f z ⊔ (0:ℝ)
  filter_upwards [Lp.coeFn_sup (-f) 0, Lp.coeFn_neg f,
    Lp.coeFn_zero ℝ ⊤ (volume : Measure Phase)] with z h h' h0
  rw [h, Pi.sup_apply, h', h0]
  rfl

theorem ae_clipped (M : Gas) (i : E →L[ℝ] Gas) (x : E) :
    ∀ᵐ z : Phase, (M + (2 : ℝ) • i x)⁻ z = (M z + 2 * i x z)⁻ := by
  filter_upwards [ae_negPart (M + (2 : ℝ) • i x), Lp.coeFn_add M ((2 : ℝ) • i x),
    Lp.coeFn_smul (2 : ℝ) (i x)] with z h h' h''
  rw [h, h', Pi.add_apply, h'']
  rfl

theorem compact_lower_bound {m : Maxwell} (hm : equilibrium q m M)
    {R : ℝ} (hr : 0 ≤ R) :
    ∃ b > (0:ℝ), ∀ᵐ z : Phase, ‖z.2‖ ≤ R → b ≤ M z := by
  let p := fun v : Velocity => m.value v * bracket v ^ q
  have h₁ : Continuous m.value := by unfold Maxwell.value; fun_prop
  have h₂ : Continuous bracket := by unfold bracket; fun_prop
  have h₃ : Continuous p :=
    h₁.mul (h₂.rpow_const fun v => Or.inl (bracket_pos v).ne')
  obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0:Velocity) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hr⟩ h₃.continuousOn
  refine ⟨p w, mul_pos (m.value_pos _) (Real.rpow_pos_of_pos (bracket_pos _) _), ?_⟩
  filter_upwards [hm] with z h
  intro hz
  have h' : M z = p z.2 := (div_eq_iff (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp h
  rw [h']
  exact hw (show z.2 ∈ Metric.closedBall (0:Velocity) R by rwa [Metric.mem_closedBall,
    dist_zero_right])

theorem clipped_inside {R b δ : ℝ}
    (hm : ∀ᵐ z : Phase, ‖z.2‖ ≤ R → b ≤ M z)
    (hb : 4 * ‖i‖ * δ ≤ b) {x : E} (hx : ‖x‖ ≤ 2 * δ) :
    ∀ᵐ z : Phase, ‖z.2‖ ≤ R → (M + (2:ℝ) • i x)⁻ z = 0 := by
  filter_upwards [hm, ae_gas_norm (i x), ae_clipped M i x] with z h hz he
  intro hr
  rw [he]
  apply negPart_eq_zero.mpr
  have hnorm := hz.trans ((i.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg i)))
  rw [Real.norm_eq_abs] at hnorm
  linarith only [h hr, hb, (abs_le.mp hnorm).1]

theorem clipped_lipschitz {R b δ : ℝ} {k : ℝ≥0}
    (hm : ∀ᵐ z : Phase, ‖z.2‖ ≤ R → b ≤ M z)
    (hb : 4 * ‖i‖ * δ ≤ b)
    (hd : ∀ x, ∀ᵐ z : Phase, R ≤ ‖z.2‖ → ‖i x z‖ ≤ (k:ℝ) * ‖x‖) :
    LipschitzOnWith (2*k) (fun x => (M + (2:ℝ) • i x)⁻) (Metric.closedBall 0 (2*δ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [Lp.coeFn_sub (M + (2:ℝ) • i x)⁻ (M + (2:ℝ) • i y)⁻,
    clipped_inside hm hb hx, clipped_inside hm hb hy, ae_clipped M i x, ae_clipped M i y,
    hd (x-y), Lp.coeFn_sub (i x) (i y)] with z h hx0 hy0 h₁ h₂ hout hxy
  rw [h, Pi.sub_apply]
  rcases le_total ‖z.2‖ R with hz | hz
  · rw [hx0 hz, hy0 hz, sub_zero, norm_zero]
    positivity
  · rw [h₁, h₂, ← dist_eq_norm]
    have hneg := lipschitzWith_negPart (α := ℝ) |>.dist_le_mul (M z + 2 * i x z) (M z + 2 * i y z)
    apply hneg.trans
    have hbound := hout hz
    rw [map_sub, hxy, Pi.sub_apply] at hbound
    rw [NNReal.coe_one, one_mul, dist_add_left, dist_eq_norm, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by norm_num)

/-- For any fixed positive initial fast fraction c the quantitative tail
hypotheses hold at all sufficiently small radii. -/
theorem tail_of_velocity_decay {m : Maxwell} (hm : equilibrium q m M)
    (P : Gas →L[ℝ] E) (dec : VelocityDecay i) {c : ℝ} (hc : 0 < c) :
    ∃ δ₀ > (0 : ℝ), ∀ r : Rates, r.δ ≤ δ₀ → Tail M i P r (c*r.δ) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hP : Tendsto (fun t : ℝ => 4 * ‖P‖ * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul (4 * ‖P‖)
  have hfast : Tendsto (fun t : ℝ => 4*t + ‖i‖ * (4 * ‖P‖ * t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hid.const_mul 4).add (hP.const_mul ‖i‖)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨k, hk, hP', hf⟩ := (hpos.and
    ((hP.eventually (gt_mem_nhds zero_lt_one)).and (hfast.eventually (gt_mem_nhds hc)))).exists
  change 0 < k at hk
  change 4 * ‖P‖ * k < 1 at hP'
  change 4*k + ‖i‖ * (4 * ‖P‖ * k) < c at hf
  obtain ⟨R, hR, hr⟩ := dec k hk
  obtain ⟨b, hb, hm'⟩ := compact_lower_bound hm hR
  have hden : 0 < 4 * ‖i‖ + 1 := by positivity
  refine ⟨b / (4 * ‖i‖ + 1), div_pos hb hden, ?_⟩
  intro r hδ
  have ht : 4 * ‖i‖ * r.δ ≤ b := by linarith [(le_div_iff₀ hden).mp hδ, r.δpos]
  let K : ℝ≥0 := ⟨k, hk.le⟩
  have he : ((2 * K * ‖(2 : ℝ)⁻¹‖₊ : ℝ≥0) : ℝ) = k := by
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, norm_inv, Real.norm_ofNat]
    change 2 * k * (2:ℝ)⁻¹ = k
    ring
  refine ⟨2*K, clipped_lipschitz (i := i) (k := K) hm' ht hr, ?_⟩
  dsimp only
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, he]
    linarith
  · linarith only [mul_lt_mul_of_pos_right hP' r.δpos]
  · linarith only [mul_lt_mul_of_pos_right hf r.δpos]

/-- The quadratic input follows from the bounded bilinear collision term
on the unmodified box. The source space can carry the collision-frequency
weight independently of the Gas norm. -/
theorem quadratic_of_bilinear [NormedSpace ℝ S] (i : E →L[ℝ] Gas)
    (B : Gas →L[ℝ] Gas →L[ℝ] S)
    (source : ∀ (x : Disk E r) (z : Fast P), ‖x.val‖ ≤ r.δ → ‖z‖ ≤ r.δ →
      L.N x z = B (i x.val + z.val) (i x.val + z.val)) : Quadratic L := by
  refine ⟨‖B‖ * (‖i‖ + 1)^2, by positivity, ?_⟩
  intro x z hx hz
  let f := i x.val + z.val
  have hf : ‖f‖ ≤ (‖i‖ + 1) * (‖x.val‖ + ‖z‖) := by
    apply (norm_add_le _ _).trans
    change ‖i x.val‖ + ‖z‖ ≤ _
    linarith only [i.le_opNorm x.val, norm_nonneg x.val, mul_nonneg (norm_nonneg i) (norm_nonneg z)]
  rw [source x z hx hz]
  calc
    ‖B f f‖ ≤ ‖B f‖ * ‖f‖ := (B f).le_opNorm f
    _ ≤ ‖B‖ * ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ * ‖f‖ ^ 2 := by ring
    _ ≤ ‖B‖ * ((‖i‖ + 1) * (‖x.val‖ + ‖z‖))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (norm_nonneg B)
    _ = _ := by ring

/-- Choose the clipping scale independently of the graph, then construct
the manifold for every sufficiently small admissible set of rates. -/
theorem of_velocity_decay [FiniteDimensional ℝ E] [NormedSpace ℝ S] [CompleteSpace S]
    {m : Maxwell} (hm : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (dec : VelocityDecay i) (brouwer : Positive.Brouwer E 1) (u : FiniteUnique q)
    (comp : Companion q M) {c : ℝ} (hc : 0 < c) (A : Box → E →ₗᵢ[ℝ] E) :
    ∃ δ₀ > (0:ℝ), ∀ (r : Rates) (L : Dynamics r P S),
      r.δ ≤ δ₀ → r.C * r.ε ≤ c → r.Small → r.μ < r.ν →
      L.Autonomous → L.FiniteSlow → L.ForcedFast → L.Joins →
      Reduction q M hi L → Quadratic L → Translations i L A → Lifespans L M hi (c*r.δ) →
      ∃ h : E → Gas, Conclusions q M i P A r h := by
  obtain ⟨δ₀, hδ₀, ht⟩ := tail_of_velocity_decay hm P dec hc
  refine ⟨δ₀, hδ₀, ?_⟩
  intro r L hδ he hs hgap aut slow fast join red hq sym life
  exact of_lifespans hm hi hs hgap aut slow fast join red hq sym brouwer
    (mul_le_mul_of_nonneg_right he r.δpos.le) (ht r hδ) life u comp

end ExactFluid.Manifold
end
