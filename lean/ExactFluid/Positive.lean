-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import Mathlib

@[expose] public section

namespace ExactFluid.Positive

/-! # Positivity of the graph

Time runs from 0 to T here.
The slow coordinate alone needs time continuity. The state can live in a
different normed space, with positivity represented by a closed set.

* `graph_positive` is the fixed-radius conclusion in a normed lattice.
  `eventually_graph_positive` uses the paper's tail estimate at small scales.
* `Forward.of_lifespans` constructs the flow hypotheses from local solutions
  whose intervals of existence can depend on the datum.
* `Comparison.of_past` converts a fast-coordinate comparison on [-T,0].
* `graph_mem` and `graph_mem_closedBall` work with any closed invariant set
  and any comparison error tending to zero.
-/

open Set Metric Filter Topology
open scoped NNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
variable {R S T : ℝ}

theorem disk_norm (b : Disk E R) : ‖(b : E)‖ ≤ R := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using b.property

/-- Invert the slow projection of the clipped data on the smaller ball.
The solution is unique in the larger ball, with quantitative dependence. -/
theorem correction [CompleteSpace E] (hR : 0 ≤ R) (hRS : R ≤ S)
    (g : E → E) {k : ℝ≥0} (hk : k < 1)
    (hlip : LipschitzOnWith k g (closedBall 0 S))
    (hsmall : ∀ z ∈ closedBall (0 : E) S, ‖g z‖ ≤ S - R) :
    ∃ w : Disk E R → Disk E S, LipschitzWith ((1 - k)⁻¹) w ∧
      ∀ b : Disk E R, (w b : E) = (b : E) - g (w b) ∧
        ∀ z : Disk E S, (z : E) = (b : E) - g z → z = w b := by
  let : CompleteSpace (Disk E S) := isClosed_closedBall.completeSpace_coe
  let : Nonempty (Disk E S) := ⟨⟨0, mem_closedBall_self (hR.trans hRS)⟩⟩
  let f (b : Disk E R) (z : Disk E S) : Disk E S :=
    ⟨(b : E) - g z, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_sub_le _ _).trans <| (add_le_add (disk_norm b)
        (hsmall z z.property)).trans (by linarith)⟩
  have hf (b : Disk E R) : ContractingWith k (f b) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun z y => ?_⟩
    change dist ((b : E) - g z) ((b : E) - g y) ≤ (k : ℝ) * dist (z : E) (y : E)
    have h := hlip.dist_le_mul z z.property y y.property
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
    exact h
  let w (b : Disk E R) := (hf b).fixedPoint (f b)
  refine ⟨w, LipschitzWith.of_dist_le_mul fun b c => ?_, fun b => ?_⟩
  · have h := (hf b).fixedPoint_lipschitz_in_map (hf c) (C := dist b c) (by
      intro z
      change dist ((b : E) - g z) ((c : E) - g z) ≤ dist (b : E) (c : E)
      simp only [dist_eq_norm, sub_sub_sub_cancel_right, le_refl])
    simpa only [NNReal.coe_inv, NNReal.coe_sub hk.le, NNReal.coe_one, div_eq_inv_mul] using h
  · refine ⟨(congrArg Subtype.val (hf b).fixedPoint_isFixedPt.eq).symm, ?_⟩
    exact fun z hz => (hf b).fixedPoint_unique (Subtype.ext hz.symm)

section SectionConstruction

variable [NormedSpace ℝ E] [NormedSpace ℝ X]

/-- Initial data are indexed exactly by their slow coordinate. The bound
`d` is the smaller initial fast bound of the continuation lemma. -/
structure IsSection (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E)
    (K : Set X) (d : ℝ) (F : Disk E R → X) : Prop where
  continuous : Continuous F
  mem : ∀ b, F b ∈ K
  slow : ∀ b, π (F b - M) = (b : E)
  fast : ∀ b, ‖F b - M - ι b‖ ≤ d

/-- A tail correction in the ambient norm suffices. Both the smallness and
the Lipschitz estimate are only needed on the enlarged parameter ball. -/
theorem initialSection [CompleteSpace E] (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E)
    (hπι : ∀ z, π (ι z) = z) (K : Set X) (tail : E → X)
    {η d : ℝ} {L : ℝ≥0} (hR : 0 ≤ R) (hRS : R ≤ S)
    (hmem : ∀ z ∈ closedBall (0 : E) S, M + ι z + tail z ∈ K)
    (hbound : ∀ z ∈ closedBall (0 : E) S, ‖tail z‖ ≤ η)
    (hlip : LipschitzOnWith L tail (closedBall 0 S))
    (hL : ‖π‖₊ * L < 1) (hη : ‖π‖ * η ≤ S - R)
    (hd : η + ‖ι‖ * (‖π‖ * η) ≤ d) :
    ∃ F : Disk E R → X, IsSection M ι π K d F ∧
      ∀ b : Disk E R, ∃ z : Disk E S, π (M + ι z + tail z - M) = (b : E) ∧
        F b = M + ι z + tail z ∧
        ∀ y : Disk E S, π (M + ι y + tail y - M) = (b : E) → y = z := by
  have hπ (z : Disk E S) : ‖π (tail z)‖ ≤ ‖π‖ * η :=
    (π.le_opNorm _).trans <| mul_le_mul_of_nonneg_left (hbound _ z.property) (norm_nonneg _)
  obtain ⟨w, hw, heq⟩ := correction hR hRS (π ∘ tail) hL
    (π.lipschitzWith.comp_lipschitzOnWith hlip) (fun z hz => (hπ ⟨z, hz⟩).trans hη)
  let F (b : Disk E R) := M + ι (w b) + tail (w b)
  have proj (z : Disk E S) : π (M + ι z + tail z - M) = (z : E) + π (tail z) := by
    rw [add_assoc, add_sub_cancel_left, map_add, hπι]
  have slow (b : Disk E R) : π (F b - M) = (b : E) := by
    unfold F
    rw [proj]
    exact eq_sub_iff_add_eq.mp (heq b).1
  refine ⟨F, ⟨?_, fun b => hmem _ (w b).property, slow, ?_⟩, ?_⟩
  · have hval : Continuous fun b => (w b : E) := continuous_subtypeVal.comp hw.continuous
    exact (continuous_const.add (ι.continuous.comp hval)).add
      (hlip.continuousOn.comp_continuous hval fun b => (w b).property)
  · intro b
    have hb : (b : E) = (w b : E) + π (tail (w b)) := (eq_sub_iff_add_eq.mp (heq b).1).symm
    have hfast : F b - M - ι b = tail (w b) - ι (π (tail (w b))) := by
      rw [hb, map_add]
      unfold F
      abel
    rw [hfast]
    exact (norm_sub_le _ _).trans <| (add_le_add (hbound _ (w b).property)
      ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hπ _) (norm_nonneg _)))).trans hd
  · intro b
    refine ⟨w b, slow b, rfl, fun z hz => (heq b).2 z ?_⟩
    exact eq_sub_iff_add_eq.mpr ((proj z).symm.trans hz)

/-- In an ordered function space the correction is exactly the negative
part. The resulting section consists of actual positive parts. -/
theorem positiveSection [CompleteSpace E] [Lattice X] [IsOrderedAddMonoid X]
    (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E) (hπι : ∀ z, π (ι z) = z)
    {η d : ℝ} {L : ℝ≥0} (hR : 0 ≤ R) (hRS : R ≤ S)
    (hbound : ∀ z ∈ closedBall (0 : E) S, ‖(M + ι z)⁻‖ ≤ η)
    (hlip : LipschitzOnWith L (fun z => (M + ι z)⁻) (closedBall 0 S))
    (hL : ‖π‖₊ * L < 1) (hη : ‖π‖ * η ≤ S - R)
    (hd : η + ‖ι‖ * (‖π‖ * η) ≤ d) :
    ∃ F : Disk E R → X, IsSection M ι π (Ici 0) d F ∧
      ∀ b : Disk E R, ∃ z : Disk E S, π ((M + ι z)⁺ - M) = (b : E) ∧ F b = (M + ι z)⁺ ∧
        ∀ y : Disk E S, π ((M + ι y)⁺ - M) = (b : E) → y = z := by
  have clip (x : X) : x + x⁻ = x⁺ := (sub_eq_iff_eq_add.mp (posPart_sub_negPart x)).symm
  obtain ⟨F, hF, hz⟩ := initialSection M ι π hπι (Ici 0) (fun z => (M + ι z)⁻)
    hR hRS (fun z _ => by rw [clip]; exact posPart_nonneg _) hbound hlip hL hη hd
  exact ⟨F, hF, by simpa only [clip] using hz⟩

/-- Pass from the paper's tail `(M + 2ξ)⁻` to the one for the initial
section by evaluating at half the slow coordinate. -/
theorem tail_lipschitz_of_rho [Lattice X] (M : X) (ι : E →L[ℝ] X)
    {δ : ℝ} {L : ℝ≥0}
    (hrho : LipschitzOnWith L (fun z => (M + (2 : ℝ) • ι z)⁻) (closedBall 0 (2 * δ))) :
    LipschitzOnWith (L * ‖(2 : ℝ)⁻¹‖₊) (fun z => (M + ι z)⁻) (closedBall 0 (4 * δ)) := by
  have hmap : MapsTo (fun z : E => (2 : ℝ)⁻¹ • z)
      (closedBall 0 (4 * δ)) (closedBall 0 (2 * δ)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    linarith
  have scale (z : E) : (2 : ℝ) • ι ((2 : ℝ)⁻¹ • z) = ι z := by
    rw [map_smul, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [Function.comp_def, scale] using
    hrho.comp (lipschitzWith_smul (2 : ℝ)⁻¹).lipschitzOnWith hmap

/-- For the paper's radii it suffices that the Lipschitz constant in
the tail estimate tends to zero. The absolute tail bound follows by
comparison with the nonnegative reference state at the origin. -/
theorem eventually_positiveSection [CompleteSpace E] [Lattice X] [IsOrderedAddMonoid X]
    {M : X} (hM : 0 ≤ M) (ι : E →L[ℝ] X) (π : X →L[ℝ] E)
    (hπι : ∀ z, π (ι z) = z) {c : ℝ} (hc : 0 < c)
    (L : ℝ → ℝ≥0) (hL : Tendsto (fun δ => (L δ : ℝ)) (𝓝[>] 0) (𝓝 0))
    (hrho : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      LipschitzOnWith (L δ) (fun z => (M + (2 : ℝ) • ι z)⁻) (closedBall 0 (2 * δ))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ F : Disk E (3 * δ) → X,
      IsSection M ι π (Ici 0) (c * δ) F := by
  let k (δ : ℝ) := L δ * ‖(2 : ℝ)⁻¹‖₊
  have hk : Tendsto (fun δ => (k δ : ℝ) * 4) (𝓝[>] 0) (𝓝 0) := by
    simpa only [k, NNReal.coe_mul, zero_mul] using
      (hL.mul_const (‖(2 : ℝ)⁻¹‖₊ : ℝ)).mul_const 4
  have hs : Tendsto (fun δ => ‖π‖ * ((k δ : ℝ) * 4)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hk.const_mul ‖π‖
  have hf : Tendsto (fun δ => (k δ : ℝ) * 4 + ‖ι‖ * (‖π‖ * ((k δ : ℝ) * 4)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hk.add (hs.const_mul ‖ι‖)
  filter_upwards [self_mem_nhdsWithin, hrho, hs.eventually (gt_mem_nhds zero_lt_one),
    hf.eventually (gt_mem_nhds hc)] with δ hδ hρ hslow hfast
  change 0 < δ at hδ
  have hlip := tail_lipschitz_of_rho M ι hρ
  let η := (k δ : ℝ) * (4 * δ)
  have hbound (z : E) (hz : z ∈ closedBall (0 : E) (4 * δ)) : ‖(M + ι z)⁻‖ ≤ η := by
    have h := hlip.dist_le_mul z hz 0 (mem_closedBall_self (by positivity))
    simp only [map_zero, add_zero, negPart_eq_zero.mpr hM, dist_zero_right] at h
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact h.trans (mul_le_mul_of_nonneg_left hz (k δ).coe_nonneg)
  have hsmall : ‖π‖₊ * k δ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one, coe_nnNorm]
    linarith
  have hη : ‖π‖ * η ≤ 4 * δ - 3 * δ := by
    unfold η
    linarith [mul_lt_mul_of_pos_right hslow hδ]
  have hd : η + ‖ι‖ * (‖π‖ * η) ≤ c * δ := by
    unfold η
    linarith [mul_lt_mul_of_pos_right hfast hδ]
  obtain ⟨F, hF, _⟩ := positiveSection M ι π hπι (by positivity : 0 ≤ 3 * δ)
    (by linarith : 3 * δ ≤ 4 * δ) hbound hlip hsmall hη hd
  exact ⟨F, hF⟩

end SectionConstruction

/-- The unit-ball version of the fixed point input suffices at every scale. -/
theorem Brouwer.of_unit [NormedSpace ℝ E] (h : Brouwer E 1) (hR : 0 < R) :
    Brouwer E R := by
  let expand (x : Disk E 1) : Disk E R := ⟨R • (x : E), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
    exact (mul_le_mul_of_nonneg_left (disk_norm x) hR.le).trans_eq (mul_one _)⟩
  let shrink (x : Disk E R) : Disk E 1 := ⟨R⁻¹ • (x : E), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (mul_le_mul_of_nonneg_left (disk_norm x) (inv_nonneg.mpr hR.le)).trans_eq
      (inv_mul_cancel₀ hR.ne')⟩
  have he : Continuous expand := (continuous_const.smul continuous_subtypeVal).subtype_mk _
  have hs : Continuous shrink := (continuous_const.smul continuous_subtypeVal).subtype_mk _
  have inv (x : Disk E R) : expand (shrink x) = x :=
    Subtype.ext (smul_inv_smul₀ hR.ne' (x : E))
  intro f hf
  obtain ⟨x, hx⟩ := h (shrink ∘ f ∘ expand) (hs.comp (hf.comp he))
  exact ⟨expand x, (inv (f (expand x))).symm.trans (congrArg expand hx)⟩

/-- If a point `p` were omitted, normalizing the displacement `p - Φ b`
to radius `R` would give a fixed-point-free self-map of the ball. -/
theorem surjective_of_boundary [NormedSpace ℝ E] (hR : 0 < R) (hB : Brouwer E R)
    {Φ : Disk E R → Disk E R} (hΦ : Continuous Φ)
    (hfix : ∀ b : Disk E R, ‖(b : E)‖ = R → Φ b = b) :
    Function.Surjective Φ := by
  intro p
  by_contra hmiss
  let v (b : Disk E R) := (p : E) - (Φ b : E)
  have hv (b) : 0 < ‖v b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
    hmiss ⟨b, Subtype.ext h.symm⟩)
  let a (b) := R / ‖v b‖
  have ha (b) : 0 < a b := div_pos hR (hv b)
  have hs (b) : ‖a b • v b‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (ha b).le]
    exact div_mul_cancel₀ R (hv b).ne'
  let f (b) : Disk E R := ⟨a b • v b, by
    rw [Metric.mem_closedBall, dist_zero_right, hs]⟩
  have hc : Continuous v := continuous_const.sub (continuous_subtypeVal.comp hΦ)
  have hf : Continuous f :=
    ((continuous_const.div hc.norm (fun b => (hv b).ne')).smul hc).subtype_mk _
  obtain ⟨b, hb⟩ := hB f hf
  have hbR : ‖(b : E)‖ = R := by
    rw [← hb]
    exact hs b
  have heq : a b • ((p : E) - (Φ b : E)) = (b : E) := congrArg Subtype.val hb
  rw [hfix b hbR, smul_sub] at heq
  have hid : (1 + a b) • (b : E) = a b • (p : E) := by
    rw [add_smul, one_smul]
    exact (sub_eq_iff_eq_add.mp heq).symm
  have hnorm := congrArg norm hid
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha b).le,
    Real.norm_of_nonneg (by linarith [ha b] : 0 ≤ 1 + a b), hbR] at hnorm
  linarith [mul_le_mul_of_nonneg_left (disk_norm p) (ha b).le]

/-- The first time on the sphere, capped at the terminal time. This
specification includes initial and terminal contacts and no contact. -/
structure IsStop (R T : ℝ) (u : ℝ → E) (t : ℝ) : Prop where
  time : t ∈ Icc 0 T
  before : ∀ s ∈ Ico 0 t, ‖u s‖ < R
  inside : ‖u t‖ ≤ R
  hit : t < T → ‖u t‖ = R

theorem IsStop.unique {u : ℝ → E} {s t : ℝ} (hs : IsStop R T u s)
    (ht : IsStop R T u t) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd (hs.hit (h.trans_le ht.time.2)) (ht.before s ⟨hs.time.1, h⟩).ne
  · exact h
  · exact absurd (ht.hit (h.trans_le hs.time.2)) (hs.before t ⟨ht.time.1, h⟩).ne

/-- One needs the path only up to the horizon or some point on or
outside the sphere. No continuation to the horizon is required after exit. -/
theorem exists_stop {u : ℝ → E} (h0 : ‖u 0‖ ≤ R) {a : ℝ} (ha : a ∈ Icc 0 T)
    (hc : ContinuousOn u (Icc 0 a)) (hend : a = T ∨ R ≤ ‖u a‖) :
    ∃ t ≤ a, IsStop R T u t := by
  let A := {s | s ∈ Icc 0 a ∧ ‖u s‖ = R}
  have reach (s : ℝ) (hs : s ∈ Icc 0 a) (h : R ≤ ‖u s‖) :
      ∃ r ∈ A, r ≤ s := by
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc hs.1
      (hc.norm.mono (Icc_subset_Icc_right hs.2)) (show R ∈ Icc ‖u 0‖ ‖u s‖ from ⟨h0, h⟩)
    exact ⟨r, ⟨⟨hr.1, hr.2.trans hs.2⟩, he⟩, hr.2⟩
  by_cases hA : A.Nonempty
  · have hclosed : IsClosed A := isClosed_Icc.isClosed_eq hc.norm continuousOn_const
    have hcompact : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed fun _ h => h.1
    obtain ⟨t, ht, hmin⟩ := hcompact.exists_isLeast hA
    refine ⟨t, ht.1.2, ⟨ht.1.1, ht.1.2.trans ha.2⟩, ?_, ht.2.le, fun _ => ht.2⟩
    intro s hs
    by_contra! h
    obtain ⟨r, hr, hrs⟩ := reach s ⟨hs.1, hs.2.le.trans ht.1.2⟩ h
    exact hs.2.not_ge ((hmin hr).trans hrs)
  · have hlt (s) (hs : s ∈ Icc 0 a) : ‖u s‖ < R := by
      by_contra! h
      obtain ⟨r, hr, _⟩ := reach s hs h
      exact hA ⟨r, hr⟩
    have ha' := hlt a ⟨ha.1, le_rfl⟩
    have he := hend.resolve_right ha'.not_ge
    exact ⟨a, le_rfl, ha, fun s hs => hlt s ⟨hs.1, hs.2.le⟩, ha'.le,
      fun h => absurd he h.ne⟩

section Dependence

variable {B : Type*} [TopologicalSpace B] {u : B → ℝ → E} {b : B} {a : ℝ}

/-- Continuous dependence up to time `a` on the reference path. The
comparison with a nearby path is needed only up to and including its
first contact. This allows the two lifespans to differ. -/
def DependsUpTo (u : B → ℝ → E) (b : B) (R a : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ c in 𝓝 b, ∀ s ∈ Icc 0 a,
    (∀ r ∈ Ico 0 s, ‖u c r‖ < R) → dist (u c s) (u b s) < ε

/-- Uniform dependence in the data on the intersection of the two
intervals of existence. The lifespans themselves can be discontinuous. -/
def OverlapContinuous (u : B → ℝ → E) (a : B → ℝ) : Prop :=
  ∀ b, ∀ ε > 0, ∀ᶠ c in 𝓝 b,
    ∀ s ∈ Icc 0 (min (a b) (a c)), dist (u c s) (u b s) < ε

theorem OverlapContinuous.comp {a : B → ℝ} (hd : OverlapContinuous u a)
    {f : E → X} (hf : UniformContinuous f) :
    OverlapContinuous (fun b s => f (u b s)) a := by
  intro b ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  filter_upwards [hd b δ hδ] with c hc
  exact fun s hs => h (hc s hs)

theorem OverlapContinuous.dependsUpTo {a : B → ℝ} (hd : OverlapContinuous u a)
    (ha : a b ≤ T) (hcover : ∀ c, a c = T ∨ ∃ t ∈ Ico 0 (a c), ‖u c t‖ = R) :
    DependsUpTo u b R (a b) := by
  intro ε hε
  filter_upwards [hd b ε hε] with c hc
  intro s hs hbefore
  have hsc : s ≤ a c := by
    rcases hcover c with h | ⟨t, ht, he⟩
    · exact hs.2.trans (ha.trans_eq h.symm)
    · exact le_of_not_gt fun h => (hbefore t ⟨ht.1, ht.2.trans h⟩).ne he
  exact hc s ⟨hs.1, le_min hs.2 hsc⟩

/-- The reference solution is followed to the horizon or to a strict
overshoot. Its values after this window play no role. -/
structure Window (u : B → ℝ → E) (b : B) (R T a : ℝ) : Prop where
  time : a ∈ Icc 0 T
  path : ContinuousOn (u b) (Icc 0 a)
  depend : DependsUpTo u b R a
  end_or_out : a = T ∨ R < ‖u b a‖

/-- Only arbitrarily close strict overshoots after a first hit before
the horizon are required. In particular there is no terminal transversality
condition. -/
def Crosses (R T : ℝ) (v : ℝ → E) : Prop :=
  ∀ t, IsStop R T v t → t < T → ∀ r > t, ∃ s ∈ Ioo t r, R < ‖v s‖

theorem Window.exists_stop (hw : Window u b R T a) (h0 : ‖u b 0‖ ≤ R) :
    ∃ t, IsStop R T (u b) t := by
  obtain ⟨t, _, ht⟩ := ExactFluid.Positive.exists_stop h0 hw.time hw.path
    (hw.end_or_out.imp_right le_of_lt)
  exact ⟨t, ht⟩

theorem Window.stop_le (hw : Window u b R T a) {t : ℝ} (ht : IsStop R T (u b) t) :
    t ≤ a := by
  rcases hw.end_or_out with h | h
  · exact h.symm ▸ ht.time.2
  · exact le_of_not_gt fun hlt => (ht.before a ⟨hw.time.1, hlt⟩).not_ge h.le

/-- On a compact interval before the reference hit, a nearby path is
strictly inside at every time up to and including its putative first hit.
This excludes early hits without assuming a common lifespan. -/
theorem Window.eventually_inside (hw : Window u b R T a) {t r : ℝ}
    (ht : IsStop R T (u b) t) (hr : 0 ≤ r) (hrt : r < t) :
    ∀ᶠ c in 𝓝 b, ∀ s ∈ Icc 0 r, (∀ z ∈ Ico 0 s, ‖u c z‖ < R) → ‖u c s‖ < R := by
  have sub : Icc 0 r ⊆ Icc 0 a := Icc_subset_Icc_right (hrt.le.trans (hw.stop_le ht))
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr)
    (hw.path.norm.mono sub)
  have hlt := ht.before m ⟨hm.1, hm.2.trans_lt hrt⟩
  filter_upwards [hw.depend _ (sub_pos.mpr hlt)] with c hc
  intro s hs hbefore
  have hdist := hc s (sub hs) hbefore
  have hsm : ‖u b s‖ ≤ ‖u b m‖ := hmax hs
  linarith [norm_sub_norm_le (u c s) (u b s), dist_eq_norm (u c s) (u b s)]

/-- The two one-sided arguments for the capped hitting time. The lower
bound uses compactness before the hit. The upper bound uses one strict
overshoot in the window, or simply the cap in the terminal case. -/
theorem Window.continuousAt_stop (hw : Window u b R T a) (hx : Crosses R T (u b))
    {τ : B → ℝ} (hτ : ∀ c, IsStop R T (u c) (τ c)) : ContinuousAt τ b := by
  have ht := hτ b
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases hr0 : 0 ≤ r
    · filter_upwards [hw.eventually_inside ht hr0 hr] with c hc
      by_contra! h
      exact (hc _ ⟨(hτ c).time.1, h⟩ (hτ c).before).ne
        ((hτ c).hit (h.trans_lt (hr.trans_le ht.time.2)))
    · exact Eventually.of_forall fun c => (lt_of_not_ge hr0).trans_le (hτ c).time.1
  · intro r hr
    by_cases hT : τ b < T
    · have hta : τ b < a := by
        refine lt_of_le_of_ne (hw.stop_le ht) ?_
        intro he
        rcases hw.end_or_out with h | h
        · exact hT.ne (he.trans h)
        · exact h.not_ge (he ▸ ht.inside)
      obtain ⟨s, hs, hout⟩ := hx _ ht hT (min r a) (lt_min hr hta)
      obtain ⟨hsr, hsa⟩ := lt_min_iff.mp hs.2
      have hs0 := ht.time.1.trans hs.1.le
      filter_upwards [hw.depend _ (sub_pos.mpr hout)] with c hc
      by_contra! h
      have hd := hc s ⟨hs0, hsa.le⟩ fun z hz =>
        (hτ c).before z ⟨hz.1, hz.2.trans (hsr.trans_le h)⟩
      rw [dist_comm, dist_eq_norm] at hd
      linarith [(hτ c).before s ⟨hs0, hsr.trans_le h⟩, norm_sub_norm_le (u b s) (u c s)]
    · exact Eventually.of_forall fun c =>
        (hτ c).time.2.trans_lt ((le_of_not_gt hT).trans_lt hr)

/-- Evaluation at the varying first hit is continuous, including at
data which first touch at the terminal time and at boundary data. -/
theorem Window.continuousAt_exit (hw : Window u b R T a) (hx : Crosses R T (u b))
    {τ : B → ℝ} (hτ : ∀ c, IsStop R T (u c) (τ c)) :
    ContinuousAt (fun c => u c (τ c)) b := by
  have ht := hτ b
  have hc := hw.continuousAt_stop hx hτ
  have hev : ∀ᶠ c in 𝓝 b, τ c ∈ Icc 0 a := by
    rcases hw.end_or_out with ha | ha
    · exact Eventually.of_forall fun c => ha.symm ▸ (hτ c).time
    · have hlt : τ b < a := lt_of_le_of_ne (hw.stop_le ht) fun he =>
        ha.not_ge (he ▸ ht.inside)
      filter_upwards [hc.tendsto.eventually (gt_mem_nhds hlt)] with c h
      exact ⟨(hτ c).time.1, le_of_lt h⟩
  have hlim : Tendsto τ (𝓝 b) (𝓝[Icc 0 a] (τ b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc, hev⟩
  have heval := (hw.path (τ b) ⟨ht.time.1, hw.stop_le ht⟩).tendsto.comp hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hev, hw.depend _ (half_pos hε),
    Metric.tendsto_nhds.mp heval _ (half_pos hε)] with c hca hd hl
  exact (dist_triangle _ (u b (τ c)) _).trans_lt
    ((add_lt_add (hd _ hca (hτ c).before) hl).trans_eq (add_halves ε))

end Dependence

section RadialGrowth

open MeasureTheory

/-- The radial estimate of the modified equation in an annulus containing
the exit sphere. Absolute continuity excludes a singular change of radius
invisible to the almost-everywhere derivative. -/
structure RadialGrowth (v : ℝ → E) (a lo hi : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval (fun s => ‖v s‖ ^ 2) 0 a
  growth : ∀ᵐ s ∂volume, s ∈ Icc 0 a → ‖v s‖ ∈ Icc lo hi →
    2 * ‖v s‖ ^ 2 ≤ deriv (fun r => ‖v r‖ ^ 2) s

variable {v : ℝ → E} {a lo hi t : ℝ}

/-- Absolute continuity of the slow curve gives the regularity required
for the squared radius without any differentiability of the norm. -/
theorem RadialGrowth.of_ac (hac : AbsolutelyContinuousOnInterval v 0 a)
    (hg : ∀ᵐ s ∂volume, s ∈ Icc 0 a → ‖v s‖ ∈ Icc lo hi →
      2 * ‖v s‖ ^ 2 ≤ deriv (fun r => ‖v r‖ ^ 2) s) : RadialGrowth v a lo hi := by
  have hn := lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hac
  exact ⟨by simpa only [sq, Pi.mul_def, Function.comp_def] using hn.mul hn, hg⟩

/-- Integrate the radial inequality over any interval within the annulus. -/
theorem RadialGrowth.gain (hg : RadialGrowth v a lo hi) (hlo : 0 < lo)
    {s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ a)
    (hann : ∀ r ∈ Icc t s, ‖v r‖ ∈ Icc lo hi) :
    (s - t) * (2 * lo ^ 2) ≤ ‖v s‖ ^ 2 - ‖v t‖ ^ 2 := by
  have sub : Icc t s ⊆ Icc 0 a := Icc_subset_Icc ht hs
  have hac : AbsolutelyContinuousOnInterval (fun r => ‖v r‖ ^ 2) t s :=
    hg.ac.mono (by rw [uIcc_of_le hts, uIcc_of_le (ht.trans (hts.trans hs))]; exact sub)
  have bound : (fun _ : ℝ => 2 * lo ^ 2) ≤ᵐ[volume.restrict (Icc t s)]
      deriv (fun r => ‖v r‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae hg.growth, ae_restrict_mem measurableSet_Icc] with r h hr
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlo.le (hann r hr).1 2) (by norm_num)) (h (sub hr) (hann r hr))
  have h := intervalIntegral.integral_mono_ae_restrict hts intervalIntegrable_const
    hac.intervalIntegrable_deriv bound
  rw [intervalIntegral.integral_const, smul_eq_mul, hac.integral_deriv_eq_sub] at h
  exact h

/-- In the paper the three radii `lo, R, hi` are `2δ, 3δ, 4δ`. -/
theorem RadialGrowth.overshoot (hg : RadialGrowth v a lo hi)
    (hlo : 0 < lo) (hl : lo < R) (hh : R < hi)
    (hc : ContinuousOn v (Icc 0 a)) (ht : t ∈ Ico 0 a) (he : ‖v t‖ = R)
    (r : ℝ) (hr : t < r) : ∃ s ∈ Ioo t (min r a), R < ‖v s‖ := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hc.norm t ⟨ht.1, ht.2.le⟩) _ (lt_min (sub_pos.mpr hl) (sub_pos.mpr hh))
  obtain ⟨s, hts, hs⟩ := exists_between (lt_min (lt_min hr ht.2) (lt_add_of_pos_right t hδ))
  obtain ⟨hsa, hδs⟩ := lt_min_iff.mp hs
  have hs' := (lt_min_iff.mp hsa).2.le
  have hann (u : ℝ) (hu : u ∈ Icc t s) : ‖v u‖ ∈ Icc lo hi := by
    have huδ : dist u t < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2]
    have hdist := hclose ⟨ht.1.trans hu.1, hu.2.trans hs'⟩ huδ
    change dist ‖v u‖ ‖v t‖ < min (R - lo) (hi - R) at hdist
    rw [Real.dist_eq, he] at hdist
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hdist
    exact ⟨by linarith [(abs_lt.mp h₁).1], by linarith [(abs_lt.mp h₂).2]⟩
  have gain := hg.gain hlo ht.1 hts.le hs' hann
  have pos : 0 < (s - t) * (2 * lo ^ 2) := mul_pos (sub_pos.mpr hts) (by positivity)
  rw [he] at gain
  exact ⟨s, ⟨hts, hsa⟩, (sq_lt_sq₀ (hlo.trans hl).le (norm_nonneg _)).mp
    (sub_pos.mp (pos.trans_le gain))⟩

/-- Pass from dependence through the first contact (or to the horizon)
and radial growth to both shooting hypotheses. -/
theorem window_and_crosses_of_growth {B : Type*} [TopologicalSpace B]
    {u : B → ℝ → E} {b : B} (ha : a ∈ Icc 0 T)
    (hcover : a = T ∨ ∃ t ∈ Ico 0 a, ‖u b t‖ = R)
    (hc : ContinuousOn (u b) (Icc 0 a))
    (hdep : DependsUpTo u b R a)
    (hg : RadialGrowth (u b) a lo hi) (hlo : 0 < lo) (hl : lo < R) (hh : R < hi) :
    (∃ s, Window u b R T s) ∧ Crosses R T (u b) := by
  constructor
  · rcases hcover with h | ⟨t, ht, he⟩
    · exact ⟨a, ha, hc, hdep, Or.inl h⟩
    · obtain ⟨s, hs, ho⟩ := hg.overshoot hlo hl hh hc ht he a ht.2
      have hsa := (lt_min_iff.mp hs.2).2.le
      refine ⟨s, ⟨ht.1.trans hs.1.le, hsa.trans ha.2⟩, hc.mono (Icc_subset_Icc_right hsa),
        ?_, Or.inr ho⟩
      intro ε hε
      filter_upwards [hdep ε hε] with c hc'
      exact fun r hr => hc' r ⟨hr.1, hr.2.trans hsa⟩
  · intro t ht hT r hr
    have hta : t < a := by
      rcases hcover with h | ⟨s, hs, he⟩
      · rwa [h]
      · exact lt_of_le_of_lt (le_of_not_gt fun h => (ht.before s ⟨hs.1, h⟩).ne he) hs.2
    obtain ⟨s, hs, ho⟩ := hg.overshoot hlo hl hh hc ⟨ht.time.1, hta⟩ (ht.hit hT) r hr
    exact ⟨s, ⟨hs.1, (lt_min_iff.mp hs.2).1⟩, ho⟩

end RadialGrowth

section Shooting

variable {u : Disk E R → ℝ → E} {τ : Disk E R → ℝ}

/-- Take the slow coordinate at the capped first hit. -/
def exitMap (u : Disk E R → ℝ → E) (τ : Disk E R → ℝ)
    (hτ : ∀ b, IsStop R T (u b) (τ b)) : Disk E R → Disk E R :=
  fun b => ⟨u b (τ b), by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hτ b).inside⟩

theorem continuous_exitMap (hτ : ∀ b, IsStop R T (u b) (τ b))
    (hw : ∀ b, ∃ a, Window u b R T a) (hx : ∀ b, Crosses R T (u b)) :
    Continuous (exitMap u τ hτ) := by
  have hc : Continuous fun b => u b (τ b) := continuous_iff_continuousAt.mpr fun b =>
    (hw b).choose_spec.continuousAt_exit (hx b) hτ
  exact hc.subtype_mk _

theorem exitMap_boundary (hτ : ∀ b, IsStop R T (u b) (τ b))
    (h0 : ∀ b : Disk E R, u b 0 = (b : E)) (b : Disk E R) (hb : ‖(b : E)‖ = R) :
    exitMap u τ hτ b = b := by
  have ht : τ b = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (hτ b).time.1
    have hlt := (hτ b).before 0 ⟨le_rfl, h⟩
    rw [h0, hb] at hlt
    exact hlt.false
  exact Subtype.ext (show u b (τ b) = (b : E) by rw [ht, h0])

/-- Every interior target is reached at the true terminal time, along a
trajectory strictly inside the slow ball on the entire closed interval. -/
theorem shoot [NormedSpace ℝ E] (hR : 0 < R) (hB : Brouwer E R)
    (h0 : ∀ b : Disk E R, u b 0 = (b : E))
    (hw : ∀ b, ∃ a, Window u b R T a) (hx : ∀ b, Crosses R T (u b))
    {x : E} (hxR : ‖x‖ < R) :
    ∃ b, u b T = x ∧ ∀ s ∈ Icc 0 T, ‖u b s‖ < R := by
  have stops (b) : ∃ t, IsStop R T (u b) t :=
    (hw b).choose_spec.exists_stop (by rw [h0]; exact disk_norm b)
  choose τ hτ using stops
  let p : Disk E R := ⟨x, by rw [Metric.mem_closedBall, dist_zero_right]; exact hxR.le⟩
  obtain ⟨b, hb⟩ := surjective_of_boundary hR hB (continuous_exitMap hτ hw hx)
    (exitMap_boundary hτ h0) p
  have hu : u b (τ b) = x := congrArg Subtype.val hb
  have ht : τ b = T := by
    refine le_antisymm (hτ b).time.2 (le_of_not_gt fun h => ?_)
    exact hxR.ne ((congrArg norm hu).symm.trans ((hτ b).hit h))
  rw [ht] at hu
  refine ⟨b, hu, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with h | h
  · rwa [h, hu]
  · exact (hτ b).before s ⟨hs.1, h.trans_eq ht.symm⟩

end Shooting

/-- Approximants may differ for every horizon. The comparison error
vanishes independently of which shot was selected. -/
theorem mem_of_comparison {K : Set X} (hK : IsClosed K) {x : X} {err : ℝ → ℝ}
    (hlim : Tendsto err atTop (𝓝 0))
    (h : ∀ T > 0, ∃ y ∈ K, ‖y - x‖ ≤ err T) : x ∈ K := by
  apply hK.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨T, hT, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨y, hy, hd⟩ := h T hT
  exact ⟨y, hy, by rw [dist_comm, dist_eq_norm]; exact hd.trans_lt hsmall⟩

theorem exp_comparison_tendsto (A : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun T : ℝ => A * Real.exp (-γ * T)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop hγ)
  simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using h.const_mul A

section Evolution

variable [NormedSpace ℝ E] [NormedSpace ℝ X]

/-- The data to which the forward continuation lemma applies. -/
abbrev Data (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E) (K : Set X) (R d : ℝ) :=
  {v : X // v ∈ K ∧ ‖π (v - M)‖ ≤ R ∧ ‖v - M - ι (π (v - M))‖ ≤ d}

/-- The portion of the forward theory needed for one horizon.
`Solves T F` denotes the concrete evolution on the translated interval
[0,T]. Outside their local time windows the paths can be filled arbitrarily.
The continuation and sign claims are used only on paths that stay strictly
inside the slow ball. No regularity in time of the fast part is assumed. -/
structure Forward (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E) (K : Set X)
    (R d D T : ℝ) (Solves : ℝ → (ℝ → X) → Prop)
    (flow : Data M ι π K R d → ℝ → X) : Prop where
  start : ∀ z, flow z 0 = (z : X)
  window : ∀ z, ∃ a, Window (fun w s => π (flow w s - M)) z R T a
  crosses : ∀ z, Crosses R T (fun s => π (flow z s - M))
  continuation : ∀ z, (∀ s ∈ Icc 0 T, ‖π (flow z s - M)‖ < R) →
    Solves T (flow z) ∧ ∀ s ∈ Icc 0 T,
      flow z s ∈ K ∧ ‖flow z s - M - ι (π (flow z s - M))‖ ≤ D

variable {M : X} {ι : E →L[ℝ] X} {π : X →L[ℝ] E} {K : Set X}
    {d D : ℝ} {Solves : ℝ → (ℝ → X) → Prop}

/-- Construct the shooting interface from local solutions. The lifespan
`a z` ends at the horizon or strictly after a contact. Uniform dependence
of the full state on the overlap of two lifespans suffices. Absolute
continuity and the radial inequality are only needed for the slow norm. -/
theorem Forward.of_lifespans {flow : Data M ι π K R d → ℝ → X}
    (a : Data M ι π K R d → ℝ) {lo hi : ℝ} (hlo : 0 < lo) (hl : lo < R) (hh : R < hi)
    (hstart : ∀ z, flow z 0 = (z : X))
    (ha : ∀ z, a z ∈ Icc 0 T)
    (hcover : ∀ z, a z = T ∨ ∃ t ∈ Ico 0 (a z), ‖π (flow z t - M)‖ = R)
    (hdep : OverlapContinuous flow a)
    (hpath : ∀ z, ContinuousOn (fun s => π (flow z s - M)) (Icc 0 (a z)))
    (hg : ∀ z, RadialGrowth (fun s => π (flow z s - M)) (a z) lo hi)
    (hsol : ∀ z, Solves (a z) (flow z))
    (hb : ∀ z, ∀ s ∈ Icc 0 (a z),
      flow z s ∈ K ∧ ‖flow z s - M - ι (π (flow z s - M))‖ ≤ D) :
    Forward M ι π K R d D T Solves flow := by
  let u (z : Data M ι π K R d) (s : ℝ) := π (flow z s - M)
  have hu : OverlapContinuous u a := hdep.comp
    (π.uniformContinuous.comp (uniformContinuous_id.sub uniformContinuous_const))
  have aux (z) : (∃ s, Window u z R T s) ∧ Crosses R T (u z) :=
    window_and_crosses_of_growth (ha z) (hcover z) (hpath z)
      (hu.dependsUpTo (ha z).2 hcover) (hg z) hlo hl hh
  refine ⟨hstart, fun z => (aux z).1, fun z => (aux z).2, ?_⟩
  intro z hinside
  rcases hcover z with h | ⟨t, ht, he⟩
  · rw [← h]
    exact ⟨hsol z, hb z⟩
  · exact absurd he (hinside t ⟨ht.1, ht.2.le.trans (ha z).2⟩).ne

theorem IsSection.reach (hR : 0 < R) (hB : Brouwer E R)
    {F : Disk E R → X} (hF : IsSection M ι π K d F)
    {flow : Data M ι π K R d → ℝ → X} (hf : Forward M ι π K R d D T Solves flow)
    {x : E} (hx : ‖x‖ < R) :
    ∃ b : Disk E R, ∃ v : ℝ → X, v 0 = F b ∧ Solves T v ∧ π (v T - M) = x ∧
      ∀ s ∈ Icc 0 T, v s ∈ K ∧ ‖π (v s - M)‖ < R ∧ ‖v s - M - ι (π (v s - M))‖ ≤ D := by
  let z (b : Disk E R) : Data M ι π K R d :=
    ⟨F b, hF.mem b, by rw [hF.slow]; exact disk_norm b, by rw [hF.slow]; exact hF.fast b⟩
  have hz : Continuous z := hF.continuous.subtype_mk _
  let u (b : Disk E R) (s : ℝ) := π (flow (z b) s - M)
  have h0 (b : Disk E R) : u b 0 = (b : E) := by
    unfold u
    rw [hf.start]
    exact hF.slow b
  have hw (b) : ∃ a, Window u b R T a := by
    obtain ⟨a, ha⟩ := hf.window (z b)
    exact ⟨a, ha.time, ha.path,
      fun ε he => hz.continuousAt.tendsto.eventually (ha.depend ε he), ha.end_or_out⟩
  obtain ⟨b, he, hi⟩ := shoot hR hB h0 hw (fun b => hf.crosses (z b)) hx
  obtain ⟨hv, hbounds⟩ := hf.continuation (z b) hi
  exact ⟨b, flow (z b), hf.start _, hv, he,
    fun s hs => ⟨(hbounds s hs).1, hi s hs, (hbounds s hs).2⟩⟩

/-- The comparison input is a bound for arbitrary confined solutions.
It involves neither the sign of their data nor a shooting assertion. -/
def Comparison (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E) (R D : ℝ)
    (Solves : ℝ → (ℝ → X) → Prop) (G : E → X) (err : ℝ → ℝ) : Prop :=
  ∀ T > 0, ∀ v : ℝ → X, Solves T v →
    (∀ s ∈ Icc 0 T, ‖π (v s - M)‖ ≤ R ∧ ‖v s - M - ι (π (v s - M))‖ ≤ D) →
    ‖v T - G (π (v T - M))‖ ≤ err T

/-- Transfer a fast-coordinate estimate on the paper's interval [-T,0]
to the full-state comparison on [0,T]. The only translation input concerns
which paths solve the concrete equation. -/
theorem Comparison.of_past {Past : ℝ → (ℝ → X) → Prop} {h : E → X} {err : ℝ → ℝ}
    (shift : ∀ T > 0, ∀ v, Solves T v → Past T (fun s => v (s + T)))
    (bound : ∀ T > 0, ∀ v, Past T v →
      (∀ s ∈ Icc (-T) 0, ‖π (v s - M)‖ ≤ R ∧ ‖v s - M - ι (π (v s - M))‖ ≤ D) →
      ‖v 0 - M - ι (π (v 0 - M)) - h (π (v 0 - M))‖ ≤ err T) :
    Comparison M ι π R D Solves (fun x => M + ι x + h x) err := by
  intro T hT v hv hb
  have ht := bound T hT _ (shift T hT v hv) fun s hs =>
    hb (s + T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa only [zero_add, sub_add_eq_sub_sub] using ht

/-- Closed-set form of positivity. It is enough to preserve membership
in a closed set along finite solutions with the smaller initial bound. -/
theorem graph_mem (hR : 0 < R) (hB : Brouwer E R) (hK : IsClosed K)
    {F : Disk E R → X} (hF : IsSection M ι π K d F)
    (hf : ∀ T > 0, ∃ flow, Forward M ι π K R d D T Solves flow)
    {G : E → X} {err : ℝ → ℝ} (hc : Comparison M ι π R D Solves G err)
    (hlim : Tendsto err atTop (𝓝 0)) {x : E} (hx : ‖x‖ < R) : G x ∈ K := by
  apply mem_of_comparison hK hlim
  intro T hT
  obtain ⟨flow, hflow⟩ := hf T hT
  obtain ⟨_, v, _, hv, he, hb⟩ := hF.reach hR hB hflow hx
  have hdist := hc T hT v hv fun s hs => ⟨(hb s hs).2.1.le, (hb s hs).2.2⟩
  rw [he] at hdist
  exact ⟨v T, (hb T ⟨hT.le, le_rfl⟩).1, hdist⟩

/-- If the graph is continuous on its closed domain, positivity extends
to the boundary by density. Shooting itself only needs interior targets. -/
theorem graph_mem_closedBall (hR : 0 < R) (hB : Brouwer E R) (hK : IsClosed K)
    {F : Disk E R → X} (hF : IsSection M ι π K d F)
    (hf : ∀ T > 0, ∃ flow, Forward M ι π K R d D T Solves flow)
    {G : E → X} {err : ℝ → ℝ} (hc : Comparison M ι π R D Solves G err)
    (hlim : Tendsto err atTop (𝓝 0)) (hG : ContinuousOn G (closedBall 0 R)) :
    MapsTo G (closedBall 0 R) K := by
  have hint : MapsTo G (ball 0 R) K := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact graph_mem hR hB hK hF hf hc hlim hx
  rw [← closure_ball (0 : E) hR.ne'] at hG ⊢
  exact fun x hx => hK.closure_subset (hint.closure_of_continuousOn hG hx)

/-- Positivity of the graph in Theorem 2.1. In the paper take `R = 3δ`,
`S = 4δ`, `d = cδ`, `D = δ` and `A = Cδ`. The bounds on the negative
part are the input from the tail estimate. Brouwer is an explicit
hypothesis on the slow ball. -/
theorem graph_positive [CompleteSpace E] [Lattice X] [IsOrderedAddMonoid X]
    [OrderClosedTopology X] (M : X) (ι : E →L[ℝ] X) (π : X →L[ℝ] E)
    (hπι : ∀ z, π (ι z) = z) (h : E → X)
    {η A γ : ℝ} {L : ℝ≥0} (hR : 0 < R) (hRS : R ≤ S) (hB : Brouwer E R)
    (hbound : ∀ z ∈ closedBall (0 : E) S, ‖(M + ι z)⁻‖ ≤ η)
    (hlip : LipschitzOnWith L (fun z => (M + ι z)⁻) (closedBall 0 S))
    (hL : ‖π‖₊ * L < 1) (hη : ‖π‖ * η ≤ S - R) (hd : η + ‖ι‖ * (‖π‖ * η) ≤ d)
    (hf : ∀ T > 0, ∃ flow, Forward M ι π (Ici 0) R d D T Solves flow)
    (hc : Comparison M ι π R D Solves (fun x => M + ι x + h x)
      (fun T => A * Real.exp (-γ * T))) (hγ : 0 < γ)
    {x : E} (hx : ‖x‖ < R) : 0 ≤ M + ι x + h x := by
  obtain ⟨F, hF, _⟩ := positiveSection M ι π hπι hR.le hRS hbound hlip hL hη hd
  exact graph_mem hR hB isClosed_Ici hF hf hc (exp_comparison_tendsto A hγ) hx

/-- All sufficiently small scales, in the notation of the paper. The
comparison prefactor may depend on the scale but must be uniform in the
horizon. Continuity of the graph on its domain includes boundary targets. -/
theorem eventually_graph_positive [CompleteSpace E] [Lattice X] [IsOrderedAddMonoid X]
    [OrderClosedTopology X] {M : X} (hM : 0 ≤ M) (ι : E →L[ℝ] X) (π : X →L[ℝ] E)
    (hπι : ∀ z, π (ι z) = z) (hB : Brouwer E 1)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (L : ℝ → ℝ≥0)
    (hL : Tendsto (fun δ => (L δ : ℝ)) (𝓝[>] 0) (𝓝 0))
    (hrho : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      LipschitzOnWith (L δ) (fun z => (M + (2 : ℝ) • ι z)⁻) (closedBall 0 (2 * δ)))
    (h : ℝ → E → X) (evolution : ℝ → ℝ → (ℝ → X) → Prop) (A : ℝ → ℝ)
    (hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ T > 0, ∃ flow,
      Forward M ι π (Ici 0) (3 * δ) (c * δ) δ T (evolution δ) flow)
    (hcomp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Comparison M ι π (3 * δ) δ (evolution δ)
      (fun x => M + ι x + h δ x) (fun T => A δ * Real.exp (-γ * T)))
    (hcont : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContinuousOn (h δ) (closedBall 0 (3 * δ))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x : E, ‖x‖ ≤ 3 * δ → 0 ≤ M + ι x + h δ x := by
  filter_upwards [self_mem_nhdsWithin, eventually_positiveSection hM ι π hπι hc L hL hrho,
    hf, hcomp, hcont] with δ hδ hs hfδ hcδ hhδ
  change 0 < δ at hδ
  have hR : 0 < 3 * δ := by positivity
  obtain ⟨F, hF⟩ := hs
  have hg := graph_mem_closedBall hR (hB.of_unit hR) isClosed_Ici hF hfδ hcδ
    (exp_comparison_tendsto (A δ) hγ) ((continuousOn_const.add ι.continuous.continuousOn).add hhδ)
  intro x hx
  exact hg (show x ∈ closedBall (0 : E) (3 * δ) by rwa [Metric.mem_closedBall, dist_zero_right])

end Evolution

end ExactFluid.Positive
