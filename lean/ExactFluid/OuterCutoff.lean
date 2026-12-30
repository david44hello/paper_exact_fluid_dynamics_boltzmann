-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.OuterCollision

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff

/-! # Outer cutoff and source bounds

Gas contains the velocity weight. The bilinear collision map Q and the inclusion
J take values in the starred source space. The scalar coefficient θ includes κ.
All estimates are made before choosing a graph.

* rho_estimates and estimates_small give the two smallness statements
  with arbitrary fixed enlargement and arbitrary positive tolerance.
* prepare chooses the parameters simultaneously for the graph and the outer
  ball. GraphBounds.toSystem needs only the remaining forced equations and
  their linear comparison bounds.
* prepare_periodic starts from the velocity-only companion estimate R1
  and the slow X bound. N_formula recovers the physical source.
-/

open ExactFluid.Graph ExactFluid.Manifold MeasureTheory Set Filter Topology
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q : ℝ} {m : Maxwell} {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
variable {δ A η ε κ L : ℝ} {r : Rates}

def rho (M : Gas) (i : E →L[ℝ] Gas) (x : E) : Gas := (M + (2:ℝ) • i x)⁻

theorem rho_zero (hm : equilibrium q m M) : rho M i 0 = 0 := by
  simp [rho, negPart_eq_zero.mpr (equilibrium_nonneg hm)]

theorem target_eq (M : Gas) (i : E →L[ℝ] Gas) (x : E) :
    (M + (2:ℝ) • i x)⁺ = M + (2:ℝ) • i x + rho M i x :=
  sub_eq_iff_eq_add.mp (posPart_sub_negPart _)

/-- For any fixed velocity ball the truncation eventually vanishes there,
uniformly on the enlarged slow ball. -/
theorem rho_inside (hm : equilibrium q m M) (hA : 0 ≤ A) {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ x, ‖x‖ ≤ A * δ →
      ∀ᵐ z : Phase, ‖z.2‖ ≤ R → rho M i x z = 0 := by
  obtain ⟨b, hb, hm'⟩ := compact_lower_bound hm hR
  have hd : 0 < 4 * ‖i‖ * A + 1 := by positivity
  refine ⟨b / (4 * ‖i‖ * A + 1), div_pos hb hd, ?_⟩
  intro δ hδ h x hx
  exact clipped_inside (δ := A * δ) hm'
    (by linarith only [(le_div_iff₀ hd).mp h, hδ]) (by linarith [mul_nonneg hA hδ.le])

/-- The same small constant controls the Lipschitz seminorm and the
pointwise ratio to the slow norm, even on a fixed enlargement. -/
structure TailBound (M : Gas) (i : E →L[ℝ] Gas) (A δ η : ℝ) : Prop where
  size : ∀ x, ‖x‖ ≤ A * δ → ‖rho M i x‖ ≤ η * ‖x‖
  lip : ∀ x y, ‖x‖ ≤ A * δ → ‖y‖ ≤ A * δ →
    dist (rho M i x) (rho M i y) ≤ η * dist x y

theorem rho_small (hm : equilibrium q m M) (dec : VelocityDecay i)
    (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → TailBound M i A δ η := by
  obtain ⟨R, hR, hd⟩ := dec (η / 2) (by positivity)
  obtain ⟨b, hb, hm'⟩ := compact_lower_bound hm hR
  have hp : 0 < 4 * ‖i‖ * A + 1 := by positivity
  refine ⟨b / (4 * ‖i‖ * A + 1), div_pos hb hp, ?_⟩
  intro δ hδ h
  let k : ℝ≥0 := ⟨η / 2, by positivity⟩
  have hl := clipped_lipschitz (i := i) (δ := A * δ) (k := k) hm'
    (by linarith only [(le_div_iff₀ hp).mp h, hδ]) hd
  have mem (x : E) (hx : ‖x‖ ≤ A * δ) : x ∈ Metric.closedBall 0 (2 * (A * δ)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [mul_nonneg hA hδ.le]
  have lip (x y : E) (hx : ‖x‖ ≤ A * δ) (hy : ‖y‖ ≤ A * δ) :
      dist (rho M i x) (rho M i y) ≤ η * dist x y := by
    have hxy := hl.dist_le_mul x (mem x hx) y (mem y hy)
    rw [NNReal.coe_mul, NNReal.coe_ofNat, show 2 * (k : ℝ) = η from
      show 2 * (η / 2) = η by ring] at hxy
    exact hxy
  refine ⟨?_, lip⟩
  intro x hx
  simpa only [rho_zero hm, dist_zero_right] using lip x 0 hx (by rw [norm_zero]; positivity)

private theorem two_small (U V : ℝ) (hε : 0 < ε) :
    ∃ t > (0:ℝ), U * t ≤ ε ∧ V * t ≤ ε := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have small (C : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t ≤ ε :=
    ((hid.const_mul C).eventually (gt_mem_nhds (by simpa using hε : C * 0 < ε))).mono
      fun _ ht => le_of_lt ht
  exact (pos.and ((small U).and (small V))).exists

/-- The two inequalities of (ρ) with a single prescribed tolerance. -/
theorem rho_estimates (hm : equilibrium q m M) (dec : VelocityDecay i)
    (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ x, ‖x‖ ≤ A * δ → ‖rho M i x‖ ≤ ε * δ) ∧
      (∀ x y, ‖x‖ ≤ A * δ → ‖y‖ ≤ A * δ →
        dist (rho M i x) (rho M i y) ≤ ε * dist x y) := by
  obtain ⟨η, hη, hu, hv⟩ := two_small A 1 hε
  rw [one_mul] at hv
  obtain ⟨d, hd, ht⟩ := rho_small hm dec hA hη
  refine ⟨d, hd, ?_⟩
  intro δ hδ h
  have t := ht δ hδ h
  refine ⟨fun x hx => (t.size _ hx).trans ?_, fun x y hx hy =>
    (t.lip x y hx hy).trans (mul_le_mul_of_nonneg_right hv dist_nonneg)⟩
  exact (mul_le_mul_of_nonneg_left hx hη.le).trans
    (by rw [← mul_assoc, mul_comm η]; exact mul_le_mul_of_nonneg_right hu hδ.le)

/-! ## The scalar cutoff and its scaling -/

/-- The hypotheses on the coefficient used by the modified dynamics.
The norm and the Lipschitz bounds use different scales. -/
structure Damping (θ : E → ℝ) (δ κ K : ℝ) : Prop where
  range : ∀ x, θ x ∈ Icc 0 κ
  off : ∀ x, ‖x‖ ≤ δ → θ x = 0
  on : ∀ x, 2 * δ ≤ ‖x‖ → θ x = κ
  lip : ∀ x y, dist (θ x) (θ y) ≤ K * dist x y

/-- A fixed scalar cutoff. -/
structure Profile where
  value : ℝ → ℝ
  smooth : ∀ n : ℕ∞, ContDiff ℝ n value
  mono : Monotone value
  off : ∀ t, t ≤ 1 → value t = 0
  on : ∀ t, 2 ≤ t → value t = 1

def transition : Profile where
  value t := Real.smoothTransition (t - 1)
  smooth n := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  mono _ _ h := Real.smoothTransition.monotone (sub_le_sub_right h _)
  off _ ht := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
  on _ ht := Real.smoothTransition.one_of_one_le (by linarith)

namespace Profile

theorem range (p : Profile) (t : ℝ) : p.value t ∈ Icc 0 1 := by
  constructor
  · rw [← p.off (min t 1) (min_le_right _ _)]
    exact p.mono (min_le_left _ _)
  · rw [← p.on (max t 2) (le_max_right _ _)]
    exact p.mono (le_max_left _ _)

theorem lipschitz (p : Profile) : ∃ l : ℝ≥0, LipschitzWith l p.value := by
  obtain ⟨l, hl⟩ := (p.smooth 1).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (1:ℝ) 2) isCompact_Icc
  let cut := fun t : ℝ => min (max t 1) 2
  have hcut : LipschitzWith 1 cut := (LipschitzWith.id.max_const 1).min_const 2
  have mem (t : ℝ) : cut t ∈ Icc (1:ℝ) 2 :=
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have eq (t : ℝ) : p.value t = p.value (cut t) := by
    rcases le_total t 1 with ht | ht
    · rw [p.off t ht, p.off _ ((min_le_left _ _).trans (max_le ht le_rfl))]
    rcases le_total 2 t with ht' | ht'
    · rw [p.on t ht', p.on _ (le_min (ht'.trans (le_max_left _ _)) le_rfl)]
    · simp [cut, max_eq_left ht, min_eq_left ht']
  refine ⟨l, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [eq x, eq y]
  apply (hl.dist_le_mul _ (mem x) _ (mem y)).trans
  exact mul_le_mul_of_nonneg_left (by simpa using hcut.dist_le_mul x y) l.coe_nonneg

def scaled (p : Profile) (κ δ : ℝ) (x : E) := κ * p.value (‖x‖ / δ)

omit [InnerProductSpace ℝ E] in
theorem damping (p : Profile) {l : ℝ≥0} (hl : LipschitzWith l p.value)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) :
    Damping (E := E) (p.scaled κ δ) δ κ (κ * l / δ) := by
  constructor
  · intro x
    exact ⟨mul_nonneg hκ (p.range _).1, mul_le_of_le_one_right hκ (p.range _).2⟩
  · intro x hx
    rw [scaled, p.off _ ((div_le_one hδ).mpr hx), mul_zero]
  · intro x hx
    rw [scaled, p.on _ ((le_div_iff₀ hδ).mpr hx), mul_one]
  · intro x y
    rw [scaled, scaled, dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg hκ,
      ← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (hl.dist_le_mul _ _) hκ).trans ?_
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hδ]
    calc
      _ ≤ κ * (l * (dist x y / δ)) := by
        gcongr
        rw [dist_eq_norm]
        exact abs_norm_sub_norm_le _ _
      _ = _ := by ring

end Profile

/-! ## The modified source -/

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {Q : Gas →L[ℝ] Gas →L[ℝ] S} {J : Gas →L[ℝ] S}
variable {θ : E → ℝ} {K B : ℝ}

/-- The source on slow and fast coordinates. -/
def N (M : Gas) (i : E →L[ℝ] Gas) (Q : Gas →L[ℝ] Gas →L[ℝ] S)
    (J : Gas →L[ℝ] S) (θ : E → ℝ) (x : E) (z : Gas) : S :=
  Q (i x + z) (i x + z) + θ x • J (rho M i x)

/-- The same expression on the full perturbation, as used by the modified equation. -/
def source (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S) (θ : E → ℝ) (f : Gas) : S :=
  Q f f + θ (P f) • J (rho M i (P f))

theorem source_add (hi : ∀ x, P (i x) = x) (x : E) (z : Fast P) :
    source M i P Q J θ (i x + z.val) = N M i Q J θ x z.val := by
  have hz : P z.val = 0 := z.property
  simp only [source, N, map_add P, hi, hz, add_zero]

theorem N_inner (hθ : Damping θ δ κ K) {x : E} (hx : ‖x‖ ≤ δ) (z : Gas) :
    N M i Q J θ x z = Q (i x + z) (i x + z) := by
  rw [N, hθ.off _ hx, zero_smul, add_zero]

/-- No symmetry of the bounded bilinear collision operator is needed. -/
theorem collision_lip (Q : Gas →L[ℝ] Gas →L[ℝ] S) {R : ℝ} {f g : Gas}
    (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    dist (Q f f) (Q g g) ≤ 2 * ‖Q‖ * R * dist f g := by
  have hR := (norm_nonneg _).trans hf
  rw [dist_eq_norm, dist_eq_norm,
    show Q f f - Q g g = Q f (f - g) + Q (f - g) g by
      rw [map_sub, map_sub Q]
      change _ = Q f f - Q f g + (Q f g - Q g g)
      abel]
  calc
    _ ≤ ‖Q f (f - g)‖ + ‖Q (f - g) g‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖f‖ * ‖f - g‖ + ‖Q‖ * ‖f - g‖ * ‖g‖ :=
      add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _)
    _ ≤ ‖Q‖ * R * ‖f - g‖ + ‖Q‖ * ‖f - g‖ * R := by gcongr
    _ = _ := by ring

/-- The factor δ in the tail size cancels the 1/δ in the cutoff derivative. -/
theorem correction_lip (J : Gas →L[ℝ] S) (hθ : Damping θ δ κ K)
    (hK : K * δ ≤ L) (hη : 0 ≤ η) (ht : TailBound M i B δ η)
    {x y : E} (hx : ‖x‖ ≤ B * δ) (hy : ‖y‖ ≤ B * δ) (hB : 0 ≤ B) :
    dist (θ x • J (rho M i x)) (θ y • J (rho M i y)) ≤
      (κ + L * B) * ‖J‖ * η * dist x y := by
  have hκ := (hθ.range x).1.trans (hθ.range x).2
  have hJ : ‖J (rho M i x - rho M i y)‖ ≤ ‖J‖ * (η * dist x y) :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact ht.lip x y hx hy) (norm_nonneg _))
  have hj : ‖J (rho M i y)‖ ≤ ‖J‖ * (η * (B * δ)) :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ht.size y hy).trans (mul_le_mul_of_nonneg_left hy hη)) (norm_nonneg _))
  rw [dist_eq_norm, show θ x • J (rho M i x) - θ y • J (rho M i y) =
      θ x • J (rho M i x - rho M i y) + (θ x - θ y) • J (rho M i y) by
        rw [map_sub, smul_sub, sub_smul]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (hθ.range x).1, ← dist_eq_norm]
  calc
    _ ≤ κ * (‖J‖ * (η * dist x y)) + (K * dist x y) * (‖J‖ * (η * (B * δ))) :=
      add_le_add (mul_le_mul (hθ.range x).2 hJ (norm_nonneg _) hκ)
        (mul_le_mul (hθ.lip x y) hj (norm_nonneg _) (dist_nonneg.trans (hθ.lip x y)))
    _ = (κ + K * δ * B) * ‖J‖ * η * dist x y := by ring
    _ ≤ _ := by gcongr

theorem sum_norm (i : E →L[ℝ] Gas) (x : E) (z : Gas) :
    ‖i x + z‖ ≤ (‖i‖ + 1) * (‖x‖ + ‖z‖) := by
  apply (norm_add_le _ _).trans
  linarith only [i.le_opNorm x, norm_nonneg x, mul_nonneg (norm_nonneg i) (norm_nonneg z)]

theorem sum_dist (i : E →L[ℝ] Gas) (x y : E) (z w : Gas) :
    dist (i x + z) (i y + w) ≤ (‖i‖ + 1) * (dist x y + dist z w) := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, add_sub_add_comm, ← map_sub]
  exact sum_norm i _ _

/-- A simultaneous choice for the two scalar source estimates on
‖x‖, ‖f‖ ≤ Bδ. In particular the size inequality can be used on a ball
of full perturbations even if no bound on the fast component is given. -/
structure Bounds (M : Gas) (i : E →L[ℝ] Gas) (Q : Gas →L[ℝ] Gas →L[ℝ] S)
    (J : Gas →L[ℝ] S) (κ L B δ ε : ℝ) : Prop where
  Bnn : 0 ≤ B
  δpos : 0 < δ
  data : ∃ η > (0:ℝ), TailBound M i B δ η ∧
    ‖Q‖ * (B * δ) * (B * δ) + κ * (‖J‖ * (η * (B * δ))) ≤ ε * δ ∧
    2 * ‖Q‖ * (B * δ) * (‖i‖ + 1) + (κ + L * B) * ‖J‖ * η ≤ ε

/-- Fix all linear constants, the enlargement, the damping amplitude and the
bound L on δK. For every desired ε, one threshold works for all smaller δ. -/
theorem bounds_small (hm : equilibrium q m M) (dec : VelocityDecay i)
    (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S) (κ L : ℝ)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → Bounds M i Q J κ L B δ ε := by
  obtain ⟨η, hη, hu, hv⟩ := two_small
    (‖Q‖ * B * B + κ * (‖J‖ * B))
    (2 * ‖Q‖ * B * (‖i‖ + 1) + (κ + L * B) * ‖J‖) hε
  obtain ⟨d, hd, ht⟩ := rho_small hm dec hB hη
  refine ⟨min d η, lt_min hd hη, ?_⟩
  intro δ hδ h
  obtain ⟨hd', hη'⟩ := le_min_iff.mp h
  refine ⟨hB, hδ, η, hη, ht δ hδ hd', ?_, ?_⟩
  · calc
      _ = (‖Q‖ * B * B * δ + κ * (‖J‖ * B) * η) * δ := by ring
      _ ≤ (‖Q‖ * B * B * η + κ * (‖J‖ * B) * η) * δ := by gcongr
      _ ≤ ε * δ := mul_le_mul_of_nonneg_right (by rw [← add_mul]; exact hu) hδ.le
  · calc
      _ = (2 * ‖Q‖ * B * (‖i‖ + 1)) * δ + (κ + L * B) * ‖J‖ * η := by ring
      _ ≤ (2 * ‖Q‖ * B * (‖i‖ + 1)) * η + (κ + L * B) * ‖J‖ * η := by gcongr
      _ ≤ ε := by rw [← add_mul]; exact hv

/-- Common bound for the graph coordinates and the full perturbation ball. -/
theorem source_norm (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S)
    {a R t : ℝ} {f u : Gas} (ha : a ∈ Icc 0 κ) (hf : ‖f‖ ≤ R) (hu : ‖u‖ ≤ t) :
    ‖Q f f + a • J u‖ ≤ ‖Q‖ * R * R + κ * (‖J‖ * t) := by
  have hR := (norm_nonneg f).trans hf
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg ha.1]
  refine add_le_add ((Q.le_opNorm₂ f f).trans ?_) ?_
  · gcongr
  · exact mul_le_mul ha.2 ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
      (norm_nonneg _) (ha.1.trans ha.2)

namespace Bounds

variable (h : Bounds M i Q J κ L B δ ε)
include h

theorem size (hθ : Damping θ δ κ K) {x : E} {f : Gas}
    (hx : ‖x‖ ≤ B * δ) (hf : ‖f‖ ≤ B * δ) :
    ‖Q f f + θ x • J (rho M i x)‖ ≤ ε * δ := by
  obtain ⟨η, hη, ht, hs, _⟩ := h.data
  have ht' := (ht.size x hx).trans (mul_le_mul_of_nonneg_left hx hη.le)
  exact (source_norm Q J (hθ.range x) hf ht').trans hs

theorem lip (hθ : Damping θ δ κ K) (hK : K * δ ≤ L) (hL : 0 ≤ L)
    {x y : E} {z w : Gas} (hx : ‖x‖ ≤ B * δ) (hy : ‖y‖ ≤ B * δ)
    (hf : ‖i x + z‖ ≤ B * δ) (hg : ‖i y + w‖ ≤ B * δ) :
    dist (N M i Q J θ x z) (N M i Q J θ y w) ≤ ε * (dist x y + dist z w) := by
  obtain ⟨η, hη, ht, _, hl⟩ := h.data
  have hκ := (hθ.range x).1.trans (hθ.range x).2
  have hR := (norm_nonneg _).trans hf
  have hB := h.Bnn
  unfold N
  apply (dist_add_add_le _ _ _ _).trans
  refine le_trans (add_le_add (collision_lip Q hf hg)
    (correction_lip J hθ hK hη.le ht hx hy hB)) ?_
  calc
    _ ≤ 2 * ‖Q‖ * (B * δ) * ((‖i‖ + 1) * (dist x y + dist z w)) +
        (κ + L * B) * ‖J‖ * η * (dist x y + dist z w) := by
          gcongr
          · exact sum_dist i _ _ _ _
          · exact le_add_of_nonneg_right dist_nonneg
    _ = (2 * ‖Q‖ * (B * δ) * (‖i‖ + 1) + (κ + L * B) * ‖J‖ * η) *
        (dist x y + dist z w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)

end Bounds

/-- The two bounds in (N) on the sum ball of radius Aδ. -/
structure Estimates (M : Gas) (i : E →L[ℝ] Gas) (Q : Gas →L[ℝ] Gas →L[ℝ] S)
    (J : Gas →L[ℝ] S) (θ : E → ℝ) (A δ ε : ℝ) : Prop where
  size : ∀ x z, ‖x‖ + ‖z‖ ≤ A * δ → ‖N M i Q J θ x z‖ ≤ ε * δ
  lip : ∀ x y z w, ‖x‖ + ‖z‖ ≤ A * δ → ‖y‖ + ‖w‖ ≤ A * δ →
    dist (N M i Q J θ x z) (N M i Q J θ y w) ≤ ε * (dist x y + dist z w)

theorem Bounds.estimates (h : Bounds M i Q J κ L B δ ε)
    (hθ : Damping θ δ κ K) (hK : K * δ ≤ L) (hL : 0 ≤ L)
    (hA : (‖i‖ + 1) * A ≤ B) : Estimates M i Q J θ A δ ε := by
  have ball (x : E) (z : Gas) (hx : ‖x‖ + ‖z‖ ≤ A * δ) :
      ‖x‖ ≤ B * δ ∧ ‖i x + z‖ ≤ B * δ := by
    have h' : (‖i‖ + 1) * (‖x‖ + ‖z‖) ≤ B * δ := by
      exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ‖i‖ + 1)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA h.δpos.le)
    refine ⟨le_trans ?_ h', (sum_norm i x z).trans h'⟩
    exact (le_add_of_nonneg_right (norm_nonneg z)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (norm_nonneg i)))
  constructor
  · intro x z hx
    exact h.size hθ (ball x z hx).1 (ball x z hx).2
  · intro x y z w hx hy
    exact h.lip hθ hK hL (ball x z hx).1 (ball y w hy).1 (ball x z hx).2 (ball y w hy).2

/-- Uniform smallness of the modified source for every fixed enlargement.
The quantifiers allow the coefficient to vary with δ. -/
theorem estimates_small (hm : equilibrium q m M) (dec : VelocityDecay i)
    (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S) (κ : ℝ)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ (θ : E → ℝ) (K : ℝ),
      Damping θ δ κ K → K * δ ≤ L → Estimates M i Q J θ A δ ε := by
  obtain ⟨d, hd, hb⟩ := bounds_small hm dec Q J κ L
    (by positivity : 0 ≤ (‖i‖ + 1) * A) hε
  exact ⟨d, hd, fun δ hδ h θ K hθ hK => (hb δ hδ h).estimates hθ hK hL le_rfl⟩

/-- Exactly the source and damping data in Graph.System, on the kinetic
disk and the kernel of P. -/
structure GraphBounds (r : Rates) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S) (θ : E → ℝ) : Prop where
  diam : ∀ x y : Disk E r, dist x y ≤ 6 * r.δ
  θnn : ∀ x : Disk E r, 0 ≤ θ x.val
  source : ∀ (x : Disk E r) (z : Fast P), ‖z‖ ≤ r.δ →
    ‖N M i Q J θ x.val z.val‖ ≤ r.ε * r.δ
  sourceLip : ∀ (x y : Disk E r) (z w : Fast P), ‖z‖ ≤ r.δ → ‖w‖ ≤ r.δ →
    dist (N M i Q J θ x.val z.val) (N M i Q J θ y.val w.val) ≤
      r.ε * (dist x y + dist z w)
  dampLip : ∀ x y : Disk E r, dist (θ x.val) (θ y.val) ≤ r.K * dist x y

theorem Estimates.graphBounds (h : Estimates M i Q J θ 4 r.δ r.ε)
    (P : Gas →L[ℝ] E) (hθ : Damping θ r.δ κ r.K) : GraphBounds r M i P Q J θ := by
  have box (x : Disk E r) (z : Fast P) (hz : ‖z‖ ≤ r.δ) :
      ‖x.val‖ + ‖z.val‖ ≤ 4 * r.δ := by
    change ‖x.val‖ + ‖z‖ ≤ _
    linarith only [disk_bound x, hz]
  exact ⟨diameter, fun x => (hθ.range _).1, fun x z hz => h.size _ _ (box x z hz),
    fun x y z w hz hw => h.lip _ _ _ _ (box x z hz) (box y w hw),
    fun x y => hθ.lip _ _⟩

/-- Fill the nonlinear fields of Graph.System. The remaining arguments are
exactly the independently forced equations and their comparison estimates. -/
def GraphBounds.toSystem (h : GraphBounds r M i P Q J θ)
    (slow : ℝ → (ℝ → Disk E r) → (ℝ → S) → Prop)
    (fast : ℝ → (ℝ → ℝ) → (ℝ → S) → (ℝ → Fast P) → Prop)
    (slowEstimate : ∀ {T x y n n'}, slow T x n → slow T y n' → ∀ t ∈ Icc 0 T,
      ∀ D : ℝ, 0 ≤ D → (∀ s ∈ Icc 0 t, dist (n s) (n' s) ≤ D * Real.exp (r.μ * s)) →
      dist (x t) (y t) ≤ Real.exp (r.γ * t) * dist (x 0) (y 0) +
        r.C * D * ∫ s in (0 : ℝ)..t, Real.exp (r.γ * (t - s)) * Real.exp (r.μ * s))
    (fastZero : ∀ {T a n z}, fast T a n z → (∀ t ∈ Icc 0 T, 0 ≤ a t) → fast T a 0 0)
    (fastEstimate : ∀ {T a a' n n' z w}, fast T a n z → fast T a' n' w →
      ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 ≤ b →
      (∀ s ∈ Icc t T, Real.exp (-r.ν * (s - t)) *
        (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) →
      dist (z t) (w t) ≤ r.C * (Real.exp (-r.ν * (T - t)) * dist (z T) (w T) + b)) :
    Dynamics r P S where
  diam := h.diam
  N x z := OuterCutoff.N M i Q J θ x.val z.val
  θ x := θ x.val
  θnn := h.θnn
  source := h.source
  sourceLip := h.sourceLip
  dampLip := h.dampLip
  Slow := slow
  Fast := fast
  slowEstimate := slowEstimate
  fastZero := fastZero
  fastEstimate := fastEstimate

/-- On the inner disk the same source supplies the quadratic hypothesis. -/
theorem quadratic {D : Dynamics r P S} (hθ : Damping θ r.δ κ r.K)
    (eq : ∀ (x : Disk E r) (z : Fast P), ‖z‖ ≤ r.δ →
      D.N x z = N M i Q J θ x.val z.val) : Manifold.Quadratic D := by
  refine quadratic_of_bilinear i Q ?_
  intro x z hx hz
  exact (eq x z hz).trans (N_inner hθ hx _)

/-! ## One choice of constants for the graph and the outer ball -/

/-- Fixed linear constants. The strict fast gap is the one used for tracking. -/
structure Linear where
  C : ℝ
  γ : ℝ
  μ : ℝ
  ν : ℝ
  Cpos : 0 < C
  γnn : 0 ≤ γ
  gap : γ < μ
  fast : μ < ν

def Linear.amplitude (a : Linear) := a.γ + 2

theorem Linear.κnn (a : Linear) : 0 ≤ a.amplitude := add_nonneg a.γnn (by norm_num)

def Linear.rates (a : Linear) (l : ℝ≥0) (hε : 0 < ε) (hδ : 0 < δ) : Rates where
  C := a.C
  γ := a.γ
  μ := a.μ
  ν := a.ν
  δ := δ
  ε := ε
  K := a.amplitude * l / δ
  Cpos := a.Cpos
  δpos := hδ
  εnn := hε.le
  Knn := div_nonneg (mul_nonneg a.κnn l.coe_nonneg) hδ.le
  μpos := a.γnn.trans_lt a.gap
  gap := a.gap
  fast := a.fast.le

/-- The full perturbation ball has twice the room needed for the box. -/
def outerRadius (i : E →L[ℝ] Gas) (δ : ℝ) := 6 * (‖i‖ + 1) * δ

/-- The scalar inequalities for the outer ball. πₛ is the slow projection
from the starred space. These fields can be used directly in PositiveFlow
when the starred space is represented by Gas. -/
structure SizeBounds (r : Rates) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S) (πₛ : S →L[ℝ] E)
    (κ R d tail : ℝ) : Prop where
  tail_nn : 0 ≤ tail
  rho_le : ∀ x, ‖x‖ ≤ ‖P‖ * R → ‖rho M i x‖ ≤ tail
  source_le : ‖Q‖ * R * R + κ * (‖J‖ * tail) ≤ r.ε * r.δ
  small : ‖πₛ‖ * (r.ε * r.δ) ≤ 2 * r.δ
  fast_le : r.C * (d + r.ε * r.δ) ≤ r.δ
  start_le : d ≤ r.δ
  box : ‖i‖ * (3 * r.δ) + r.δ ≤ R / 2

/-- Data independent of any proposed slow or fast path. -/
structure Prepared (r : Rates) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (Q : Gas →L[ℝ] Gas →L[ℝ] S) (J : Gas →L[ℝ] S) (πₛ : S →L[ℝ] E)
    (θ : E → ℝ) (c : ℝ) : Prop where
  damping : Damping θ r.δ (r.γ + 2) r.K
  graph : GraphBounds r M i P Q J θ
  small : r.Small
  gap : r.μ < r.ν
  start : r.C * r.ε ≤ c
  tail : Tail M i P r (c * r.δ)
  outer : ∃ t, SizeBounds r M i P Q J πₛ (r.γ + 2) (outerRadius i r.δ) (c * r.δ) t

variable {πₛ : S →L[ℝ] E} {c : ℝ}

theorem SizeBounds.source {R d t : ℝ} (h : SizeBounds r M i P Q J πₛ κ R d t)
    (hθ : Damping θ r.δ κ r.K) {f : Gas} (hf : ‖f‖ ≤ R) :
    ‖source M i P Q J θ f‖ ≤ r.ε * r.δ := by
  have hp := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  exact (source_norm Q J (hθ.range (P f)) hf (h.rho_le _ hp)).trans h.source_le

theorem Bounds.outer (h : Bounds M i Q J κ L B r.δ r.ε)
    (hR : outerRadius i r.δ ≤ B * r.δ)
    (hP : ‖P‖ * outerRadius i r.δ ≤ B * r.δ)
    (hπₛ : ‖πₛ‖ * r.ε ≤ 2) (hc : c ≤ 1) (hf : r.C * (c + r.ε) ≤ 1) :
    ∃ t, SizeBounds r M i P Q J πₛ κ (outerRadius i r.δ) (c * r.δ) t := by
  obtain ⟨η, hη, ht, hs, _⟩ := h.data
  have hδ := r.δpos
  have hB := h.Bnn
  have hRn : 0 ≤ outerRadius i r.δ := by unfold outerRadius; positivity
  refine ⟨η * (B * r.δ), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (ht.size _ (hx.trans hP)).trans (mul_le_mul_of_nonneg_left (hx.trans hP) hη.le)
  · exact le_trans (by gcongr) hs
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hπₛ hδ.le
  · rw [← add_mul, ← mul_assoc]
    exact mul_le_of_le_one_left hδ.le hf
  · exact mul_le_of_le_one_left hδ.le hc
  · unfold outerRadius
    linarith only [hδ]

/-- Choose a fast initial fraction and an upper bound on ε using only fixed
constants. The large damping Lipschitz constant occurs only through L = Kδ. -/
private theorem choose_constants (a : Linear) (πₛ : S →L[ℝ] E) (L : ℝ) :
    ∃ c > (0:ℝ), c ≤ 1 ∧ ∃ e > (0:ℝ), ∀ ε, 0 < ε → ε ≤ e →
      a.C * ε ≤ c ∧ a.C * (c + ε) ≤ 1 ∧ ‖πₛ‖ * ε ≤ 2 ∧
      4 * a.C * ε * ((a.μ - a.γ)⁻¹ + 1 + a.C * L) < 1 := by
  obtain ⟨c, hc, hfast, hc1⟩ := two_small (2 * a.C) 1 zero_lt_one
  rw [one_mul] at hc1
  let G := 4 * a.C * ((a.μ - a.γ)⁻¹ + 1 + a.C * L)
  obtain ⟨e, he, h₁, h₂⟩ := two_small (a.C + 1) (‖πₛ‖ + |G|)
    (lt_min hc (by norm_num : (0:ℝ) < 1/2))
  refine ⟨c, hc, hc1, e, he, ?_⟩
  intro ε hε h
  have hC := a.Cpos
  have hsmall := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a.C + 1)).trans
    (h₁.trans (min_le_left _ _))
  have hsmall' := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖πₛ‖ + |G|)).trans
    (h₂.trans (min_le_right _ _))
  have hCe := mul_nonneg hC.le hε.le
  have hec : ε ≤ c := by linarith only [hsmall, hCe]
  refine ⟨by linarith only [hsmall, hε], ?_, ?_, ?_⟩
  · linarith only [hfast, mul_le_mul_of_nonneg_left hec hC.le]
  · linarith only [hsmall', mul_nonneg (abs_nonneg G) hε.le]
  · have hG : G * ε < 1 := by
      linarith only [hsmall', mul_nonneg (norm_nonneg πₛ) hε.le,
        mul_le_mul_of_nonneg_right (le_abs_self G) hε.le]
    unfold G at hG
    linarith only [hG]

/-- Select the scales without reference to a graph or a trajectory. Once the
linear data, profile and maps are fixed, every sufficiently small positive
ε works, followed by every sufficiently small positive δ. -/
theorem prepare (a : Linear) (p : Profile) (hm : equilibrium q m M)
    (dec : VelocityDecay i) (P : Gas →L[ℝ] E) (Q : Gas →L[ℝ] Gas →L[ℝ] S)
    (J : Gas →L[ℝ] S) (πₛ : S →L[ℝ] E) :
    ∃ l : ℝ≥0, LipschitzWith l p.value ∧ ∃ c > (0:ℝ), ∃ e > (0:ℝ),
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ e → ∃ δ₀ > (0:ℝ),
        ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ₀ →
          Prepared (a.rates l hε hδ) M i P Q J πₛ (p.scaled a.amplitude δ) c := by
  obtain ⟨l, hl⟩ := p.lipschitz
  let L := a.amplitude * l
  have hL : 0 ≤ L := mul_nonneg a.κnn l.coe_nonneg
  obtain ⟨c, hc, hc1, e, he, hnum⟩ := choose_constants a πₛ L
  obtain ⟨d, hd, ht⟩ := tail_of_velocity_decay hm P dec hc
  let B := (‖P‖ + 1) * (6 * (‖i‖ + 1))
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ : 6 * (‖i‖ + 1) ≤ B :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (norm_nonneg P))
  have h₂ : (‖i‖ + 1) * 4 ≤ B := by linarith only [h₁, norm_nonneg i]
  refine ⟨l, hl, c, hc, e, he, ?_⟩
  intro ε hε h
  obtain ⟨hstart, hf, hπ, hsmall⟩ := hnum ε hε h
  obtain ⟨d', hd', hb⟩ := bounds_small hm dec Q J a.amplitude L hB hε
  refine ⟨min d d', lt_min hd hd', ?_⟩
  intro δ hδ hdδ
  let r := a.rates l hε hδ
  have hK : r.K * r.δ ≤ L := (div_mul_cancel₀ L hδ.ne').le
  have hθ := p.damping (E := E) hl a.κnn hδ
  have hbounds := hb δ hδ (le_min_iff.mp hdδ).2
  have hN := hbounds.estimates hθ hK hL h₂
  refine ⟨hθ, hN.graphBounds (r := r) P hθ, r.small_of_bound hK hsmall, a.fast,
    hstart, ht r (le_min_iff.mp hdδ).1, ?_⟩
  refine Bounds.outer (r := r) hbounds (mul_le_mul_of_nonneg_right h₁ hδ.le) ?_ hπ hc1 hf
  change ‖P‖ * (6 * (‖i‖ + 1) * δ) ≤ (‖P‖ + 1) * (6 * (‖i‖ + 1)) * δ
  rw [← mul_assoc]
  gcongr
  exact le_add_of_nonneg_right zero_le_one

/-! ## Concrete velocity assumptions and the physical source -/

/-- The slow X bound in physical coordinates, with the same X weight as
in the linear estimates. -/
def SlowBound (q : ℝ) (m : Maxwell) (i : E →L[ℝ] Gas) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ x, ∀ᵐ z : Phase,
    |density q (i x) z| * MemoryPDE.Xweight m z.2 ≤ C * ‖x‖

/-- Absorb the polynomial Gas weight into the square root of the Maxwellian.
The remaining factor 1/(1+|v|²) gives uniform decay on the slow unit ball. -/
theorem SlowBound.velocityDecay (hs : SlowBound q m i) (hq : 0 ≤ q) : VelocityDecay i := by
  obtain ⟨C, hC, hslow⟩ := hs
  obtain ⟨D, _, hD⟩ := MemoryPDE.maxwell_weighted m (q := q + q) (by positivity)
  let A := Real.sqrt (|D| + 1)
  have hA : 0 < A := by unfold A; positivity
  have hpoly : ∀ᵐ z : Phase,
      Real.sqrt (m.value z.2) * MemoryPDE.poly q z.2 ≤ A := by
    have hw : ∀ᵐ v : Velocity, Real.sqrt (m.value v) * MemoryPDE.poly q v ≤ A := by
      filter_upwards [hD] with v hv
      rw [abs_of_pos (m.value_pos v), show MemoryPDE.poly (q + q) v =
        (MemoryPDE.poly q v) ^ 2 by unfold MemoryPDE.poly; rw [Real.rpow_add (bracket_pos _), sq]] at hv
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, Real.sq_sqrt (m.value_pos v).le]
      linarith [le_abs_self D]
    exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Box))
      (ν := (volume : Measure Velocity))).ae hw
  intro ε hε
  refine ⟨C * A / ε, by positivity, ?_⟩
  intro x
  filter_upwards [hslow x, hpoly] with z hx hp
  intro hz
  have hb : C * A ≤ ε * (1 + ‖z.2‖ ^ 2) := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (hz.trans (by nlinarith [sq_nonneg (‖z.2‖ - 1)]))
  have hval := Real.sqrt_pos.mpr (m.value_pos z.2)
  have hwt := MemoryPDE.poly_pos q z.2
  have he : ‖i x z‖ = |density q (i x) z| * MemoryPDE.poly q z.2 := by
    change ‖i x z‖ = |i x z / MemoryPDE.poly q z.2| * MemoryPDE.poly q z.2
    rw [abs_div, abs_of_pos hwt, div_mul_cancel₀ _ hwt.ne', Real.norm_eq_abs]
  rw [MemoryPDE.Xweight, ← mul_div_assoc] at hx
  have hx' := (div_le_iff₀ hval).mp hx
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + ‖z.2‖ ^ 2)
  calc
    _ = (|density q (i x) z| * (1 + ‖z.2‖ ^ 2)) * MemoryPDE.poly q z.2 := by rw [he]; ring
    _ ≤ (C * ‖x‖ * Real.sqrt (m.value z.2)) * MemoryPDE.poly q z.2 :=
      mul_le_mul_of_nonneg_right hx' hwt.le
    _ = C * ‖x‖ * (Real.sqrt (m.value z.2) * MemoryPDE.poly q z.2) := by ring
    _ ≤ C * ‖x‖ * A := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = C * A * ‖x‖ := by ring
    _ ≤ ε * (1 + ‖z.2‖ ^ 2) * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by ring

theorem rho_density (hm : equilibrium q m M) (i : E →L[ℝ] Gas) (x : E) :
    ∀ᵐ z : Phase, density q (rho M i x) z = (m.value z.2 + 2 * density q (i x) z)⁻ := by
  filter_upwards [hm, ae_clipped M i x] with z hz he
  rw [← hz]
  unfold density rho
  rw [he, ← mul_div_assoc, ← add_div]
  have h (u w : ℝ) (hw : 0 ≤ w) : u⁻ / w = (u / w)⁻ := by
    change max (-u) 0 / w = max (-(u / w)) 0
    rw [← max_div_div_right hw, zero_div, neg_div]
  exact h _ _ (Real.rpow_pos_of_pos (bracket_pos _) _).le

/-- Undo the starred norm to recover the physical N from the paper for
any measurable representative of the full perturbation. -/
theorem N_formula (R : MemoryPDE.R1 q) (F : MemoryPDE.Frequency m)
    (hm : equilibrium q m M) (θ : E → ℝ) (x : E) (z : Gas)
    {f : Phase → ℝ} (hf : Measurable f) (he : f =ᵐ[volume] density q (i x + z)) :
    ∀ᵐ a : Phase,
      Periodic.rhs q m (N M i (Periodic.Q R F) (Periodic.J F) θ x z) a =
        collision (fun w => f (a.1,w)) (fun w => f (a.1,w)) a.2 +
        θ x * (m.value a.2 + 2 * density q (i x) a)⁻ := by
  let b := Periodic.Q R F (i x + z) (i x + z)
  let t := Periodic.J F (rho M i x)
  filter_upwards [Periodic.Q_formula R F hf hf he he,
    Periodic.J_formula F q (rho M i x), rho_density hm i x,
    Lp.coeFn_add b (θ x • t), Lp.coeFn_smul (θ x) t] with a hQ hJ ht ha hb
  change Periodic.rhs q m (b + θ x • t) a = Periodic.rawQ f f a + _
  rw [← hQ, ← ht, ← hJ]
  change Periodic.rhs q m (b + θ x • t) a =
    Periodic.rhs q m b a + θ x * Periodic.rhs q m t a
  unfold Periodic.rhs density
  rw [ha, Pi.add_apply, hb, Pi.smul_apply, smul_eq_mul]
  ring

/-- Direct periodic specialization. The companion estimate R1 constructs
the collision map and the Maxwellian determines the inclusion. -/
theorem prepare_periodic (a : Linear) (p : Profile) (hm : equilibrium q m M)
    (hs : SlowBound q m i) (R : MemoryPDE.R1 q) (P πₛ : Gas →L[ℝ] E) :
    ∃ l : ℝ≥0, LipschitzWith l p.value ∧ ∃ c > (0:ℝ), ∃ e > (0:ℝ),
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ e → ∃ δ₀ > (0:ℝ),
        ∀ (δ : ℝ) (hδ : 0 < δ), δ ≤ δ₀ →
          Prepared (a.rates l hε hδ) M i P (Periodic.Q R (MemoryPDE.frequency m))
            (Periodic.J (MemoryPDE.frequency m)) πₛ (p.scaled a.amplitude δ) c :=
  prepare a p hm (hs.velocityDecay (by linarith [R.exponent])) P _ _ πₛ

end ExactFluid.OuterCutoff
end
