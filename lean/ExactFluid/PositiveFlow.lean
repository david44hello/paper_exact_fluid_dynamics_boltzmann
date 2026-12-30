-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveOperators
public import ExactFluid.PositiveSplit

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

namespace Model
variable {A : Model q m M i P r}


/-! # Lemma 2.4(i) with a common restart time
The final result is uniform in the cutoff radius
and the initial state. For each requested source tolerance the radius
threshold can shrink, keeping both c and τ fixed.

The main entry point is `Model.concrete`. It takes the two velocity estimates
from MemoryPDE, an equilibrium, the slow inclusion and projection, and
`VelocityDecay`. For each choice of cutoff it uses the linear identities
in `Model.Spectral` and uniform bounds on δK, the fast estimate constant
and the source projection. The output `Model.Forward` supports
`Forward.lifespans`, `Forward.reduction`, `Forward.solution`,
`Forward.alternative`, `Forward.overlap` and `Forward.unique`.

* `gas` in PositiveOperators constructs the weighted collision operators.
* `Kernel.picard` gives the actual frozen-loss iterates and uniform limit.
* `Split.equations`, `Split.derivative`, `Split.growth` and `Split.decay`
  give the projected integral equation and the differential and fast bounds.
* `Short.alternative` gives one global solution in the no-contact branch.
* `uniform` provides the numerical choices and Manifold.Lifespans.
* `source_modulus` and `graph_source` can be used before constructing L.
-/

def boxFactor (i : E →L[ℝ] Gas) := 4 * (3 * ‖i‖ + 1)

theorem boxFactor_pos (i : E →L[ℝ] Gas) : 0 < boxFactor i := by
  unfold boxFactor
  positivity

/-- All bounds in this record are independent of δ. In particular the
cutoff derivative enters only after multiplication by δ. -/
structure UniformBounds (D : A.Split L) (H : ℝ) : Prop where
  quad : ‖A.Q‖ ≤ H
  loss : ‖A.D‖ ≤ H
  incl : ‖A.J‖ ≤ H
  strength : A.κ ≤ H
  cutoff : r.K * r.δ ≤ H
  decay : r.C ≤ H
  source : ‖D.πs‖ ≤ H

variable {N ε δ : ℝ}

theorem scale_small (K : ℝ) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ x ≥ 0, x ≤ d → K*x ≤ ε := by
  refine ⟨ε/(|K|+1), by positivity, fun x h hx => ?_⟩
  have hh := (le_div_iff₀' (show 0 < |K|+1 by positivity)).mp hx
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) h).trans hh

theorem rho_small (hM : equilibrium q m M) (dec : VelocityDecay i)
    (P : Gas →L[ℝ] E) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ δ > 0, δ ≤ d →
      ∀ x, ‖x‖ ≤ ‖P‖ * (boxFactor i * δ) → ‖rho M i x‖ ≤ ε * δ := by
  have hi := boxFactor_pos i
  obtain ⟨k,hk,hs⟩ := scale_small (2 * ‖P‖ * boxFactor i) hε
  obtain ⟨V,hV,hv⟩ := dec k hk
  obtain ⟨b,hb,hm⟩ := compact_lower_bound hM hV
  obtain ⟨d,hd,hh⟩ := scale_small (4 * ‖i‖ * ‖P‖ * boxFactor i) hb
  refine ⟨d,hd,fun δ hδ h x hx => ?_⟩
  let l : ℝ≥0 := ⟨k,hk.le⟩
  let s := ‖P‖ * (boxFactor i * δ)
  have h₁ : 4 * ‖i‖ * s ≤ b := by
    unfold s
    exact le_trans (le_of_eq (by ring)) (hh δ hδ.le h)
  have hl := clipped_lipschitz (i := i) (δ := s) (k := l) hm h₁ hv
  have hn : 0 ≤ s := by unfold s; positivity
  have h₂ := hl.dist_le_mul x (by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans (by change s ≤ 2*s; linarith)) 0
      (Metric.mem_closedBall_self (by positivity))
  simp only [map_zero,smul_zero,add_zero,negPart_eq_zero.mpr (equilibrium_nonneg hM),
    dist_zero_right,NNReal.coe_mul,NNReal.coe_ofNat] at h₂
  change ‖rho M i x‖ ≤ 2*k*‖x‖ at h₂
  refine h₂.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
  have hk' := hs k hk.le le_rfl
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hk' hδ.le)

def fraction (N : ℝ) := 1 / (2*(N+1))

theorem fraction_pos (hN : 0 ≤ N) : 0 < fraction N := by unfold fraction; positivity

theorem fraction_le (hN : 0 ≤ N) : fraction N ≤ 1 := by
  rw [fraction,div_le_iff₀ (by positivity)]
  linarith

theorem fraction_bound (hN : 0 ≤ N) : N * (fraction N + fraction N) ≤ 1 := by
  have h : 0 < 2*(N+1) := by positivity
  unfold fraction
  field_simp
  linarith


theorem sizes_of_bounds (D : A.Split L) (U : UniformBounds D N) (hN : 0 ≤ N)
    (hε : 0 < ε) (he : ε ≤ fraction N) {k : ℝ} (hk : 0 < k) (h₁ : N*N*k ≤ ε/2)
    (h₂ : N*boxFactor i*boxFactor i*r.δ ≤ ε/2)
    (ht : ∀ x, ‖x‖ ≤ ‖P‖ * (boxFactor i*r.δ) → ‖rho M i x‖ ≤ k*r.δ) :
    ∃ h : A.Sizes D.πs (boxFactor i*r.δ) (fraction N*r.δ), h.budget = ε*r.δ := by
  have hδ := r.δpos
  have hi := boxFactor_pos i
  have hc := fraction_pos hN
  have hf := fraction_bound hN
  refine ⟨⟨k*r.δ,by positivity,ε*r.δ,by positivity,ht,?_,?_,?_,?_,?_⟩,rfl⟩
  · have hq := U.quad
    have hj := U.incl
    have hx := U.strength
    calc
      _ ≤ N*(boxFactor i*r.δ)*(boxFactor i*r.δ) + N*(N*(k*r.δ)) := by gcongr
      _ = (N*boxFactor i*boxFactor i*r.δ + N*N*k)*r.δ := by ring
      _ ≤ ε*r.δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
  · have hm : N * ε ≤ 2 := by
      have hn := mul_le_mul_of_nonneg_left he hN
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right U.source hε.le).trans hm) hδ.le
  · rw [← add_mul,← mul_assoc]
    apply mul_le_of_le_one_left hδ.le
    exact (mul_le_mul U.decay (add_le_add le_rfl he) (by positivity) hN).trans hf
  · exact mul_le_of_le_one_left hδ.le (fraction_le hN)
  · unfold boxFactor
    nlinarith [norm_nonneg i]

theorem kernel_step {G : MemoryPDE.GainLarge q m} (B : MemoryPDE.R1 q)
    (D : A.Split L) (U : UniformBounds D N) (_hN : 0 ≤ N)
    {C : ℝ} (hC : 0 ≤ C) (hν : ∀ v, ‖v‖ ≤ G.V → MemoryPDE.nu m v ≤ C)
    (hs : 7*N*boxFactor i*r.δ ≤ G.η) :
    ∃ W : A.Kernel, W.big (boxFactor i*r.δ) ≤ 1-G.η ∧
      W.little (boxFactor i*r.δ) ≤ C*(2*N*‖M‖+1) +
        (N*gainLip i P + N*‖P‖*(gainLip i P+1)*boxFactor i + N) := by
  obtain ⟨W,hw,hc⟩ := A.kernel_at B G hC hν
  have hi := boxFactor_pos i
  have hδ := r.δpos
  have hq := U.quad
  have hd := U.loss
  have hb := U.cutoff
  have hx := U.strength
  have hg : 0 ≤ gainLip i P := by unfold gainLip; positivity
  refine ⟨W,?_,?_⟩
  · unfold Kernel.big high
    rw [hw]
    calc
      _ ≤ 1-2*G.η + (2*N*(boxFactor i*r.δ) + 5*N*(boxFactor i*r.δ)) := by gcongr
      _ ≤ _ := by linarith
  · unfold Kernel.little low
    rw [hc,show r.K*‖P‖*((gainLip i P+1)*(boxFactor i*r.δ)) =
      (r.K*r.δ)*‖P‖*(gainLip i P+1)*boxFactor i by ring]
    gcongr

/-- The constants c and τ apply to every sufficiently small radius.
The local source estimate is εδ with ε as small as desired. This ε is
independent of the source parameter in the graph construction. -/
def Forward (D : A.Split L) (c τ ε : ℝ) : Prop :=
  Reduction q M A.retract L ∧ Lifespans L M A.retract (c*r.δ) ∧
  Nonempty (A.Short (boxFactor i*r.δ) τ) ∧
  Nonempty (A.Sizes D.πs (boxFactor i*r.δ) (c*r.δ)) ∧
  (∀ f : Gas, ‖f‖ ≤ boxFactor i*r.δ → ‖A.source f‖ ≤ ε*r.δ) ∧
  ∀ {S : Set Gas} (z : Positive.Data M i P S (3*r.δ) (c*r.δ)), ∀ T ≥ (0:ℝ), ∃ t u,
    A.Piece (boxFactor i*r.δ) 0 (t+τ) u ∧ u 0 = z.val ∧
    Positive.IsStop (3*r.δ) T (slow M P u) t ∧
    (0 ≤ z.val → ∀ s ∈ Icc 0 (t+τ), 0 ≤ u s) ∧
    ContinuousOn (slow M P u) (Icc 0 (t+τ)) ∧
    (∀ᵐ s : ℝ, s ∈ Icc 0 (t+τ) → HasDerivAt (slow M P u) (D.rate u s) s) ∧
    Positive.RadialGrowth (slow M P u) (t+τ) (2*r.δ) (4*r.δ) ∧
    ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ ∧
      ‖fast M i P (u s)‖ ≤ r.C *
        (Real.exp (-r.ν*s) * ‖fast M i P z.val‖ + ε*r.δ)

theorem Forward.lifespans {D : A.Split L} (h : Forward D c τ ε) :
    Lifespans L M A.retract (c*r.δ) := h.2.1

theorem Forward.reduction {D : A.Split L} (h : Forward D c τ ε) :
    Reduction q M A.retract L := h.1

theorem Forward.source {D : A.Split L} (h : Forward D c τ ε) {f : Gas}
    (hf : ‖f‖ ≤ boxFactor i*r.δ) : ‖A.source f‖ ≤ ε*r.δ := h.2.2.2.2.1 f hf

theorem Forward.duration {D : A.Split L} (h : Forward D c τ ε) : 0 < τ := by
  obtain ⟨F⟩ := h.2.2.1
  exact F.pos

theorem forward_of_sizes [CompleteSpace E] (D : A.Split L) {c : ℝ}
    (h : A.Sizes D.πs (boxFactor i*r.δ) (c*r.δ)) (he : h.budget ≤ ε*r.δ)
    (W : A.Kernel) (hτ : 0 < τ) (hs : W.factor (boxFactor i*r.δ) τ < 1) :
    Forward D c τ ε := by
  let F := W.short D h.Rpos.le hτ hs
  refine ⟨D.reduction,F.lifespans D h,⟨F⟩,⟨h⟩,fun _ hf => (h.source hf).trans he,?_⟩
  intro S z T hT
  obtain ⟨t,u,hp,h₀,stop,hz⟩ := F.through_exit D h z hT
  have ht := add_nonneg stop.time.1 hτ.le
  refine ⟨t,u,hp,h₀,stop,(fun hz' => hp.positive (by rw [h₀]; exact hz')),
    D.continuous h ht hp,D.derivative h ht hp,D.growth h ht hp,fun s hm => ⟨hz s hm,?_⟩⟩
  have hh := D.decay h ht hp s hm
  rw [h₀] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) r.Cpos.le)


/-- First choose a common time and initial fast fraction. For any
desired error coefficient ε > 0 the conclusions then hold on a single
range of small δ for all models and splittings with the indicated bounds. -/
theorem uniform [CompleteSpace E] (B : MemoryPDE.R1 q) (G : MemoryPDE.GainLarge q m)
    (hM : equilibrium q m M) (P : Gas →L[ℝ] E) (dec : VelocityDecay i) (hN : 0 ≤ N) :
    ∃ c > (0:ℝ), ∃ τ > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ₀ > (0:ℝ),
      ∀ {r : Rates}, r.δ ≤ δ₀ → ∀ {A : Model q m M i P r} {L : Dynamics r P Gas}
        (D : A.Split L), UniformBounds D N → Forward D c τ ε := by
  obtain ⟨C,hC,hν⟩ := MemoryPDE.nu_compact m G.V
  let J := C*(2*N*‖M‖+1) + (N*gainLip i P + N*‖P‖*(gainLip i P+1)*boxFactor i + N)
  have hη := G.pos
  obtain ⟨τ,hτ,hstep⟩ := scale_small J (half_pos hη)
  have hc := fraction_pos hN
  refine ⟨fraction N,hc,τ,hτ,fun ε hε => ?_⟩
  let e := min ε (fraction N)
  have he : 0 < e := lt_min hε hc
  obtain ⟨k,hk,hk'⟩ := scale_small (N*N) (half_pos he)
  obtain ⟨d₁,hd₁,htail⟩ := rho_small hM dec P hk
  obtain ⟨d₂,hd₂,hquad⟩ := scale_small (N*boxFactor i*boxFactor i) (half_pos he)
  obtain ⟨d₃,hd₃,hhigh⟩ := scale_small (7*N*boxFactor i) hη
  refine ⟨min d₁ (min d₂ d₃),lt_min hd₁ (lt_min hd₂ hd₃),?_⟩
  intro r hr A L D U
  obtain ⟨h₁,h₂,h₃⟩ := (show r.δ ≤ d₁ ∧ r.δ ≤ d₂ ∧ r.δ ≤ d₃ by
    simpa only [le_min_iff] using hr)
  obtain ⟨h,hh⟩ := sizes_of_bounds D U hN he (min_le_right _ _) hk (hk' k hk.le le_rfl)
    (hquad r.δ r.δpos.le h₂) (htail r.δ r.δpos h₁)
  obtain ⟨W,hw,hl⟩ := kernel_step (G := G) B D U hN hC hν (hhigh r.δ r.δpos.le h₃)
  refine forward_of_sizes D h (hh.le.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) r.δpos.le)) W hτ ?_
  have hmax : max (1/2:ℝ) (W.big (boxFactor i*r.δ)) ≤ 1-G.η :=
    max_le (by linarith [G.le_half]) hw
  have ht : τ * W.little (boxFactor i*r.δ) ≤ G.η/2 :=
    (mul_le_mul_of_nonneg_left hl hτ.le).trans
      ((mul_comm τ J).le.trans (hstep τ hτ.le le_rfl))
  unfold Kernel.factor
  linarith

/-! ## Characteristic form in physical units -/

open MemoryPDE (poly poly_pos)

theorem target_formula (hM : equilibrium q m M) (i : E →L[ℝ] Gas) (x : E) :
    ∀ᵐ z, density q (target M i x) z =
      max (m.value z.2 + 2 * density q (i x) z) 0 := by
  let w := M + (2:ℝ) • i x
  filter_upwards [Lp.coeFn_sup w 0,Lp.coeFn_zero ℝ ∞ (volume : Measure Phase),
    Lp.coeFn_add M ((2:ℝ) • i x),Lp.coeFn_smul (2:ℝ) (i x),hM]
    with z hz h₀ ha hs hm
  change (w ⊔ (0:Gas)) z / poly q z.2 = _
  rw [hz,Pi.sup_apply,h₀]
  change max ((M + (2:ℝ) • i x) z) 0 / poly q z.2 = _
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  have hp := poly_pos q z.2
  rw [← max_div_div_right hp.le,zero_div,add_div,mul_div_assoc]
  change M z / poly q z.2 = _ at hm
  rw [hm]
  rfl

theorem rhs_add (q : ℝ) (m : Maxwell) (x y : Gas) :
    ∀ᵐ z, rhs q m (x+y) z = rhs q m x z + rhs q m y z := by
  filter_upwards [SlowGas.density_add q x y] with z hz
  rw [rhs,hz,mul_add]
  rfl

theorem rhs_smul (q : ℝ) (m : Maxwell) (c : ℝ) (x : Gas) :
    ∀ᵐ z, rhs q m (c • x) z = c * rhs q m x z := by
  filter_upwards [Lp.coeFn_smul c x] with z hz
  simp only [rhs,density,hz,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  ring


theorem density_sub (q : ℝ) (x y : Gas) :
    ∀ᵐ z, density q (x-y) z = density q x z - density q y z := by
  filter_upwards [Lp.coeFn_sub x y] with z hz
  simp only [density,hz,Pi.sub_apply,sub_div]

/-- The source of a Picard step in physical units. The loss multiplies
the output g, while both arguments of the gain use the input f. -/
theorem frozen_formula (A : Model q m M i P r) {k y : Gas} {f g : Phase → ℝ}
    (hf : Measurable f) (hk : f =ᵐ[volume] density q k) (hy : g =ᵐ[volume] density q y) :
    ∀ᵐ z, rhs q m (A.frozen k y) z =
      let x := P (k-M)
      let v := fun w => f (z.1,w)
      gain v v z.2 - collisionRate v z.2 * g z +
        A.θ x * (max (m.value z.2 + 2 * density q (i x) z) 0 - g z) := by
  let x := P (k-M)
  let l := target M i x
  filter_upwards [rhs_add q m (A.Q k k + A.D k (k-y)) (A.θ x • A.J (l-y)),
    rhs_add q m (A.Q k k) (A.D k (k-y)), A.collisionLaw k f hf hk, A.lossLaw k (k-y),
    rhs_smul q m (A.θ x) (A.J (l-y)), A.incl (l-y), density_sub q k y,
    density_sub q l y, target_formula A.eq i x, hk, hy, rate_congr hk]
    with z h₀ h₁ hq hd hs hj h₂ h₃ h₄ hx hy' hr
  change density q l z = _ at h₄
  change rhs q m (A.Q k k + A.D k (k-y) + A.θ x • A.J (l-y)) z = _
  rw [h₀,h₁,hq,hd,hs,hj,h₂,h₃,h₄,← hx,← hy',← hr,collision]
  dsimp only [x]
  ring

/-- The actual modified Boltzmann equation. G is a measurable
representative of the positive part, and k is the scalar damping.
Both are specified at every time including the endpoints. -/
def Physical (A : Model q m M i P r) (T : ℝ) (u : ℝ → Gas) : Prop :=
  ∃ (f G : Rep) (k : ℝ → ℝ), Measurable (Function.uncurry f) ∧
    Measurable (Function.uncurry G) ∧ Measurable k ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ z, f t z = density q (u t) z) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ z, G t z =
      max (m.value z.2 + 2 * density q (i (slow M P u t)) z) 0) ∧
    (∀ t ∈ Icc 0 T, k t = A.θ (slow M P u t)) ∧
    ∀ᵐ z : Phase, ∀ t ∈ Icc 0 T,
      let j := fun s => SlowGas.rhs f z s + k s * (G s (flow s z) - f s (flow s z))
      IntervalIntegrable j volume 0 t ∧
      f t (flow t z) = f 0 z + ∫ s in (0:ℝ)..t, j s

def rawForce (f G : Rep) (k : ℝ → ℝ) : Rep :=
  fun t z =>
    let g := fun w => f t (z.1,w)
    collision g g z.2 + k t * (G t z - f t z)

theorem rawForce_meas {f G : Rep} {k : ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry G)) (hk : Measurable k) :
    Measurable (Function.uncurry (rawForce f G k)) :=
  (SlowGas.collision_measurable (fun p : ℝ × Phase => fun w => f p.1 (p.2.1,w))
    (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
    (fun p => p.2.2) measurable_snd.snd).add ((hk.comp measurable_fst).mul (hg.sub hf))

theorem force_formula (A : Model q m M i P r) {f G : Rep} {k : ℝ → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hu : ∀ t ∈ Icc 0 T, ∀ᵐ z, f t z = density q (u t) z)
    (hg : ∀ t ∈ Icc 0 T, ∀ᵐ z, G t z =
      max (m.value z.2 + 2 * density q (i (slow M P u t)) z) 0)
    (hk : ∀ t ∈ Icc 0 T, k t = A.θ (slow M P u t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, rawForce f G k t z = rhs q m (A.force (u t)) z := by
  have h := A.frozen_formula (f := f t) (hf.comp (measurable_const.prodMk measurable_id))
    (hu t ht) (hu t ht)
  rw [A.diagonal] at h
  filter_upwards [h,hg t ht] with z hz hw
  rw [hz,rawForce,hk t ht,hw]
  dsimp only [collision,slow]
  ring


theorem Physical.solves (h : A.Physical T u) : A.Solves 0 T u := by
  obtain ⟨f,G,k,hf,hg,hk,hu,hg',hk',he⟩ := h
  refine ⟨f,rawForce f G k,hf,rawForce_meas hf hg hk,hu,A.force_formula hf hu hg' hk',?_⟩
  filter_upwards [he] with z hz
  intro t ht
  rw [show flow 0 z = z by simp [flow,SlowGas.travel_zero]]
  exact hz t ht

theorem Solves.physical (h : A.Solves 0 T u) (hT : 0 ≤ T)
    (hc : ContinuousOn (slow M P u) (Icc 0 T)) : A.Physical T u := by
  let x := IccExtend hT ((Icc 0 T).domRestrict (slow M P u))
  have hx : Continuous x := (continuousOn_iff_continuous_domRestrict.mp hc).Icc_extend'
  have hx' (t) (ht : t ∈ Icc 0 T) : x t = slow M P u t := IccExtend_of_mem hT _ ht
  have hθ : Continuous A.θ :=
    (LipschitzWith.of_dist_le_mul (K := ⟨r.K,r.Knn⟩) A.lip).continuous
  let k := A.θ ∘ x
  have hk : Measurable k := (hθ.comp hx).measurable
  have hk' (t) (ht : t ∈ Icc 0 T) : k t = A.θ (slow M P u t) := congrArg A.θ (hx' _ ht)
  have hG : Continuous (fun t => target M i (x t)) := continuous_posPart.comp
    (show Continuous (fun t => M + (2:ℝ) • i (x t)) by fun_prop)
  obtain ⟨G,hg,hg₀⟩ := (Joint.strong (a := 0) (b := T) hG.stronglyMeasurable).physical q
  have hg' (t) (ht : t ∈ Icc 0 T) : ∀ᵐ z, G t z =
      max (m.value z.2 + 2 * density q (i (slow M P u t)) z) 0 := by
    filter_upwards [hg₀ t ht,target_formula A.eq i (x t)] with z hz hw
    rw [← hx' t ht]
    exact hz.trans hw
  obtain ⟨f,j,hf,hj,hu,hh,he⟩ := h
  have hm : MeasurableSet {p : ℝ × Phase | tr j p.2 p.1 = tr (rawForce f G k) p.2 p.1} :=
    measurableSet_eq_fun (tr_meas hj) (tr_meas (rawForce_meas hf hg hk))
  have htr : ∀ᵐ z : Phase, tr j z =ᵐ[volume.restrict (Icc 0 T)] tr (rawForce f G k) z := by
    refine (Measure.ae_ae_comm (p := fun s z => tr j z s = tr (rawForce f G k) z s) hm).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    filter_upwards [(flow_preserves s).quasiMeasurePreserving.ae (hh s hs),
      (flow_preserves s).quasiMeasurePreserving.ae (A.force_formula hf hu hg' hk' s hs)]
      with z hz hw using hz.trans hw.symm
  refine ⟨f,G,k,hf,hg,hk,hu,hg',hk',?_⟩
  filter_upwards [he,htr] with z hz hw
  intro t ht
  have eq : (fun s => j s (flow s z)) =ᵐ[volume.restrict (uIoc 0 t)] tr (rawForce f G k) z := by
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hw
  have hh' := (hz t ht).2
  rw [show flow 0 z = z by simp [flow,SlowGas.travel_zero],
    intervalIntegral.integral_congr_ae_restrict eq] at hh'
  exact ⟨(hz t ht).1.congr_ae eq,hh'⟩


/-- Characteristic equation, first contact, preservation of sign and
the fast estimate for any signed datum in the initial box. -/
theorem Forward.solution {D : A.Split L} (h : Forward D c τ ε)
    {x : Gas} (hx : ‖P (x-M)‖ ≤ 3*r.δ) (hz : ‖fast M i P x‖ ≤ c*r.δ)
    (ht : 0 ≤ T) :
    ∃ t u, u 0 = x ∧ A.Physical (t+τ) u ∧ Positive.IsStop (3*r.δ) T (slow M P u) t ∧
      (0 ≤ x → ∀ s ∈ Icc 0 (t+τ), 0 ≤ u s) ∧
      (∀ s ∈ Icc 0 (t+τ), ‖u s-M‖ ≤ boxFactor i*r.δ) ∧
      ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ ∧
        ‖fast M i P (u s)‖ ≤ r.C *
          (Real.exp (-r.ν*s) * ‖fast M i P x‖ + ε*r.δ) := by
  have hτ := h.duration
  obtain ⟨_,_,_,_,_,sol⟩ := h
  let z : Positive.Data M i P univ (3*r.δ) (c*r.δ) := ⟨x,mem_univ _,hx,hz⟩
  obtain ⟨t,u,hp,he,stop,hn,hc,_,_,hb⟩ := sol z T ht
  exact ⟨t,u,he,hp.solves.physical (add_nonneg stop.time.1 hτ.le) hc,stop,hn,hp.bound,hb⟩

/-- No horizon appears in the exit alternative. In its second branch the
same solution works simultaneously on every finite interval. -/
theorem Forward.alternative {D : A.Split L} (h : Forward D c τ ε)
    {x : Gas} (hx : ‖P (x-M)‖ ≤ 3*r.δ) (hz : ‖fast M i P x‖ ≤ c*r.δ) :
    (∃ t u, 0 ≤ t ∧ A.Piece (boxFactor i*r.δ) 0 (t+τ) u ∧ u 0 = x ∧
      A.Physical (t+τ) u ∧
      (∀ s ∈ Ico 0 t, ‖slow M P u s‖ < 3*r.δ) ∧ ‖slow M P u t‖ = 3*r.δ ∧
      ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ) ∨
    ∃ u, u 0 = x ∧ ∀ T ≥ (0:ℝ), A.Piece (boxFactor i*r.δ) 0 T u ∧ A.Physical T u ∧
      ‖slow M P u T‖ < 3*r.δ ∧ ‖fast M i P (u T)‖ ≤ r.δ := by
  obtain ⟨_,_,⟨F⟩,⟨sizes⟩,_⟩ := h
  let z : Positive.Data M i P univ (3*r.δ) (c*r.δ) := ⟨x,mem_univ _,hx,hz⟩
  rcases F.alternative D sizes z with ⟨t,u,ht,hp,he,hi,hf,hb⟩ | ⟨u,he,hu⟩
  · have ht' := add_nonneg ht F.pos.le
    exact Or.inl ⟨t,u,ht,hp,he,hp.solves.physical ht' (D.continuous sizes ht' hp),hi,hf,hb⟩
  · refine Or.inr ⟨u,he,fun T ht => ?_⟩
    obtain ⟨hp,hi,hb⟩ := hu T ht
    exact ⟨hp,hp.solves.physical ht (D.continuous sizes ht hp),hi,hb⟩

/-- The Lipschitz constant depends on the horizon, uniformly for every
pair of solutions satisfying the enlarged bound on that interval. -/
theorem Forward.depends {D : A.Split L} (h : Forward D c τ ε) (T : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ {b : ℝ}, b ≤ T → ∀ u v, A.Physical b u → A.Physical b v →
      (∀ t ∈ Icc 0 b, ‖u t-M‖ ≤ boxFactor i*r.δ) →
      (∀ t ∈ Icc 0 b, ‖v t-M‖ ≤ boxFactor i*r.δ) →
      ∀ t ∈ Icc 0 b, dist (u t) (v t) ≤ K * dist (u 0) (v 0) := by
  obtain ⟨_,_,⟨F⟩,_⟩ := h
  obtain ⟨n,hn⟩ := F.count T
  refine ⟨F.K^n,one_le_pow₀ F.one,?_⟩
  intro b hb u v hu hv bu bv t ht
  exact F.comparison hu.solves hv.solves bu bv n ht (ht.2.trans (hb.trans hn))

theorem Forward.unique {D : A.Split L} (h : Forward D c τ ε)
    (hu : A.Physical T u) (hv : A.Physical T v)
    (bu : ∀ t ∈ Icc 0 T, ‖u t-M‖ ≤ boxFactor i*r.δ)
    (bv : ∀ t ∈ Icc 0 T, ‖v t-M‖ ≤ boxFactor i*r.δ)
    (he : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  obtain ⟨_,_,⟨F⟩,_⟩ := h
  exact F.unique hu.solves hv.solves bu bv he

/-- For cutoffs with the prescribed range and plateaus, bound δ times
the Lipschitz constant uniformly. The remaining assumptions control the
kinetic operators and the spectral split. -/
theorem concrete [CompleteSpace E] (B : MemoryPDE.R1 q) (G : MemoryPDE.GainLarge q m)
    (hM : equilibrium q m M) (hi : ∀ x, P (i x) = x) (dec : VelocityDecay i)
    (κ H : ℝ) :
    ∃ c > (0:ℝ), ∃ τ > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ₀ > (0:ℝ),
      ∀ {r : Rates}, r.δ ≤ δ₀ → r.K*r.δ ≤ H → r.C ≤ H →
      ∀ (θ : E → ℝ) (hr : ∀ x, θ x ∈ Icc 0 κ)
        (hoff : ∀ x, ‖x‖ ≤ r.δ → θ x = 0)
        (hon : ∀ x, 2*r.δ ≤ ‖x‖ → θ x = κ)
        (hlip : ∀ x y, dist (θ x) (θ y) ≤ r.K * dist x y)
        {L : Dynamics r P Gas}
        (D : Spectral (gas (r := r) B hM hi θ κ hr hoff hon hlip) L),
        ‖D.πs‖ ≤ H → Forward D.split c τ ε := by
  let N := max (max H κ) (max ‖(quadratic B).lift m‖
    (max ‖(lossEstimate B).lift m‖ ‖inclusion m‖))
  have hn : ‖(quadratic B).lift m‖ ≤ N := le_max_of_le_right (le_max_left _ _)
  have hn' : max ‖(lossEstimate B).lift m‖ ‖inclusion m‖ ≤ N :=
    le_max_of_le_right (le_max_right _ _)
  have hN : max H κ ≤ N := le_max_left _ _
  have hh := (le_max_left H κ).trans hN
  obtain ⟨c,hc,τ,hτ,hs⟩ := uniform B G hM P dec ((norm_nonneg ((quadratic B).lift m)).trans hn)
  refine ⟨c,hc,τ,hτ,fun ε hε => ?_⟩
  obtain ⟨δ₀,hδ,hw⟩ := hs ε hε
  refine ⟨δ₀,hδ,?_⟩
  intro r hδ' hK hC θ hr hoff hon hlip L D hp
  exact hw hδ' D.split ⟨hn,(le_max_left _ _).trans hn',(le_max_right _ _).trans hn',
    (le_max_right _ _).trans hN,hK.trans hh,hC.trans hh,hp.trans hh⟩


/-! ## Source estimates before the graph system is assembled -/

/-- Quantitative difference inequality for N throughout the enlarged ball.
The singular cutoff constant K appears multiplied by the radius. -/
theorem source_dist {l : ℝ} (hl : 0 ≤ l) (hR : 0 ≤ R)
    (ht : ∀ x y, ‖x‖ ≤ ‖P‖ * R → ‖y‖ ≤ ‖P‖ * R →
      ‖rho M i x - rho M i y‖ ≤ l * ‖x-y‖)
    (A : Model q m M i P r) {f g : Gas} (hf : ‖f‖ ≤ R) (hg : ‖g‖ ≤ R) :
    dist (A.source f) (A.source g) ≤
      (2*‖A.Q‖*R + ‖A.J‖*l*‖P‖*(A.κ + r.K*‖P‖*R)) * dist f g := by
  have hx := (P.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg P))
  have hy := (P.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg P))
  have hxy : ‖P f-P g‖ ≤ ‖P‖ * ‖f-g‖ := by rw [← map_sub]; exact P.le_opNorm _
  have hy' : ‖rho M i (P g)‖ ≤ l * (‖P‖*R) := by
    have hh := ht (P g) 0 hy (by rw [norm_zero]; positivity)
    rw [show rho M i 0 = 0 by simp [rho,negPart_eq_zero.mpr (equilibrium_nonneg A.eq)],
      sub_zero,sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hy hl)
  have hh := (ht _ _ hx hy).trans (mul_le_mul_of_nonneg_left hxy hl)
  have hk := A.lip (P f) (P g)
  rw [dist_eq_norm,dist_eq_norm] at hk
  have hK := hk.trans (mul_le_mul_of_nonneg_left hxy r.Knn)
  have h₁ : ‖A.θ (P f) • A.J (rho M i (P f) - rho M i (P g))‖ ≤
      A.κ * (‖A.J‖ * (l * (‖P‖ * ‖f-g‖))) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (A.range _).1]
    exact mul_le_mul (A.range _).2 ((A.J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg A.J))) (norm_nonneg _) A.κnn
  have h₂ : ‖(A.θ (P f) - A.θ (P g)) • A.J (rho M i (P g))‖ ≤
      r.K * (‖P‖ * ‖f-g‖) * (‖A.J‖ * (l * (‖P‖*R))) := by
    rw [norm_smul]
    exact mul_le_mul hK ((A.J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy'
      (norm_nonneg A.J))) (norm_nonneg _) ((norm_nonneg _).trans hK)
  have h₃ : ‖A.Q f (f-g)‖ ≤ ‖A.Q‖*R*‖f-g‖ := (A.Q.le_opNorm₂ _ _).trans (by gcongr)
  have h₄ : ‖A.Q (f-g) g‖ ≤ ‖A.Q‖*‖f-g‖*R := (A.Q.le_opNorm₂ _ _).trans (by gcongr)
  have he : A.source f - A.source g =
      A.Q f (f-g) + A.Q (f-g) g +
      (A.θ (P f) • A.J (rho M i (P f) - rho M i (P g)) +
        (A.θ (P f)-A.θ (P g)) • A.J (rho M i (P g))) := by
    rw [source,source,map_sub (A.Q f),sub_apply,map_sub A.J,smul_sub,sub_smul]
    abel
  rw [dist_eq_norm,dist_eq_norm,he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₃ h₄))
    ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans ?_)
  exact le_of_eq (by ring)

theorem source_zero (A : Model q m M i P r) : A.source 0 = 0 := by
  have hθ := A.off 0 (by rw [norm_zero]; exact r.δpos.le)
  simp [source,hθ]

/-- Neither a projection theorem nor an existing graph system is needed
for the small Lipschitz constant of N. -/
theorem source_modulus (hM : equilibrium q m M) (P : Gas →L[ℝ] E) (dec : VelocityDecay i)
    (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ δ₀ > (0:ℝ), ∀ {r : Rates}, r.δ ≤ δ₀ →
    ∀ (A : Model q m M i P r), ‖A.Q‖ ≤ N → ‖A.J‖ ≤ N → A.κ ≤ N → r.K*r.δ ≤ N →
    ∀ f g, ‖f‖ ≤ boxFactor i*r.δ → ‖g‖ ≤ boxFactor i*r.δ →
      dist (A.source f) (A.source g) ≤ ε * dist f g := by
  let C := boxFactor i
  have hc : 0 < C := boxFactor_pos _
  obtain ⟨d₁,hd₁,hq⟩ := scale_small (2*N*C) (half_pos hε)
  obtain ⟨k,hk,hl⟩ := scale_small (N*2*‖P‖*(N+N*‖P‖*C)) (half_pos hε)
  obtain ⟨V,hV,hv⟩ := dec k hk
  obtain ⟨b,hb,hm⟩ := compact_lower_bound hM hV
  obtain ⟨d₂,hd₂,hh⟩ := scale_small (4*‖i‖*‖P‖*C) hb
  refine ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩
  intro r hδ A hQ hJ hκ hK f g hf hg
  have h := r.δpos
  let s := ‖P‖*(C*r.δ)
  have hn : 0 ≤ s := by unfold s; positivity
  have hb' : 4 * ‖i‖ * s ≤ b := by
    unfold s
    exact le_trans (le_of_eq (by ring)) (hh _ h.le (le_min_iff.mp hδ).2)
  let l : ℝ≥0 := ⟨k,hk.le⟩
  have ht := clipped_lipschitz (i := i) (δ := s) (k := l) hm hb' hv
  have hρ (x y : E) (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ s) :
      ‖rho M i x - rho M i y‖ ≤ 2*k*‖x-y‖ := by
    have hh' := ht.dist_le_mul x (by rw [Metric.mem_closedBall,dist_zero_right]; linarith)
      y (by rw [Metric.mem_closedBall,dist_zero_right]; linarith)
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat] at hh'
    exact hh'
  refine (source_dist (R := C*r.δ) (l := 2*k) (by positivity) (by positivity)
    hρ A hf hg).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  have := A.κnn
  have := r.Knn
  rw [show r.K*‖P‖*(C*r.δ) = (r.K*r.δ)*‖P‖*C by ring]
  calc
    _ ≤ 2*N*(C*r.δ) + N*(2*k)*‖P‖*(N+N*‖P‖*C) := by gcongr
    _ ≤ ε := by linarith only [hq _ h.le (le_min_iff.mp hδ).1, hl k hk.le le_rfl]


def pairSource (A : Model q m M i P r) (x : Disk E r) (z : Fast P) :=
  A.source (i x.val + z.val)

/-- The two source fields of Graph.System from the enlarged-ball modulus. -/
theorem graph_source (A : Model q m M i P r) (hε : 0 ≤ ε)
    (hs : ε * boxFactor i ≤ r.ε)
    (hl : ∀ f g, ‖f‖ ≤ boxFactor i*r.δ → ‖g‖ ≤ boxFactor i*r.δ →
      dist (A.source f) (A.source g) ≤ ε * dist f g) :
    (∀ x z, ‖z‖ ≤ r.δ → ‖A.pairSource x z‖ ≤ r.ε*r.δ) ∧
    ∀ x y z w, ‖z‖ ≤ r.δ → ‖w‖ ≤ r.δ →
      dist (A.pairSource x z) (A.pairSource y w) ≤ r.ε * (dist x y + dist z w) := by
  have hδ := r.δpos
  have hi := boxFactor_pos i
  have hnorm (x : Disk E r) (z : Fast P) (hz : ‖z‖ ≤ r.δ) :
      ‖i x.val + z.val‖ ≤ boxFactor i*r.δ := by
    refine (norm_add_le _ _).trans ((add_le_add ((i.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (disk_bound x) (norm_nonneg i))) hz).trans ?_)
    unfold boxFactor
    nlinarith [norm_nonneg i]
  constructor
  · intro x z hz
    have h := hl _ 0 (hnorm x z hz) (by rw [norm_zero]; positivity)
    rw [A.source_zero,dist_zero_right,dist_zero_right] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hnorm x z hz) hε).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs hδ.le
  intro x y z w hz hw
  have hd : dist (i x.val + z.val) (i y.val + w.val) ≤ boxFactor i * (dist x y + dist z w) := by
    rw [dist_eq_norm,add_sub_add_comm,← map_sub,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ((i.le_opNorm _).trans ?_) ?_)
    · change ‖i‖ * ‖x.val-y.val‖ ≤ boxFactor i * dist x.val y.val
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (by unfold boxFactor; linarith [norm_nonneg i]) (norm_nonneg _)
    · change ‖z.val-w.val‖ ≤ boxFactor i * dist z.val w.val
      rw [← dist_eq_norm]
      exact le_mul_of_one_le_left dist_nonneg (by unfold boxFactor; linarith [norm_nonneg i])
  refine (hl _ _ (hnorm x z hz) (hnorm y w hw)).trans
    ((mul_le_mul_of_nonneg_left hd hε).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (add_nonneg dist_nonneg dist_nonneg)


theorem Physical.restrict (h : A.Physical T u) (hb : b ≤ T) : A.Physical b u := by
  obtain ⟨f,G,k,hf,hg,hk,hu,hG,he,hj⟩ := h
  have sub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb
  refine ⟨f,G,k,hf,hg,hk,fun t ht => hu t (sub ht),fun t ht => hG t (sub ht),
    fun t ht => he t (sub ht),?_⟩
  filter_upwards [hj] with z hz
  exact fun t ht => hz t (sub ht)

/-- Uniform dependence on the intersection of two different lifespans,
including signed paths that are not part of the selected LocalFlow. -/
theorem Forward.overlap {D : A.Split L} (h : Forward D c τ ε) (T : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ (a b : ℝ) (u v : ℝ → Gas), A.Physical a u → A.Physical b v →
      (∀ t ∈ Icc 0 a, ‖u t-M‖ ≤ boxFactor i*r.δ) →
      (∀ t ∈ Icc 0 b, ‖v t-M‖ ≤ boxFactor i*r.δ) →
      ∀ t ∈ Icc 0 (min T (min a b)), dist (u t) (v t) ≤ K * dist (u 0) (v 0) := by
  obtain ⟨K,hK,hdep⟩ := h.depends T
  refine ⟨K,hK,?_⟩
  intro a b u v hu hv bu bv
  have h₁ := (min_le_right T (min a b)).trans (min_le_left _ _)
  have h₂ := (min_le_right T (min a b)).trans (min_le_right _ _)
  exact hdep (min_le_left _ _) u v (hu.restrict h₁) (hv.restrict h₂)
    (fun t ht => bu t ⟨ht.1,ht.2.trans h₁⟩) (fun t ht => bv t ⟨ht.1,ht.2.trans h₂⟩)

end Model
end ExactFluid.PositiveFlow
end
