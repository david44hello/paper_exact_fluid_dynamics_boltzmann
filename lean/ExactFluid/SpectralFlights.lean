-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.SpectralKinetic

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Real ExactFluid.Spectrum
open scoped ENNReal

namespace Flights

def cell (v : Velocity) : Set Velocity :=
  WithLp.ofLp ⁻¹' (univ.pi fun i : Fin 3 => Ioc (v i - 1/2) (v i - 1/2 + 1))

theorem cell_nhds (v : Velocity) : cell v ∈ 𝓝 v := by
  have h : ∀ᶠ w : Velocity in 𝓝 v, ∀ i : Fin 3,
      w i ∈ Ioc (v i - 1/2) (v i - 1/2 + 1) := by
    rw [eventually_all]
    intro i
    exact (show Continuous (fun w : Velocity => w i) by fun_prop).continuousAt
      (Ioc_mem_nhds (by linarith) (by linarith))
  exact h.mono fun w hw i _ => hw i

def fold (x : Box) (w : Velocity) : Box := fun i => x i + (w i : AddCircle (1:ℝ))

theorem fold_cell (x : Box) (v : Velocity) :
    MeasurePreserving (fold x) (volume.restrict (cell v)) volume := by
  let J := fun i : Fin 3 => Ioc (v i - 1/2) (v i - 1/2 + 1)
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage
    (s:=univ.pi J) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
  rw [volume_pi, Measure.restrict_pi_pi] at h
  have hq : MeasurePreserving (fun w : Fin 3 → ℝ =>
      fun i => (w i : AddCircle (1:ℝ)))
      (Measure.pi fun i => volume.restrict (J i)) (volume : Measure Box) :=
    measurePreserving_pi (fun i => volume.restrict (J i)) (fun _ => volume)
      (f:=fun _ (w : ℝ) => (w : AddCircle (1:ℝ)))
      (fun i => AddCircle.measurePreserving_mk 1 (v i - 1/2))
  have ha : MeasurePreserving (fun y : Box => x + y) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
      (f:=fun i z => x i + z) (fun i => measurePreserving_add_left volume (x i))
  exact ha.comp (hq.comp h)

theorem fold_cover (R : ℝ) :
    ∃ N : ℕ, ∀ x : Box, ∀ E : Set Box, MeasurableSet E →
      volume (fold x ⁻¹' E ∩ Metric.closedBall 0 R) ≤ N * volume E := by
  obtain ⟨D,_,hD⟩ := (isCompact_closedBall (0:Velocity) R).elim_nhds_subcover
    cell (fun v _ => cell_nhds v)
  refine ⟨D.card,?_⟩
  intro x E hE
  calc
    _ ≤ volume (⋃ v ∈ D, fold x ⁻¹' E ∩ cell v) := by
      apply measure_mono
      rintro w ⟨hw,hw'⟩
      obtain ⟨v,hv,hv'⟩ := mem_iUnion₂.mp (hD hw')
      exact mem_iUnion₂.mpr ⟨v,hv,hw,hv'⟩
    _ ≤ ∑ v ∈ D, volume (fold x ⁻¹' E ∩ cell v) := measure_biUnion_finset_le _ _
    _ = ∑ _v ∈ D, volume E := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hp := fold_cell x v
      rw [← Measure.restrict_apply (hp.measurable hE)]
      exact hp.measure_preimage hE.nullMeasurableSet
    _ = _ := by simp

theorem fold_measurable (x : Box) : Measurable (fold x) := (fold_cell x 0).measurable

def move (x : Box) (u : ℝ) (w : Velocity) : Box := fold x ((-u) • w)

theorem move_measurable (x : Box) (u : ℝ) : Measurable (move x u) :=
  (fold_measurable x).comp (show Measurable (fun w : Velocity => (-u) • w) by fun_prop)

/-- The middle velocity can be exchanged for position up to a finite
multiplicity and the Jacobian κ⁻³. The covering is uniform in the origin. -/
theorem move_le {R κ t : ℝ} (_hR : 0 ≤ R) (hκ : 0 < κ) :
    ∃ C ≥ (0:ℝ), ∀ u ∈ Icc κ t, ∀ x : Box,
      Measure.map (move x u) (volume.restrict (Metric.closedBall 0 R)) ≤
        ENNReal.ofReal C • volume := by
  obtain ⟨N,hN⟩ := fold_cover (t*R)
  refine ⟨(κ^3)⁻¹ * N,by positivity,?_⟩
  intro u hu x
  have hupos := hκ.trans_le hu.1
  apply Measure.le_iff.mpr
  intro E hE
  let D := fold x ⁻¹' E ∩ Metric.closedBall 0 (t*R)
  have hd : MeasurableSet D := ((fold_measurable x) hE).inter measurableSet_closedBall
  rw [Measure.map_apply (move_measurable x u) hE,
    Measure.restrict_apply ((move_measurable x u) hE),smul_apply,smul_eq_mul]
  calc
    _ ≤ volume ((fun w : Velocity => (-u) • w) ⁻¹' D) := by
      apply measure_mono
      rintro w ⟨hw,hw'⟩
      refine ⟨hw,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_neg,
        abs_of_pos hupos]
      exact mul_le_mul hu.2 (by simpa using hw') (norm_nonneg _) (hupos.le.trans hu.2)
    _ = ENNReal.ofReal (u^3)⁻¹ * volume D := by
      rw [← Measure.map_apply (by fun_prop) hd, Measure.map_addHaar_smul _
        (neg_ne_zero.mpr hupos.ne'),smul_apply,smul_eq_mul,abs_inv,abs_pow,abs_neg,
        abs_of_pos hupos]
      simp [Velocity]
    _ ≤ ENNReal.ofReal (κ^3)⁻¹ * (N * volume E) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; exact hu.1)) (hN x E hE)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc]

theorem average_bound {R κ t : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) :
    ∃ C ≥ (0:ℝ), ∀ u ∈ Icc κ t, ∀ x : Box, ∀ f : Box → ℝ,
      (∀ y, 0 ≤ f y) → Integrable f →
      IntegrableOn (fun w => f (move x u w)) (Metric.closedBall 0 R) ∧
      (∫ w in Metric.closedBall 0 R, f (move x u w)) ≤ C * ∫ y, f y := by
  obtain ⟨C,hC,h⟩ := move_le (t:=t) hR hκ
  refine ⟨C,hC,?_⟩
  intro u hu x f hp hf
  have hi := hf.smul_measure (ENNReal.ofReal_ne_top (r:=C))
  have hi' := hi.mono_measure (h u hu x)
  have hm := (move_measurable x u).aemeasurable (μ:=volume.restrict (Metric.closedBall 0 R))
  refine ⟨(integrable_map_measure hi'.aestronglyMeasurable hm).mp hi',?_⟩
  rw [← integral_map hm hi'.aestronglyMeasurable]
  apply (integral_mono_measure (h u hu x) (Eventually.of_forall hp) hi).trans
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC,smul_eq_mul]

theorem shear (u : ℝ) :
    MeasurePreserving (fun z : Phase => (move z.1 u z.2,z.2)) volume volume := by
  let g := fun w : Velocity => fun x : Box => move x u w
  have hgm : Measurable (Function.uncurry g) := by
    have he : Function.uncurry g = fun z : Velocity × Box => z.2 + fold 0 ((-u) • z.1) := by
      funext z i
      simp [Function.uncurry,g,move,fold]
    rw [he]
    exact measurable_snd.add ((fold_measurable 0).comp (by fun_prop))
  have hg (w : Velocity) : MeasurePreserving (g w) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
      (f:=fun i (y : AddCircle (1:ℝ)) => y + (((-u) * w i : ℝ) : AddCircle (1:ℝ)))
      (fun _ => measurePreserving_add_right volume _)
  have hh := (MeasurePreserving.id (volume : Measure Velocity)).skew_product hgm
    (Eventually.of_forall fun w => (hg w).map_eq)
  exact Measure.measurePreserving_swap.comp (hh.comp Measure.measurePreserving_swap)

def energy (g : Space) (x : Box) := ∫ w : Velocity, ‖g (x,w)‖ ^ 2

theorem energy_spec (g : Space) :
    (∀ x, 0 ≤ energy g x) ∧ Integrable (energy g) ∧ (∫ x, energy g x) = ‖g‖^2 := by
  have hi : Integrable (fun z : Phase => ‖g z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable g
  refine ⟨fun _ => integral_nonneg fun _ => sq_nonneg _,hi.integral_prod_left,?_⟩
  rw [norm_sq]
  exact (integral_prod _ hi).symm

def localEnergy (R : ℝ) (g : Space) (x : Box) :=
  ∫ w in Metric.closedBall (0:Velocity) R, ‖g (x,w)‖ ^ 2

theorem local_le (R : ℝ) (g : Space) :
    ∀ᵐ z : Phase, localEnergy R g z.1 ≤ energy g z.1 := by
  have hi : Integrable (fun z : Phase => ‖g z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable g
  have he : ∀ᵐ x : Box, localEnergy R g x ≤ energy g x :=
    hi.prod_right_ae.mono fun _ hx =>
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hx
  exact (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Velocity))).ae he

/-- A local squared row bound for a velocity cutoff. -/
def Row (L : Space →L[ℂ] Space) (R D : ℝ) : Prop :=
  ∀ g, ∀ᵐ z : Phase, ‖L g z‖^2 ≤ D * weight z ^ 2 * localEnergy R g z.1

def Transport (U : CFlow) : Prop :=
  ∀ u ≥ 0, ∀ g, ∀ᵐ z : Phase, ‖U u g z‖ ≤ ‖g (move z.1 u z.2, z.2)‖

theorem transport_energy {U : CFlow} (hU : Transport U) {L : Space →L[ℂ] Space}
    {R D u : ℝ} (hL : Row L R D) (hD : 0 ≤ D) (hu : 0 ≤ u) (g : Space) :
    ∀ᵐ x : Box, ∀ᵐ w : Velocity, ‖U u (L g) (x,w)‖^2 ≤ D * energy g (move x u w) := by
  apply Measure.ae_ae_of_ae_prod (p := fun z : Phase =>
    ‖U u (L g) z‖^2 ≤ D * energy g (move z.1 u z.2))
  have hp := (shear u).quasiMeasurePreserving
  filter_upwards [hU u hu (L g), hp.ae (hL g),hp.ae (local_le R g)] with z hz h₁ h₂
  let y := (move z.1 u z.2,z.2)
  apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
  apply h₁.trans
  have hw : weight y ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  exact mul_le_mul (mul_le_of_le_one_right hD (pow_le_one₀ (weight_pos y).le hw)) h₂
    (integral_nonneg fun _ => sq_nonneg _) hD

/-- A velocity cutoff gains a full spatial sup norm after one separated
flight between two applications. -/
theorem separated {U : CFlow} (hU : Transport U) {L : Space →L[ℂ] Space}
    {R D κ t : ℝ} (hL : Row L R D) (hD : 0 ≤ D) (hR : 0 ≤ R) (hκ : 0 < κ) :
    ∃ B ≥ (0:ℝ), ∀ u ∈ Icc κ t, ∀ g : Space,
      L (U u (L g)) ∈ kineticX.ball (B*‖g‖) := by
  obtain ⟨C,hC,hc⟩ := average_bound (t:=t) hR hκ
  refine ⟨D * √C,by positivity,?_⟩
  intro u hu g
  obtain ⟨hp,hi,he⟩ := energy_spec g
  have hj := transport_energy hU hL hD (hκ.le.trans hu.1) g
  have hgi : Integrable (fun z : Phase => ‖U u (L g) z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable _
  have hb : ∀ᵐ x : Box, localEnergy R (U u (L g)) x ≤ D * (C * ‖g‖^2) := by
    filter_upwards [hj,hgi.prod_right_ae] with x hx hx'
    obtain ⟨h₁,h₂⟩ := hc _ hu x _ hp hi
    apply le_trans (integral_mono_ae hx'.integrableOn (h₁.const_mul D) (ae_restrict_of_ae hx))
    rw [integral_const_mul]
    rw [he] at h₂
    exact mul_le_mul_of_nonneg_left h₂ hD
  have hh : ∀ᵐ z : Phase, localEnergy R (U u (L g)) z.1 ≤ D * (C * ‖g‖^2) :=
    (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure Velocity))).ae hb
  filter_upwards [hL (U u (L g)),hh] with z hz hz'
  have hw := weight_pos z
  apply le_of_sq_le_sq _ (by positivity)
  apply hz.trans
  apply (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ D * weight z^2)).trans
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hC]
  exact le_of_eq (by ring)

private theorem quadratic {a c b : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (h : ∀ r ≥ 0, 2*r*c ≤ r^2*a + b) : c^2 ≤ a*b := by
  have he := h (c/a) (div_nonneg hc ha.le)
  field_simp at he
  nlinarith only [he]

/-- An integral representation by a uniformly bounded, compactly supported
kernel in conjugated coordinates. -/
def BoundedCut (L : Space →L[ℂ] Space) (R K : ℝ) : Prop :=
  ∃ k : Velocity → Velocity → ℂ, (∀ v w, ‖k v w‖ ≤ K) ∧
    (∀ v, R < ‖v‖ → ∀ w, k v w = 0) ∧
    ∀ g : Space, ∀ᵐ z : Phase, L g z =
      ∫ w in Metric.closedBall (0:Velocity) R, k z.2 w * g (z.1,w)

theorem row_of_bounded {L : Space →L[ℂ] Space} {R K : ℝ} (h : BoundedCut L R K)
    (hK : 0 ≤ K) : ∃ D ≥ (0:ℝ), Row L R D := by
  obtain ⟨k,hk,hs,he⟩ := h
  let V := Metric.closedBall (0:Velocity) R
  let A := K * (1+R^2)
  let D := volume.real V * A^2 + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd.le,?_⟩
  intro g
  have hi : Integrable (fun z : Phase => ‖g z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable _
  have hi' : ∀ᵐ z : Phase, Integrable (fun w => ‖g (z.1,w)‖^2) :=
    (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure Velocity))).ae hi.prod_right_ae
  filter_upwards [hi',he g] with z hz hz'
  have hw := weight_pos z
  have hkw (w : Velocity) : ‖k z.2 w‖ ≤ A * weight z := by
    rcases le_or_gt ‖z.2‖ R with hl|hl
    · apply (hk _ _).trans
      unfold A weight
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      gcongr
    · rw [hs _ hl,norm_zero]
      unfold A; positivity
  apply quadratic (by positivity) (norm_nonneg _)
  intro r hr
  have hV : IsFiniteMeasure (volume.restrict V) := by
    exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let a := (r*(A*weight z))^2
  have hc : Integrable (fun _ : Velocity => a) (volume.restrict V) := integrable_const _
  have h₁ : 2*r*‖L g z‖ ≤ ∫ w in V, a + ‖g (z.1,w)‖ ^ 2 := by
    rw [hz',← Real.norm_of_nonneg (show 0 ≤ 2*r by positivity),← norm_smul,
      ← integral_smul]
    apply norm_integral_le_of_norm_le (hc.add hz.integrableOn)
    filter_upwards with w
    change ‖(2*r) • (k z.2 w * g (z.1,w))‖ ≤ a + ‖g (z.1,w)‖^2
    rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hkw w) (norm_nonneg _)) (by positivity : 0 ≤ 2*r))
    unfold a
    nlinarith only [sq_nonneg (r*(A*weight z) - ‖g (z.1,w)‖)]
  apply h₁.trans
  rw [integral_add hc hz.integrableOn,setIntegral_const,smul_eq_mul]
  unfold a D localEnergy V
  nlinarith only [sq_nonneg (r * weight z)]

/-- Data for Schur's test on one velocity fibre. The row mass can
tend to zero while the column mass stays bounded. -/
structure Schur (k : Velocity → Velocity → ℂ) (a b : ℝ) : Prop where
  measurable : Measurable (Function.uncurry k)
  row : ∀ v, Integrable (fun w => ‖k v w‖) ∧ (∫ w, ‖k v w‖) ≤ a
  col : ∀ w, Integrable (fun v => ‖k v w‖) ∧ (∫ v, ‖k v w‖) ≤ b

theorem schur_fibre_full {k : Velocity → Velocity → ℂ} {a b : ℝ}
    (hk : Schur k a b) (ha : 0 < a) (_hb : 0 ≤ b)
    {f g : Velocity → ℂ} (hf : Integrable fun w => ‖f w‖^2)
    (hg : AEStronglyMeasurable (fun v => ‖g v‖^2) volume) (hmf : Measurable f)
    (h : ∀ᵐ v : Velocity, g v = ∫ w, k v w * f w) :
    (∀ᵐ v : Velocity, Integrable fun w => k v w * f w) ∧
    Integrable (fun v => ‖g v‖^2) ∧ (∫ v, ‖g v‖^2) ≤ a*b * ∫ w, ‖f w‖^2 := by
  let F := fun z : Velocity × Velocity => ‖k z.1 z.2‖ * ‖f z.2‖^2
  have hp (z) : 0 ≤ F z := by unfold F; positivity
  have hm : AEStronglyMeasurable F ((volume : Measure Velocity).prod volume) :=
    hk.measurable.norm.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hcol (w) : (∫ v, F (v,w)) ≤ b * ‖f w‖^2 := by
    dsimp only [F]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hk.col w).2 (sq_nonneg _)
  have hi : Integrable F ((volume : Measure Velocity).prod volume) := by
    refine (integrable_prod_iff' hm).mpr ⟨Eventually.of_forall (fun w =>
      (hk.col w).1.mul_const (‖f w‖^2)),?_⟩
    apply (hf.const_mul b).mono' hm.norm.prod_swap.integral_prod_right'
    filter_upwards with w
    simp only [Real.norm_of_nonneg (hp _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hp _)]
    exact hcol w
  have hrow : ∀ᵐ v : Velocity, ‖g v‖^2 ≤ a * ∫ w, F (v,w) := by
    filter_upwards [h,hi.prod_right_ae] with v hv hi'
    apply quadratic ha (norm_nonneg _)
    intro r hr
    have hj := (hk.row v).1.const_mul (r^2)
    calc
      _ ≤ ∫ w, r^2 * ‖k v w‖ + F (v,w) := by
        rw [hv,← Real.norm_of_nonneg (show 0 ≤ 2*r by positivity),← norm_smul,
          ← integral_smul]
        apply norm_integral_le_of_norm_le (hj.add hi')
        filter_upwards with w
        change ‖(2*r) • (k v w * f w)‖ ≤ r^2 * ‖k v w‖ + ‖k v w‖ * ‖f w‖^2
        rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_mul]
        linarith only [mul_nonneg (norm_nonneg (k v w)) (sq_nonneg (r-‖f w‖))]
      _ ≤ _ := by
        rw [integral_add hj hi',integral_const_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hk.row v).2 (sq_nonneg _)) _
  have hg' : Integrable (fun v => ‖g v‖^2) := by
    apply (hi.integral_prod_left.const_mul a).mono' hg
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hrow
  refine ⟨?_,hg',?_⟩
  · filter_upwards [hi.prod_right_ae] with v hv
    have hm' : Measurable (fun w => k v w) := hk.measurable.comp measurable_prodMk_left
    apply ((hk.row v).1.add hv).mono' (hm'.mul hmf).aestronglyMeasurable
    filter_upwards with w
    change ‖k v w * f w‖ ≤ ‖k v w‖ + ‖k v w‖ * ‖f w‖^2
    rw [norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show ‖f w‖ ≤ 1+‖f w‖^2 by nlinarith [sq_nonneg (‖f w‖-1)]) (norm_nonneg _))
    exact le_of_eq (by ring)
  apply (integral_mono_ae hg' (hi.integral_prod_left.const_mul a) hrow).trans
  rw [integral_const_mul,← integral_prod F hi,integral_prod_symm F hi,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [← integral_const_mul]
  exact integral_mono hi.integral_prod_right (hf.const_mul b) hcol

def Acts (T : Space →L[ℂ] Space) (k : Velocity → Velocity → ℂ) : Prop :=
  ∀ f : Space, ∀ᵐ z : Phase, T f z = ∫ w, k z.2 w * f (z.1,w)

theorem schur_pair {k : Velocity → Velocity → ℂ} {a b : ℝ}
    (hk : Schur k a b) (ha : 0 < a) (hb : 0 ≤ b)
    (f g : Space) (h : ∀ᵐ z : Phase, g z = ∫ w, k z.2 w * f (z.1,w)) :
    ‖g‖^2 ≤ a*b*‖f‖^2 := by
  have hi (x : Space) : Integrable (fun z : Phase => ‖x z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable x
  rw [← (energy_spec (g)).2.2, ← (energy_spec f).2.2, ← integral_const_mul]
  apply integral_mono_ae (energy_spec _).2.1 ((energy_spec f).2.1.const_mul _)
  filter_upwards [(hi f).prod_right_ae,(hi (g)).prod_right_ae,
    Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Box)) (ν:=(volume : Measure Velocity))
      (p:=fun z => g z = ∫ w, k z.2 w * f (z.1,w)) h] with x hx hy hz
  exact (schur_fibre_full hk ha hb (f:=fun w => f (x,w)) (g:=fun w => g (x,w))
    hx hy.aestronglyMeasurable ((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_left)
    hz).2.2

theorem schur_Y {k : Velocity → Velocity → ℂ} {a b : ℝ}
    (hk : Schur k a b) (ha : 0 < a) (hb : 0 ≤ b)
    {T : Space →L[ℂ] Space} (h : Acts T k) (f : Space) :
    ‖T f‖^2 ≤ a*b*‖f‖^2 :=
  schur_pair hk ha hb f (T f) (h f)

def WeightedRows (k : Velocity → Velocity → ℂ) (d : ℝ) : Prop :=
  ∀ v : Velocity, Integrable (fun w => ‖k v w‖ * weight (0,w)) ∧
    (∫ w, ‖k v w‖ * weight (0,w)) ≤ d * weight (0,v)

theorem schur_X {k : Velocity → Velocity → ℂ} {d : ℝ}
    (hk : WeightedRows k d) {T : Space →L[ℂ] Space} (h : Acts T k)
    {R : ℝ} (hR : 0 ≤ R) {f : Space} (hf : f ∈ kineticX.ball R) :
    T f ∈ kineticX.ball (d*R) := by
  have hh : ∀ᵐ x : Box, ∀ᵐ w : Velocity, ‖f (x,w)‖ ≤ R * weight (0,w) :=
    Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Box)) (ν:=(volume : Measure Velocity))
      (p:=fun z => ‖f z‖ ≤ R * weight z) hf
  have hh' : ∀ᵐ z : Phase, ∀ᵐ w : Velocity, ‖f (z.1,w)‖ ≤ R * weight (0,w) :=
    (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure Velocity))).ae hh
  filter_upwards [h f,hh'] with z hz hx
  rw [hz]
  apply (norm_integral_le_of_norm_le ((hk z.2).1.const_mul R) ?_).trans
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (hk z.2).2 hR).trans
    change R * (d * weight z) ≤ _
    exact le_of_eq (by ring)
  · filter_upwards [hx] with w hw
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans
    exact le_of_eq (by ring)

/-- Velocity input from Lemma 1.2(i) in the conjugated coordinates.
The column bound is independent of the requested row accuracy. -/
def GradCutoffs (K : Space →L[ℂ] Space) : Prop :=
  ∃ b ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ L : Space →L[ℂ] Space,
    (∃ R ≥ (0:ℝ), ∃ A ≥ (0:ℝ), BoundedCut L R A) ∧
    ∃ k, Acts (K-L) k ∧ Schur k ε b ∧ WeightedRows k ε

theorem smoothing_kernels {P : Evolution Space} (hX : P.X = kineticX)
    (hU : Transport P.U) (hk : GradCutoffs P.K) : P.SmoothingKernels := by
  obtain ⟨b,hb,h⟩ := hk
  intro d hd
  let ε := min d (d^2/(b+1))
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ d := min_le_left _ _
  have h₂ : ε*b ≤ d^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le)
    exact (le_div_iff₀ (by positivity : 0 < b+1)).mp (min_le_right _ _)
  obtain ⟨L,⟨R,hR,A,hA,hL⟩,k,hk',hs,hw⟩ := h ε he
  refine ⟨L,?_,?_⟩
  · intro W hW r hr y hy
    rcases hW with rfl|rfl
    · rw [hX] at hy ⊢
      exact kineticX.mono (mul_le_mul_of_nonneg_right h₁ hr) (schur_X hw hk' hr hy)
    · change ‖y‖ ≤ r at hy
      change ‖(P.K-L) y‖ ≤ d*r
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow]
      exact (schur_Y hs he hb hk' y).trans (mul_le_mul h₂
        (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _) (sq_nonneg _))
  · intro t ht κ hκ
    obtain ⟨D,hD,hr⟩ := row_of_bounded hL hA
    rw [hX]
    exact separated hU hr hD hR hκ

def action (k : Velocity → Velocity → ℂ) (f : Space) (z : Phase) :=
  ∫ w, k z.2 w * f (z.1,w)

theorem action_spec {k : Velocity → Velocity → ℂ} {a b : ℝ}
    (hk : Schur k a b) (ha : 0 < a) (hb : 0 ≤ b) (f : Space) :
    MemLp (action k f) 2 volume ∧
      ∀ᵐ z : Phase, Integrable (fun w => k z.2 w * f (z.1,w)) := by
  have hm : StronglyMeasurable (Function.uncurry (fun (z : Phase) (w : Velocity) =>
      k z.2 w * f (z.1,w))) := by
    have h₁ : Measurable (fun p : Phase × Velocity => k p.1.2 p.2) :=
      hk.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
    exact (h₁.mul ((Lp.stronglyMeasurable f).measurable.comp
      (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  have hg : StronglyMeasurable (action k f) := hm.integral_prod_right
  have hi : Integrable (fun z : Phase => ‖f z‖^2)
      ((volume : Measure Box).prod volume) := sq_integrable _
  have hx : ∀ᵐ x : Box, (∀ᵐ v : Velocity, Integrable fun w => k v w * f (x,w)) ∧
      Integrable (fun v => ‖action k f (x,v)‖^2) ∧
      (∫ v, ‖action k f (x,v)‖^2) ≤ a*b * energy f x := by
    filter_upwards [hi.prod_right_ae] with x hx
    exact schur_fibre_full hk ha hb (f:=fun w => f (x,w)) (g:=fun v => action k f (x,v)) hx
      ((hg.measurable.comp measurable_prodMk_left).norm.pow_const _).aestronglyMeasurable
      ((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_left)
      (Eventually.of_forall fun v => rfl)
  refine ⟨(memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr ?_,?_⟩
  · have hsq : AEStronglyMeasurable (fun z => ‖action k f z‖^2)
        ((volume : Measure Box).prod volume) :=
      (hg.measurable.norm.pow_const _).aestronglyMeasurable
    refine (integrable_prod_iff hsq).mpr ⟨hx.mono (fun _ hu => hu.2.1),?_⟩
    apply ((energy_spec f).2.1.const_mul (a*b)).mono' hsq.norm.integral_prod_right'
    filter_upwards [hx] with x hh
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hh.2.2
  · exact (Measure.ae_prod_iff_ae_ae (measurableSet_integrable hm)).mpr
      (hx.mono fun _ hu => hu.1)

theorem slices {p : Phase → Prop} (hp : ∀ᵐ z : Phase, p z) :
    ∀ᵐ z : Phase, ∀ᵐ w : Velocity, p (z.1,w) :=
  (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure Velocity))).ae
    (Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Box))
      (ν:=(volume : Measure Velocity)) (p:=p) hp)

/-- Construct the continuous operator itself from the velocity kernel.
Linearity is on a.e. classes, using sections at almost every position. -/
theorem of_schur {k : Velocity → Velocity → ℂ} {a b : ℝ}
    (hk : Schur k a b) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ T : Space →L[ℂ] Space, Acts T k := by
  let A (f : Space) := (action_spec hk ha hb f).1.toLp (action k f)
  have H (f : Space) : ⇑(A f) =ᵐ[volume] action k f := (action_spec hk ha hb f).1.coeFn_toLp
  let F : Space →ₗ[ℂ] Space := {
    toFun := A
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [H (f+g),H f,H g,Lp.coeFn_add (A f) (A g),
        (action_spec hk ha hb f).2,(action_spec hk ha hb g).2,
        slices (p:=fun z => (f+g) z = f z + g z) (Lp.coeFn_add f g)]
          with z hz hf hg he hi hj hsum
      rw [hz,he,Pi.add_apply,hf,hg]
      unfold action
      rw [← integral_add hi hj]
      apply integral_congr_ae
      filter_upwards [hsum] with w hw
      rw [hw,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [H (c • f),H f,Lp.coeFn_smul c (A f),
        slices (p:=fun z => (c • f) z = c * f z) (Lp.coeFn_smul c f)] with z hz hf he hmul
      rw [RingHom.id_apply,hz,he,Pi.smul_apply,hf]
      unfold action
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [hmul] with w hw
      rw [hw,smul_eq_mul]
      ring }
  have hbnd (f : Space) : ‖F f‖ ≤ √(a*b)*‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    exact schur_pair hk ha hb f (F f) (H f)
  exact ⟨F.mkContinuous _ hbnd,H⟩

namespace Grad
variable {k l : Velocity → Velocity → ℂ} {C : ℝ} (G : Grad k C)

theorem schur (G : Grad k C) : Schur k C C := by
  refine ⟨G.measurable,G.rows,?_⟩
  intro w
  simp_rw [G.symmetric _ w]
  exact G.rows w

include G in
theorem dominated (hm : Measurable (Function.uncurry l))
    (hl : ∀ v w, ‖l v w‖ ≤ ‖k v w‖) : Schur l C C := by
  refine ⟨hm,?_,?_⟩
  · intro v
    have hi := (G.rows v).1.mono'
      ((show Measurable (l v) from hm.comp measurable_prodMk_left).norm.aestronglyMeasurable)
      (Eventually.of_forall fun w => by simpa using hl v w)
    exact ⟨hi,(integral_mono hi (G.rows v).1 (hl v)).trans (G.rows v).2⟩
  · intro w
    have hi := (G.schur.col w).1.mono'
      ((show Measurable (fun v => l v w) from hm.comp measurable_prodMk_right).norm.aestronglyMeasurable)
      (Eventually.of_forall fun v => by simpa using hl v w)
    exact ⟨hi,(integral_mono hi (G.schur.col w).1 (fun v => hl v w)).trans (G.schur.col w).2⟩

include G in
theorem cutoffs {K : Space →L[ℂ] Space} (hK : Acts K k) : GradCutoffs K := by
  have hC := G.positive
  refine ⟨C+C,by positivity,?_⟩
  intro ε he
  obtain ⟨l,R,A,hR,hA,hm,hb,hs,hdom,hr,hw⟩ := G.approximants ε he
  have hL := G.dominated hm hdom
  obtain ⟨L,hact⟩ := of_schur hL hC hC.le
  refine ⟨L,⟨R,hR,A,hA,l,hb,fun v hv w => hs v w (Or.inl hv),?_⟩,
    (fun v w => k v w - l v w),?_,⟨G.measurable.sub hm,?_,?_⟩,?_⟩
  · intro g
    filter_upwards [hact g] with z hz
    rw [hz]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w h
    rw [hs _ _ (Or.inr (by simpa using h)),zero_mul]
  · intro f
    filter_upwards [hK f,hact f,Lp.coeFn_sub (K f) (L f),
      (action_spec G.schur hC hC.le f).2,(action_spec hL hC hC.le f).2]
        with z hz hz' he' hi hi'
    change (K f - L f) z = _
    rw [he',Pi.sub_apply,hz,hz',← integral_sub hi hi']
    simp only [sub_mul]
  · intro v
    exact ⟨((G.rows v).1.add (hL.row v).1).mono'
      (by
        have h₁ : Measurable (k v) := G.measurable.comp measurable_prodMk_left
        have h₂ : Measurable (l v) := hm.comp measurable_prodMk_left
        exact (h₁.sub h₂).norm.aestronglyMeasurable)
      (by
        filter_upwards with w
        simp only [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_sub_le _ _),hr v⟩
  · intro w
    have h₁ : Measurable (fun v => k v w) := G.measurable.comp measurable_prodMk_right
    have h₂ : Measurable (fun v => l v w) := hm.comp measurable_prodMk_right
    have hsum := (G.schur.col w).1.add (hL.col w).1
    have hi := hsum.mono' (h₁.sub h₂).norm.aestronglyMeasurable
      (Eventually.of_forall fun v => by simpa using norm_sub_le (k v w) (l v w))
    refine ⟨hi, (integral_mono hi hsum (fun _ => norm_sub_le _ _)).trans ?_⟩
    rw [integral_add' (G.schur.col w).1 (hL.col w).1]
    exact add_le_add (G.schur.col w).2 (hL.col w).2
  · intro v
    have h₁ : Measurable (k v) := G.measurable.comp measurable_prodMk_left
    have h₂ : Measurable (l v) := hm.comp measurable_prodMk_left
    refine ⟨((G.rows v).1.add (hL.row v).1).mono' ?_ ?_,hw v⟩
    · exact ((h₁.sub h₂).norm.mul (show Measurable (fun w : Velocity => weight (0,w)) by
        unfold weight; fun_prop)).aestronglyMeasurable
    filter_upwards with w
    have hw₁ : weight (0,w) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos _).le)]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw₁).trans (norm_sub_le _ _)

end Grad

end Flights
end ExactFluid.SpectralSplit
end
