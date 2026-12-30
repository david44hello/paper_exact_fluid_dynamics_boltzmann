-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitLaws

@[expose] public section
noncomputable section
namespace ExactFluid.SplitBridge
open MeasureTheory Set Filter Topology MemoryPDE SplitProjection
open scoped ENNReal RealInnerProductSpace
open Real (exp)

variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Flow E}
open SpectralSplit
open Spectrum (Space)
variable {P : Evolution Space} {γ a b V η T t C : ℝ} {Q : Splitting P.S γ}
  {θ : ℝ → ℝ}


/-! ## Exact propagation with the physical source convention -/

open LinearSource (Setup Rep Equation Damping)
variable {x : Gas} {N g : ℝ → Gas} {n : Rep}

theorem eq_source (hg : Equation q m univ T θ x N g) :
    ∃ n b, LinearSource.Source q m T N n b := by
  obtain ⟨_,n,_,b,_,hn,_⟩ := hg
  exact ⟨n,b,hn⟩

theorem slow_source [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {e : Module.Basis ι ℝ E} {D : Split q m L} (R : Representation D e C)
    (hn : LinearSource.Source q m T N n b) :
    ∃ p B, LinearSource.Source q m T (fun s => J m (D.i (D.src (N s)))) p B := by
  let z := fun s => ∑ i, (∫ v, n (s,v) * psi L.P e i m v) • e i
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : z s = D.src (N s) := by
    rw [R.formula]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply integral_congr_ae
    filter_upwards [hn.rep s hs] with v hv
    change n (s,v) = N s v / poly q v.2 * nu m v.2 at hv
    rw [hv,starWeight]
    ring
  have hm : StronglyMeasurable z := by
    unfold z
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    have hp : Measurable (psi L.P e i m) := by
      unfold psi
      exact (Lp.stronglyMeasurable _).measurable.div
        (show Measurable (rootM m) by unfold rootM; fun_prop)
    exact (integral_meas (f := fun s v => n (s,v) * psi L.P e i m v)
      (hn.meas.mul (hp.comp measurable_snd))).stronglyMeasurable.smul stronglyMeasurable_const
  obtain ⟨p,hp,he⟩ := joint_Y (D.j.continuous.comp_stronglyMeasurable hm)
  let B := ((J m).comp D.i).comp D.src
  refine ⟨fun u => rootM m u.2 * p u,‖B‖*b,?_,mul_nonneg (norm_nonneg _) hn.nn,
    fun t ht => (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hn.bd t ht) (norm_nonneg _)),
    fun t ht => ?_⟩
  · exact (show Measurable (fun u : ℝ × Phase => rootM m u.2) by unfold rootM; fun_prop).mul hp
  · filter_upwards [he t, source_density ((state_iff _ _ _ _).mp (D.same (D.src (N t))))]
      with v hv hw
    change p (t,v) = D.j (z t) v at hv
    rw [hv,hz _ ht,hw]

/-- An estimate uniform over all windows and damping functions for the
actual LinearSource equation. No Y assumptions on x, N or g remain. -/
def PhysicalPropagation (D : Split q m L) (a M : ℝ) : Prop :=
  ∀ {T θ x N g}, 0 ≤ T → Equation q m univ T θ x N g →
    Propagation D a M θ T (Equation q m univ T θ) x N g

theorem physical_propagation [FiniteDimensional ℝ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι] {e : Module.Basis ι ℝ E} {D : Split q m L}
    (A : Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hx : P.X = kineticX) (hr : Restriction L P) (R : Representation D e C)
    (ha : 0 ≤ a) (hrate : ∀ z, a ≤ η * nu m z)
    {K : ℝ} (hab : a < b) (hK : 0 ≤ K) (hdec : D.toLift.Decay b K) :
    ∃ M ≥ (0:ℝ), PhysicalPropagation D a M := by
  obtain ⟨D',hD',hw⟩ := wz_law A hS hx hr ha hrate
  obtain ⟨M,hM,hprop⟩ := D.uniform (by linarith [A.R.exponent]) ha hab hD' hK hdec
  refine ⟨M,hM,?_⟩
  intro T θ x N g hT hg
  obtain ⟨n,d,hn⟩ := eq_source hg
  obtain ⟨c⟩ := cutoffs A hS hx hr hT hg
  have h := hg.1
  have H := hprop hT (h.integrable hT) h.nn hn.nn hn.bd
    (linear_laws A hS hx hr hT h) (solution_wz (hw T hT θ)) c (solution_of_equation hg)
  obtain ⟨p,B,hp⟩ := slow_source R hn
  have hslow := H.slow.equation A hT hp
  exact ⟨H.integrated,H.ode,hslow,equation_sub A hg hslow,H.estimate⟩



/-! ## Construct the real slow group and its generator -/

/-- Operator derivative of a continuous real finite-dimensional group.
Smoothing by a time primitive gives differentiability on a dense linear
subspace of the operator algebra, which is closed in finite dimension. -/
theorem group_generator [FiniteDimensional ℝ E] (R : ℝ → E →L[ℝ] E)
    (h0 : R 0 = 1) (hg : ∀ t s, R (t+s) = R t * R s)
    (hc : ContinuousOn R (Ici 0)) :
    ∃ A : E →L[ℝ] E, ∀ t, HasDerivAt R (A * R t) t := by
  let := FiniteDimensional.completeSpace ℝ E
  have hR : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h' : ContinuousAt R (t + (1-t)) :=
      (hc.continuousAt (Ici_mem_nhds (by linarith : (0:ℝ) < t + (1-t))))
    have he : (fun s => R (s+(1-t)) * R (-(1-t))) = R := by
      funext s
      rw [← hg,add_neg_cancel_right]
    have h'' : ContinuousAt (fun s => R (s+(1-t)) * R (-(1-t))) t :=
      (h'.comp (f := fun s => s+(1-t)) (continuousAt_id.add continuousAt_const)).mul
        continuousAt_const
    rw [← he]
    exact h''
  let D : Submodule ℝ (E →L[ℝ] E) :=
    { carrier := {B | DifferentiableAt ℝ (fun s => R s * B) 0}
      zero_mem' := by
        simp only [mem_ofPred_eq,mul_zero]
        exact differentiableAt_const _
      add_mem' := by
        intro B C hB hC
        simp only [mem_ofPred_eq,mul_add] at *
        exact hB.add hC
      smul_mem' := by
        intro c B hB
        simp only [mem_ofPred_eq,mul_smul_comm] at *
        exact hB.const_smul c }
  let F := fun u => ∫ s in (0:ℝ)..u, R s
  have hF (t : ℝ) : HasDerivAt F (R t) t :=
    intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable _ _)
      hR.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
  have hmem (u : ℝ) : F u ∈ D := by
    have he : (fun t => R t * F u) = fun t => F (t+u) - F t := by
      funext t
      unfold F
      let B := ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (R t)
      calc
        _ = ∫ s in (0:ℝ)..u, B (R s) :=
          (B.intervalIntegral_comp_comm (hR.intervalIntegrable _ _)).symm
        _ = ∫ s in (0:ℝ)..u, R (t+s) := by
          apply intervalIntegral.integral_congr
          intro s _
          exact (hg _ _).symm
        _ = _ := by
          rw [intervalIntegral.integral_comp_add_left,add_zero,
            intervalIntegral.integral_interval_sub_left (hR.intervalIntegrable _ _)
              (hR.intervalIntegrable _ _)]
    change DifferentiableAt ℝ (fun t => R t * F u) 0
    rw [he]
    exact (((hF (0+u)).comp_add_const 0 u).sub (hF 0)).differentiableAt
  have hid : R 0 ∈ D := by
    apply D.isClosed_of_finiteDimensional.mem_of_tendsto (hF 0).tendsto_slope_zero_right
    filter_upwards with t
    exact D.smul_mem _ (D.sub_mem (hmem _) (hmem _))
  change DifferentiableAt ℝ (fun t => R t * R 0) 0 at hid
  simp only [h0,mul_one] at hid
  refine ⟨deriv R 0,fun t => ?_⟩
  have hd := (show HasDerivAt (fun s => R s * R t) (deriv R 0 * R t) (t-t) by
    rw [sub_self]; exact hid.hasDerivAt.mul_const (R t)).comp_sub_const t t
  have he : (fun s => R (s-t) * R t) = R := by
    funext s
    rw [← hg,sub_add_cancel]
  rw [he] at hd
  exact hd

/-- The actual semigroup restricted to the real conjugated Hilbert space. -/
def full (P : Evolution Space) (t : ℝ) : Y →L[ℝ] Y :=
  down.comp (((P.S t).restrictScalars ℝ).comp up)

def RealFlow (P : Evolution Space) : Prop :=
  ∀ t ≥ 0, ∀ x, realPart (P.S t x) = P.S t (realPart x)

theorem up_full (h : RealFlow P) (ht : 0 ≤ t) (u : Y) :
    up (full P t u) = P.S t (up u) := by
  change up (down (P.S t (up u))) = _
  rw [up_down,h _ ht,show realPart (up u) = up u from up_real u]

namespace Spectral
variable (hs : RealEstimates P Q m q a b) (hr : RealFlow P)

def coord (hs : RealEstimates P Q m q a b) : Y →L[ℝ] realSlow P.S γ :=
  ((Q.proj.restrictScalars ℝ).comp up).codRestrict _
    (fun x => hs.real_proj _ (up_real x))

def group (hs : RealEstimates P Q m q a b) (hr : RealFlow P)
    (t : ℝ) : realSlow P.S γ →L[ℝ] realSlow P.S γ :=
  if h : 0 ≤ t then
    (((P.S t).restrictScalars ℝ).comp (realSlow P.S γ).subtypeL).codRestrict _
      (fun x => mem_realSlow.mpr ⟨Q.invariant h (mem_realSlow.mp x.property).1,by
        change realPart (P.S t x) = P.S t x
        rw [hr _ h,show realPart (x : Space) = x from (mem_realSlow.mp x.property).2]⟩)
  else
    (((Q.backward (-t)).restrictScalars ℝ).comp (realSlow P.S γ).subtypeL).codRestrict _
      (fun x => hs.real_back _ (neg_nonneg.mpr (not_le.mp h).le) _ x.property)

theorem forward (ht : 0 ≤ t) (x : realSlow P.S γ) :
    (group hs hr t x : Space) = P.S t x := by
  rw [group,dite_eq_left ht]
  rfl

theorem translate {r : ℝ} (hr' : 0 ≤ r) (ht : 0 ≤ r+t) (x : realSlow P.S γ) :
    P.S r (group hs hr t x) = P.S (r+t) x := by
  by_cases h : 0 ≤ t
  · rw [forward _ _ h]
    exact (P.law.add r t hr' h _).symm
  have hn := neg_nonneg.mpr (not_le.mp h).le
  rw [group,dite_eq_right h]
  change P.S r (Q.backward (-t) x) = _
  have he : P.S (r+t + -t) (Q.backward (-t) x) =
      P.S (r+t) (P.S (-t) (Q.backward (-t) x)) := P.law.add _ _ ht hn _
  rw [add_neg_cancel_right,(Q.backward_spec P.law hn (mem_realSlow.mp x.property).1).2.1] at he
  exact he

theorem group_law (s t : ℝ) : group hs hr (s+t) = group hs hr s * group hs hr t := by
  apply ContinuousLinearMap.ext
  intro x
  let r := |s| + |t|
  have h0 : 0 ≤ r := by unfold r; positivity
  have h1 : 0 ≤ r+s := by unfold r; linarith [neg_le_abs s,abs_nonneg t]
  have h2 : 0 ≤ r+s+t := by unfold r; linarith [neg_le_abs s,neg_le_abs t]
  have hinj (v w : realSlow P.S γ) (h : P.S r v = P.S r w) : v = w := by
    apply Subtype.ext
    rw [← (Q.backward_spec P.law h0 (mem_realSlow.mp v.property).1).2.2,
      ← (Q.backward_spec P.law h0 (mem_realSlow.mp w.property).1).2.2,h]
  apply hinj
  change P.S r (group hs hr (s+t) x) = P.S r (group hs hr s (group hs hr t x))
  rw [translate hs hr h0 (by rwa [← add_assoc]),translate hs hr h0 h1,
    translate hs hr h1 h2,add_assoc r s t]

theorem zero : group hs hr 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [forward _ _ le_rfl]
  exact P.law.zero _

theorem generator :
    ∃ A : realSlow P.S γ →L[ℝ] realSlow P.S γ,
      ∀ t, HasDerivAt (group hs hr) (A * group hs hr t) t := by
  let := hs.finite
  apply group_generator _ (zero hs hr) (group_law hs hr)
  apply continuousOn_clm_apply.mpr
  intro x
  rw [continuousOn_iff_continuous_domRestrict]
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact ((P.strong (x : Space)).comp continuous_subtypeVal).congr
    (fun y => (forward hs hr y.property x).symm)

theorem commute (ht : 0 ≤ t) (x : Y) :
    coord hs (full P t x) = group hs hr t (coord hs x) := by
  apply Subtype.ext
  rw [forward _ _ ht]
  change Q.proj (up (full P t x)) = P.S t (Q.proj (up x))
  rw [up_full hr ht,Q.comm _ ht]
end Spectral


/-- Hilbert-space small orbit data. The source estimates, including the
polynomial resolvent bound, are derived independently from this interface. -/
structure Small (P : Evolution Space) where
  U : ℝ → Y →L[ℝ] Y
  K : Y →L[ℝ] Y
  start : ∀ x, U 0 x = x
  add : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, U (t+s) x = U t (U s x)
  cont : ∀ x, Continuous (fun t => U t x)
  integ : ∀ t, 0 ≤ t → ∀ x, IntervalIntegrable (fun s => full P (t-s) (K (U s x))) volume 0 t
  duhamel : ∀ t, 0 ≤ t → ∀ x,
    full P t x = U t x + ∫ s in (0:ℝ)..t, full P (t-s) (K (U s x))

def assemble (hs : RealEstimates P Q m q a b) (hr : RealFlow P) (U : Small P) :
    Flow (realSlow P.S γ) where
  P := Spectral.coord hs
  S := full P
  U := U.U
  K := U.K
  R := Spectral.group hs hr
  A := (Spectral.generator hs hr).choose
  zero := Spectral.zero hs hr
  group := Spectral.group_law hs hr
  deriv := (Spectral.generator hs hr).choose_spec
  intertwine := fun _ ht => Spectral.commute hs hr ht
  start := U.start
  add := U.add
  cont := U.cont
  integ := U.integ
  duhamel := U.duhamel

theorem assembled_matches (hs : RealEstimates P Q m q a b) (hr : RealFlow P) (U : Small P) :
    Matches Q (assemble hs hr U) :=
  ⟨fun _ ht => up_full hr ht,fun _ => rfl⟩


def Small.Core (U : Small P) (m : Maxwell) (V : ℝ) : Prop :=
  ∀ x, ∀ᵐ z : Phase, realDensity m (U.K x) z =
    LinearSource.core m V (fun p => realDensity m x p.2) (0,z)

def Small.Decays (U : Small P) (β : ℝ) : Prop :=
  ∃ D ≥ (0:ℝ), ∀ t ≥ (0:ℝ), ∀ x, ‖U.U t x‖ ≤ D * exp (-β*t) * ‖x‖

/-- Splitting with the real kinetic coordinates, integral densities and one
uniform constant for every finite-window characteristic solution. -/
def Result (q : ℝ) (m : Maxwell) (P : Evolution Space) (γ a b : ℝ) : Prop :=
  ∃ (L : Flow (realSlow P.S γ)) (D : Split q m L),
    Restriction L P ∧ Spectrum.representsSpace m (flow P.S) q γ D.i ∧
    (∃ C ≥ (0:ℝ), ∀ t ≥ 0, ∀ e, ‖L.R (-t) e‖ ≤ C * exp (a*t) * ‖e‖) ∧
    (∃ K ≥ (0:ℝ), D.toLift.Decay b K) ∧
    (∃ (_fd : FiniteDimensional ℝ (realSlow P.S γ)) (C : ℝ), 0 ≤ C ∧
      Representation D (Module.finBasis ℝ _) C) ∧
    ∀ r ∈ Ioo a b, ∃ M ≥ (0:ℝ), PhysicalPropagation D r M

/-- The same spectral projection is retained throughout. For each real
slow vector e the physical density of D.i e is its Maxwellian-weighted
real part, and the complexification of D.j e is exactly e. -/
def StrongResult (q : ℝ) (m : Maxwell) (P : Evolution Space) (γ a b : ℝ) : Prop :=
  ∃ (Q : Splitting P.S γ) (L : Flow (realSlow P.S γ)) (D : Split q m L),
    RealEstimates P Q m q a b ∧ Matches Q L ∧ (∃ H : L.Estimates q m, H.a = a) ∧
    (∀ e, density q (D.i e) =ᵐ[volume] SpectralSplit.physical m e) ∧
    (∀ e, up (D.j e) = e) ∧
    Spectrum.representsSpace m (flow P.S) q γ D.i ∧
    (∃ C ≥ (0:ℝ), ∀ t ≥ 0, ∀ e, ‖L.R (-t) e‖ ≤ C * exp (a*t) * ‖e‖) ∧
    (∃ K ≥ (0:ℝ), D.toLift.Decay b K) ∧
    (∃ (_fd : FiniteDimensional ℝ (realSlow P.S γ)) (C : ℝ), 0 ≤ C ∧
      Representation D (Module.finBasis ℝ _) C) ∧
    ∀ r ∈ Ioo a b, ∃ M ≥ (0:ℝ), PhysicalPropagation D r M

theorem StrongResult.result (h : StrongResult q m P γ a b) : Result q m P γ a b := by
  obtain ⟨_,L,D,_,hL,_,_,_,hD⟩ := h
  exact ⟨L,D,hL.restrict,hD⟩

theorem result_of_small_strong (A : Setup q m V η)
    (hS : Spectrum.linearFlow m (flow P.S)) (hx : P.X = kineticX)
    (hs : RealEstimates P Q m q a b) (hr : RealFlow P)
    (U : Small P) (hK : U.Core m V) {β : ℝ} (hd : U.Decays β)
    (ha : 0 < a) (hab : a < b) (hb : b < β) (hrate : ∀ z, β ≤ η * nu m z) :
    StrongResult q m P γ a b := by
  let L := assemble hs hr U
  have hL : Matches Q L := assembled_matches hs hr U
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨H,hHa,_⟩ := estimates A hS hx hs hL hK hD hd ha (hab.trans hb) hrate
  obtain ⟨J,hJ,hj⟩ := hL.slow hs
  obtain ⟨I,hphys,hup,hi,K,hk,hk'⟩ := hL.lift_strong hs hx
  let := hs.finite
  let := FiniteDimensional.completeSpace ℝ (realSlow P.S γ)
  let e := Module.finBasis ℝ (realSlow P.S γ)
  let Z := split H e I
  have hZ : Representation Z e H.starC := representation H e I
  refine ⟨Q,L,Z,hs,hL,⟨H,hHa⟩,hphys,hup,hi,⟨J,hJ.le,hj⟩,⟨K,hk,hk'⟩,⟨hs.finite,H.starC,H.starC_nonneg,hZ⟩,?_⟩
  intro r h
  exact physical_propagation A hS hx hL.restrict hZ (ha.trans h.1).le
    (fun z => (h.2.trans hb).le.trans (hrate z)) h.2 hk hk'

theorem result_of_small (A : Setup q m V η)
    (hS : Spectrum.linearFlow m (flow P.S)) (hx : P.X = kineticX)
    (hs : RealEstimates P Q m q a b) (hr : RealFlow P)
    (U : Small P) (hK : U.Core m V) {β : ℝ} (hd : U.Decays β)
    (ha : 0 < a) (hab : a < b) (hb : b < β) (hrate : ∀ z, β ≤ η * nu m z) :
    Result q m P γ a b :=
  (result_of_small_strong A hS hx hs hr U hK hd ha hab hb hrate).result

theorem linear_result_of_small_strong (A : Setup q m V η) (P : LinearData m)
    (hcut : Flights.GradCutoffs P.K) (riesz : RieszTheorem)
    {β : ℝ} (hβ : β < P.ν) (hc : Spectrum.cut P.T β γ)
    (hrate : ∀ z, β ≤ η * nu m z)
    (U : Small P.evolution) (hK : U.Core m V) (hd : U.Decays β) :
    ∃ a b, 0 < a ∧ a < γ ∧ γ < b ∧ b < β ∧ StrongResult q m P.evolution γ a b := by
  obtain ⟨_,Q,a,b,ha,h₁,h₂,hb,hs⟩ := linear_split P hcut riesz (q := q) (by linarith [A.R.exponent]) hβ hc
  exact ⟨a,b,ha,h₁,h₂,hb,result_of_small_strong A P.linear rfl hs P.commutes U hK hd ha
    (h₁.trans h₂) hb hrate⟩

theorem linear_result_of_small (A : Setup q m V η) (P : LinearData m)
    (hcut : Flights.GradCutoffs P.K) (riesz : RieszTheorem)
    {β : ℝ} (hβ : β < P.ν) (hc : Spectrum.cut P.T β γ)
    (hrate : ∀ z, β ≤ η * nu m z)
    (U : Small P.evolution) (hK : U.Core m V) (hd : U.Decays β) :
    ∃ a b, 0 < a ∧ a < γ ∧ γ < b ∧ b < β ∧ Result q m P.evolution γ a b := by
  obtain ⟨a,b,ha,h₁,h₂,hb,h⟩ := linear_result_of_small_strong A P hcut riesz hβ hc hrate U hK hd
  exact ⟨a,b,ha,h₁,h₂,hb,h.result⟩

end ExactFluid.SplitBridge
end
