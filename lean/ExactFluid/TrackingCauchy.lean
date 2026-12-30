-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingSplit
public import ExactFluid.TrackingFree

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Initial-value existence via a negative exponential time weight. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


open MemoryPDE (Cutoff Weighted K₁ localP projection_control GainLarge frequency)
variable {m : Maxwell} {q d k B : ℝ} {N u : Orbit} {M x : Gas}
    (R : R1 q) (V : Frequency m)

/-- The undamped gain K equals K₁+P. A shift of the frequency absorbs
the compact-velocity constant and the whole projection. -/
theorem velocity_shift (H : Cutoff q m) (hq : 6 < q) :
    ∃ d ≥ (0:ℝ), ∃ k ≥ (0:ℝ), k < 1 ∧
    ∀ {g a}, 0 ≤ a → Weighted q a g → ∀ᵐ v,
    |2 * collision m.value g v + nu m v * g v| * poly q v ≤
      (nu m v + d) * (k*a) := by
  obtain ⟨P,hP,h⟩ := projection_control hq m
  have hd := H.D_nonneg
  have hk : 0 ≤ 1 - H.η/2 := by linarith [H.le_one]
  refine ⟨2*(H.D+P),by positivity,1-H.η/2,hk,by linarith [H.pos],?_⟩
  intro g a ha hg
  filter_upwards [H.high ha hg,H.low ha hg,h ha hg] with v hhi hlo hp
  have hv := (frequency m).nu_pos v
  have he : 2 * collision m.value g v + nu m v * g v = K₁ m g v + localP m g v := by
    unfold K₁
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (poly_pos q _).le).trans ?_
  rw [add_mul]
  have hs : (H.D+P)*a ≤ (2*(H.D+P)) * ((1-H.η/2)*a) := by
    have h₀ := mul_le_mul_of_nonneg_right H.le_one
      (show 0 ≤ (H.D+P)*a by positivity)
    linarith only [h₀]
  rcases le_or_gt ‖v‖ H.V with hle|hlt
  · linarith only [hlo hle,hp,hs,mul_nonneg hv.le (mul_nonneg hk ha)]
  · linarith only [hhi hlt,hp,hs,mul_nonneg H.pos.le (mul_nonneg hv.le ha),mul_nonneg hd ha]

/-- The source coordinates store K divided by ν. -/
def gainField (M : Gas) (g : Gas) := (2:ℝ) • Periodic.Q R V M g + g
def gainOrbit (M : Gas) (u : Orbit) : Orbit := fun t => gainField R V M (u t)

theorem gain_joint (M : Gas) (hu : Joint u) : Joint (gainOrbit R V M u) :=
  ((Joint.pair R V (joint_const M) hu).smul 2).add hu

theorem gain_sub (M : Gas) (u v : Orbit) :
    gainOrbit R V M u - gainOrbit R V M v = gainOrbit R V M (u-v) := by
  funext t
  simp only [gainOrbit,gainField,Pi.sub_apply,map_sub,smul_sub]
  abel

theorem gain_formula (hM : equilibrium q m M) (g : Gas) :
    ∀ᵐ z : Phase, Periodic.rhs q m (gainField R V M g) z =
      2 * collision m.value (fun w => density q g (z.1,w)) z.2 + nu m z.2 * density q g z := by
  have hm : Measurable (fun z : Phase => m.value z.2) :=
    (MemoryPDE.measurable_maxwell _).comp measurable_snd
  have he : (fun z : Phase => m.value z.2) =ᵐ[volume] density q M :=
    hM.mono fun _ h => h.symm
  filter_upwards [Periodic.Q_formula R V hm (Periodic.measurable_density q g) he ae_eq_rfl,
    Periodic.density_smul q 2 (Periodic.Q R V M g),
    Periodic.density_add q ((2:ℝ) • Periodic.Q R V M g) g] with z hz hs ha
  rw [Periodic.rhs,gainField,← ha,Pi.add_apply,← hs,Pi.smul_apply,smul_eq_mul,
    mul_add,mul_left_comm]
  exact congrArg (fun y => 2*y + nu m z.2 * density q g z) hz

def SmallGain (R : R1 q) (V : Frequency m) (M : Gas) (d k : ℝ) : Prop :=
  ∀ g : Gas, ∀ᵐ z : Phase, |Periodic.rhs q m (gainField R V M g) z| * poly q z.2 ≤
    (nu m z.2 + d) * (k * ‖g‖)

theorem small_gain (hM : equilibrium q m M) (H : Cutoff q m) :
    ∃ d ≥ (0:ℝ), ∃ k ≥ (0:ℝ), k < 1 ∧ SmallGain R V M d k := by
  obtain ⟨d,hd,k,hk,hk',h⟩ := velocity_shift H R.exponent
  refine ⟨d,hd,k,hk,hk',fun g => ?_⟩
  have hm : Measurable (Periodic.rhs q m (gainField R V M g)) :=
    ((measurable_nu m).comp measurable_snd).mul (Periodic.measurable_density q _)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
    (hm.abs.mul ((measurable_poly q).comp measurable_snd))
    (((measurable_nu m).comp measurable_snd).add_const d |>.mul_const (k*‖g‖)))).mpr
  filter_upwards [Periodic.weighted_slice (Periodic.measurable_density q g) ae_eq_rfl,
    Measure.ae_ae_of_ae_prod (gain_formula R V hM g)] with x hx he
  filter_upwards [h (norm_nonneg _) hx,he] with v hv hv'
  change |Periodic.rhs q m (gainField R V M g) (x,v)| * poly q v ≤ _
  rw [hv']
  exact hv

theorem gain_envelope (hd : 0 ≤ d) (hk : 0 ≤ k) (hs : SmallGain R V M d k)
    (h : Bound (-d) u B) : Envelope m q d (gainOrbit R V M u) (k*B) := by
  intro t
  filter_upwards [hs (u t)] with z hz
  rw [weight_eq_exp]
  apply (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans
  rw [mul_left_comm,mul_left_comm (Real.exp _) k]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h t) hk)
    (add_nonneg ((frequency m).nu_pos _).le hd)

def scaled (m : Maxwell) (f : Representative) : Representative :=
  fun r z => nu m z.2 * f r z

theorem scaled_rep {f : Representative} (m : Maxwell) (hf : represents q u f) :
    SourceRep q m u (scaled m f) := by
  refine ⟨((measurable_nu m).comp measurable_snd.snd).mul hf.1,fun t => ?_⟩
  filter_upwards [hf.2 t] with z hz
  exact congrArg (nu m z.2 * ·) hz

theorem cancel_loss (m : Maxwell) (f n : Representative) :
    loss m f + trace (lin m f + scaled m f + n) = Tracking.linearRhs m f + trace n := by
  rw [← lin_trace]
  funext z s
  simp only [loss,trace,scaled,Pi.add_apply]
  ring

theorem free_iff (hM : equilibrium q m M) :
    Free m q x (gainOrbit R V M u + N) u ↔ u 0 = x ∧ Mild m q N u ∧ Joint N := by
  constructor
  · rintro ⟨hx,f,j,hf,hj,hi⟩
    have hjoint : Joint (gainOrbit R V M u) := gain_joint R V M (joint_of_rep hf)
    have hN : Joint N := by simpa using hj.joint.sub hjoint
    obtain ⟨n,hn⟩ := hN.source q m
    have he : SourceRep q m (gainOrbit R V M u + N) (lin m f + scaled m f + n) :=
      ((lin_rep R V hM hf).add (scaled_rep m hf)).add hn
    refine ⟨hx,⟨f,n,hf,hn,?_⟩,hN⟩
    rw [← cancel_loss]
    apply integrates_congr hi
    filter_upwards [trace_ae hj.1 he.1 (fun t => by
      filter_upwards [hj.2 t,he.2 t] with z hz hz'
      exact hz.trans hz'.symm)] with z hz
    exact EventuallyEq.rfl.add hz
  · rintro ⟨hx,⟨f,n,hf,hn,hi⟩,_⟩
    refine ⟨hx,f,lin m f + scaled m f + n,hf,
      ((lin_rep R V hM hf).add (scaled_rep m hf)).add hn,?_⟩
    rwa [cancel_loss]

/-- A gain controlled by k(ν+d) in the polynomial norm. The full K
uses d positive for initial-value existence. The high-output gain uses
d negative for forward decay. -/
structure GainBound (m : Maxwell) (q d k : ℝ) (G : Orbit → Orbit) : Prop where
  rate : ∀ v, -d ≤ nu m v
  nonneg : 0 ≤ k
  small : k < 1
  joint : ∀ {u}, Joint u → Joint (G u)
  sub : ∀ u v, G u - G v = G (u-v)
  bound : ∀ {u B}, Bound (-d) u B → Envelope m q d (G u) (k*B)

variable {G : Orbit → Orbit}

def Step (m : Maxwell) (q d : ℝ) (G : Orbit → Orbit) (x : Gas) (N : Orbit)
    (g h : Path) : Prop :=
  Free m q x (G (orbit (-d) g) + N) (orbit (-d) h)

theorem step_exists (hs : GainBound m q d k G)
    (x : Gas) (hj : Joint N) (hb : 0 ≤ B) (hN : Envelope m q d N B) (g : Path) :
    ∃ h, Step m q d G x N g h := by
  have he := (hs.bound (weighted (-d) g)).add hN
  have hk := hs.nonneg
  have hpos : 0 ≤ k * ‖g‖ + B := by positivity
  obtain ⟨u,hu⟩ := free_exists x ((hs.joint (joint _ g)).add hj) hs.rate hpos he
  have hj' : Joint u := by
    obtain ⟨_,f,_,hf,_⟩ := hu
    exact joint_of_rep hf
  refine ⟨pack hj' (hu.bound hs.rate hpos he),?_⟩
  have hx : orbit (-d) (pack hj' (hu.bound hs.rate hpos he)) = u := funext fun t => eval_pack _ _ _
  unfold Step
  rwa [hx]

theorem step_contract (hs : GainBound m q d k G)
    {g g' h h' : Path} (hg : Step m q d G x N g h) (hg' : Step m q d G x N g' h') :
    ‖h - h'‖ ≤ k * ‖g - g'‖ := by
  have hu := Free.sub hg hg'
  rw [sub_self,add_sub_add_right_eq_sub,hs.sub] at hu
  have he (p p' : Path) : orbit (-d) p - orbit (-d) p' = orbit (-d) (p-p') := by
    funext t
    exact (map_sub _ _ _).symm
  rw [he,he] at hu
  have hb := hu.bound hs.rate (mul_nonneg hs.nonneg (norm_nonneg _)) (hs.bound (weighted _ _))
  rw [norm_zero,zero_add] at hb
  exact norm_le hb

theorem gain_solve (hs : GainBound m q d k G) (x : Gas) (hj : Joint N)
    (hB : 0 ≤ B) (hN : Envelope m q d N B) :
    ∃ u : Orbit, Free m q x (G u + N) u ∧ Bound (-d) u ((‖x‖+B)/(1-k)) := by
  choose T hT using step_exists hs x hj hB hN
  have hc : ContractingWith (⟨k,hs.nonneg⟩ : ℝ≥0) T := by
    refine ⟨hs.small,LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    exact step_contract hs (hT a) (hT b)
  let p := hc.fixedPoint T
  have hh : Free m q x (G (orbit (-d) p) + N) (orbit (-d) p) := by
    have h := hT p
    rwa [show T p = p from hc.fixedPoint_isFixedPt] at h
  have hh' := hh.bound hs.rate (add_nonneg (mul_nonneg hs.nonneg (norm_nonneg _)) hB)
    ((hs.bound (weighted _ _)).add hN)
  have hle := norm_le hh'
  refine ⟨_,hh,fun t => (weighted _ _ t).trans ?_⟩
  rw [le_div_iff₀ (sub_pos.mpr hs.small)]
  linarith only [hle]

theorem full_gain (hM : equilibrium q m M) (H : Cutoff q m) :
    ∃ d ≥ (0:ℝ), ∃ k, GainBound m q d k (gainOrbit R V M) := by
  obtain ⟨d,hd,k,hk,hk',hs⟩ := small_gain R V hM H
  exact ⟨d,hd,k,fun v => (neg_nonpos.mpr hd).trans ((frequency m).nu_pos v).le,
    hk,hk',fun hu => gain_joint R V M hu,gain_sub R V M,
    fun h => gain_envelope R V hd hk hs h⟩

include R V in
theorem cauchy_of_cutoff (hM : equilibrium q m M) (H : Cutoff q m) : Cauchy m q := by
  intro N hj hB x
  obtain ⟨B,hB⟩ := hB
  obtain ⟨d,hd,k,hs⟩ := full_gain R V hM H
  have hN : Bound (-d) N B := by
    intro t
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) t.coe_nonneg))).trans (hB t)
  obtain ⟨u,hu,hb⟩ := gain_solve hs x hj hN.nonneg (Envelope.of_bound m q hd hN)
  obtain ⟨hx,hm,_⟩ := (free_iff R V hM).mp hu
  refine ⟨u,hm,hx,fun t => ⟨Real.exp (d*t)*((‖x‖+B)/(1-k)),fun s hst => ?_⟩⟩
  have h := hb.decay s
  rw [neg_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hd)) hb.nonneg)

include R in
theorem cauchy (hM : equilibrium q m M) (G : GainLarge q m) : Cauchy m q :=
  cauchy_of_cutoff R (frequency m) hM (MemoryPDE.cutoff R G)

end
end ExactFluid.TrackingSpace
