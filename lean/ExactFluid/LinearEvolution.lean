-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearImpulse

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! # Lemma 2.2, identification of the compact correction with the S integral

See Setup.lemma22, Setup.core_X and Setup.convergence for construction and
estimates. These use only the companion velocity hypotheses. In this file
we identify the correction using Spectrum.linearFlow and a finite-time
homogeneous X estimate. The representative of S(t-s) is constructed here.
-/
variable {θ : ℝ → ℝ} {n f : Rep} {x : Gas} {s t C : ℝ} {S : Spectrum.Flow}

def XBound (m : Maxwell) (u : Spectrum.Space) (a : ℝ) : Prop :=
  ∀ᵐ z : Phase, ‖Spectrum.actual m u z‖ * Xweight m z.2 ≤ a

/-- Only an initial-data estimate. This constant may depend on T. -/
structure LocalX (m : Maxwell) (S : Spectrum.Flow) (T C : ℝ) : Prop where
  nn : 0 ≤ C
  le : ∀ u : Spectrum.Space, ∀ a : ℝ, 0 ≤ a → XBound m u a →
    ∀ t ∈ Icc 0 T, XBound m (S t u) (C*a)

theorem Y_majorant (a : ℝ) :
    Integrable (fun z : Phase => (a / (1+‖z.2‖^2))^2) := by
  have hd : (Module.finrank ℝ Velocity : ℝ) < 4 := by norm_num [Velocity]
  have h : Integrable (fun v : Velocity => (a / (1+‖v‖^2))^2) := by
    convert (integrable_rpow_neg_one_add_norm_sq hd).const_mul (a^2) using 1
    funext v
    rw [div_pow, div_eq_mul_inv, show -(4:ℝ) / 2 = -(2:ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_two]
    infer_instance
  exact h.comp_snd (volume : Measure Box)

/-- Every X-bounded physical density lifts to the conjugated Hilbert space. -/
theorem X_lift {F : Phase → ℝ} (hm : Measurable F)
    (hb : ∀ᵐ z : Phase, |F z| * Xweight m z.2 ≤ a) :
    ∃ u : Spectrum.Space, XBound m u a ∧ ∀ᵐ z, Spectrum.actual m u z = (F z : ℂ) := by
  let k := fun z : Phase => ((F z / Real.sqrt (m.value z.2) : ℝ) : ℂ)
  have hk' : Measurable k := Complex.continuous_ofReal.measurable.comp
    (hm.div ((measurable_maxwell m).comp measurable_snd).sqrt)
  have hk : MemLp k 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hk'.aestronglyMeasurable]
    refine (Y_majorant a).mono' (hk'.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hp := Real.sqrt_pos.mpr (m.value_pos z.2)
    simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    rw [le_div_iff₀ (by positivity : 0 < 1 + ‖z.2‖ ^ 2), div_mul_eq_mul_div,
      mul_div_assoc]
    exact hz
  have he : ∀ᵐ z, Spectrum.actual m (hk.toLp k) z = (F z : ℂ) := by
    filter_upwards [hk.coeFn_toLp] with z hz
    have hp := (Real.sqrt_pos.mpr (m.value_pos z.2)).ne'
    rw [Spectrum.actual, hz]
    simp only [k, ← Complex.ofReal_mul, mul_div_cancel₀ _ hp]
  refine ⟨hk.toLp k, ?_, he⟩
  filter_upwards [he, hb] with z hz hz'
  rwa [hz, Complex.norm_real, Real.norm_eq_abs]

theorem core_lift (hf : Measurable f)
    (hb : ∀ᵐ z : Phase, |core m V f (s,z)| * Xweight m z.2 ≤ a) :
    ∃ u : Spectrum.Space, XBound m u a ∧
      ∀ᵐ z, Spectrum.actual m u z = (core m V f (s,z) : ℂ) :=
  X_lift ((core_meas m V hf).comp (measurable_const.prodMk measurable_id)) hb

theorem X_poly (hq : 6 < q) (m : Maxwell) :
    ∃ L : ℝ, 0 < L ∧ ∀ᵐ z : Phase, poly q z.2 ≤ L * Xweight m z.2 := by
  obtain ⟨L,hL,h⟩ := X_embedding hq m
  obtain ⟨_,hv⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact ⟨L,hL,(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Box))).ae hv⟩

theorem X_real {u : Spectrum.Space} (hu : XBound m u a) :
    ∀ᵐ z : Phase, |(Spectrum.actual m u z).re| * Xweight m z.2 ≤ a := by
  filter_upwards [hu] with z hz
  exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Xweight_pos _ _).le).trans hz

theorem zero_damping (T : ℝ) : Damping T 0 :=
  ⟨measurable_const, fun _ _ => le_rfl, 0, fun _ _ => le_rfl⟩

theorem zero_star (q : ℝ) (m : Maxwell) (T : ℝ) : Star q m T 0 0 :=
  ⟨measurable_const, le_rfl, fun _ _ => ae_of_all _ fun _ => by simp⟩

/-- Homogeneous orbits from Spectrum solve our bounded characteristic problem. -/
theorem homogeneous (H : Control q m univ β η) (hS : Spectrum.linearFlow m S)
    (hX : LocalX m S T C) {u : Spectrum.Space} (ha : 0 ≤ a) (hu : XBound m u a)
    (hx : ∀ᵐ z, (Spectrum.actual m u z).re = density q x z) :
    ∃ f, Mild q m T 0 univ x 0 f ∧ ∀ t ∈ Icc 0 T,
      ∀ᵐ z, f (t,z) = (Spectrum.actual m (S t u) z).re := by
  obtain ⟨g,hm,hg,he⟩ := hS.2 u Complex.reCLM
  obtain ⟨L,hL,hl⟩ := X_poly H.R.exponent m
  have hb : Bound q 0 T (Function.uncurry g) (L * (C*a)) := by
    refine ⟨hm, mul_nonneg hL.le (mul_nonneg hX.nn ha), fun r hr => ?_⟩
    filter_upwards [hg r hr.1, X_real (hX.le u a ha hu r hr), hl] with z hz hw hv
    simp only [Function.uncurry, hz, weight, neg_zero, zero_mul, Real.exp_zero, one_mul]
    refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw hL.le
  have hi : Along q m T 0 univ x 0 (Function.uncurry g) := by
    have h0 := hg 0 le_rfl
    rw [hS.1.zero] at h0
    filter_upwards [he, h0, hx] with z hz hw hv r hr
    have er : rhs m 0 univ (Function.uncurry g) 0 z = Tracking.linearRhs m g z := by
      funext s
      simp [rhs_full, Tracking.linearRhs, line]
    rw [er, ← hv, ← show g 0 z = (Spectrum.actual m u z).re from hw]
    exact hz ⟨r,hr.1⟩
  exact ⟨_, hi.mild H (zero_damping T) (zero_star q m T) hb, fun t ht => hg t ht.1⟩


/-- The polynomial and X estimates simultaneously for a bounded input path. -/
theorem core_uniform (R : R1 q) (m : Maxwell) (V : ℝ) (hf : Bound q 0 T f a) :
    ∃ b, Bound q 0 T (core m V f) b ∧
      ∀ s ∈ Icc 0 T, ∀ᵐ z : Phase, |core m V f (s,z)| * Xweight m z.2 ≤ b := by
  obtain ⟨D,hd,hD⟩ := core_bound R m V
  have he (s) (hs : s ∈ Icc 0 T) := hD hf.meas hf.nn
    (show ∀ᵐ z : Phase, |f (s,z)| * poly q z.2 ≤ a by simpa [weight] using hf.le s hs)
  refine ⟨D * a, ⟨core_meas _ _ hf.meas, mul_nonneg hd hf.nn, fun s hs => ?_⟩,
    fun s hs => (he s hs).mono fun _ hz => hz.2⟩
  simpa only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] using
    ((he s hs).mono fun _ hz => hz.1)

/-- A jointly measurable representative of the two-time kernel S(t-s) Kc W(s).
The lift into the conjugated Hilbert space is constructed from compact support.
The formula involves only the real part of the evolution, as in linearFlow. -/
structure Convolution (m : Maxwell) (S : Spectrum.Flow) (T : ℝ)
    (θ : ℝ → ℝ) (n Z : Rep) (U : ℝ → Spectrum.Space) (p : ℝ × ℝ × Phase → ℝ) : Prop where
  meas : Measurable p
  source : ∀ s ∈ Icc 0 T, ∀ᵐ z, Spectrum.actual m (U s) z = (n (s,z) : ℂ)
  orbit : ∀ t ∈ Icc 0 T, ∀ s ∈ Ioo 0 t, ∀ᵐ z, p (s,t,z) = (Spectrum.actual m (S (t-s) (U s)) z).re
  formula : ∀ t ∈ Icc 0 T, ∀ᵐ z, Z (t,z) = ∫ s in (0:ℝ)..t, damp θ t s * p (s,t,z)

theorem Setup.Z_formula (A : Setup q m V η) (h : Damping T θ)
    (hS : Spectrum.linearFlow m S) (hX : LocalX m S T C)
    {W Z : Rep} (hw : Bound q 0 T W a) (hz : Mild q m T θ univ 0 (core m V W) Z) :
    ∃ U p, Convolution m S T θ (core m V W) Z U p ∧
      ∃ d, 0 ≤ d ∧ ∀ s ∈ Icc 0 T, XBound m (U s) d := by
  obtain ⟨l,_,⟨H⟩,_⟩ := A.both
  obtain ⟨d,hd,he⟩ := core_uniform A.R m V hw
  obtain ⟨X,hXr,_⟩ := hd.pack
  have hu (s : ℝ) : ∃ u, s ∈ Icc 0 T → XBound m u d ∧
      ∀ᵐ z, Spectrum.actual m u z = (core m V W (s,z) : ℂ) := by
    by_cases hs : s ∈ Icc 0 T
    · obtain ⟨u,hb,hv⟩ := core_lift hw.meas (he s hs)
      exact ⟨u,fun _ => ⟨hb,hv⟩⟩
    · exact ⟨0,fun h' => False.elim (hs h')⟩
  choose U hU using hu
  refine ⟨U, orbitRep m θ (core m V W), ⟨orbitRep_meas _ h.meas hd.meas,
    fun s hs => (hU s hs).2, ?_, fun _ ht => response_formula H h hd hz ht⟩,
    d, hd.nn, fun s hs => (hU s hs).1⟩
  intro t ht s hs
  have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hx : ∀ᵐ z, (Spectrum.actual m (U s) z).re = density q (X s) z := by
    filter_upwards [(hU s hs').2, hXr s hs'] with z hz hw'
    rw [hz, Complex.ofReal_re, hw']
  obtain ⟨g,hg,hg'⟩ := homogeneous H hS hX hd.nn (hU s hs').1 hx
  filter_upwards [orbitRep_eq H h hd hs ht.2 hg (hXr s hs'),
    hg' (t-s) ⟨sub_nonneg.mpr hs.2.le, (sub_le_self _ hs.1.le).trans ht.2⟩] with z h₁ h₂
  exact h₁.trans h₂


/-- The uniform X estimate for a bounded compact-velocity source. -/
theorem Convolution.X {U : ℝ → Spectrum.Space} {p : ℝ × ℝ × Phase → ℝ}
    (e : Convolution m S T θ n f U p) (h : Damping T θ)
    (hX : LocalX m S T C) (ha : 0 ≤ a) (hu : ∀ r ∈ Icc 0 T, XBound m (U r) a)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ z : Phase, |f (t,z)| * Xweight m z.2 ≤ T * (C*a) := by
  have hh : ∀ᵐ z : Phase, ∀ᵐ r ∂volume.restrict (Ioo 0 t),
      |p (r,t,z)| * Xweight m z.2 ≤ C*a := by
    have hm : Measurable (fun u : ℝ × Phase => p (u.1,t,u.2)) :=
      e.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    apply (Measure.ae_ae_comm (p := fun r (z : Phase) => |p (r,t,z)| * Xweight m z.2 ≤ C*a)
      (measurableSet_le (hm.abs.mul ((Xweight_meas m).comp measurable_snd.snd))
        measurable_const)).mp
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
    have h' := hX.le (U r) a ha (hu r ⟨hr.1.le,hr.2.le.trans ht.2⟩)
      (t-r) ⟨sub_nonneg.mpr hr.2.le, (sub_le_self _ hr.1.le).trans ht.2⟩
    filter_upwards [X_real h', e.orbit t ht r hr] with z hz hw
    rwa [hw]
  filter_upwards [hh, e.formula t ht] with z hz hw
  rw [hw, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    ← abs_of_pos (Xweight_pos m z.2), ← abs_mul, ← integral_mul_const, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrableOn_const (s := Ioo 0 t) (C := C*a)
    (by finiteness)) ?_).trans ?_
  · filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with r hr hs
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Xweight_pos _ _),
      abs_of_pos (show 0 < damp θ t r from Real.exp_pos _), mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (Xweight_pos _ _).le)
      (h.le_one hs.1.le ht.2)).trans hr
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hX.nn ha)

theorem XBound.raw {u : Spectrum.Space} (hu : XBound m u a) :
    ∀ᵐ z : Phase, ‖u z‖ ≤ a / (1 + ‖z.2‖^2) := by
  filter_upwards [hu] with z hz
  have hp := Real.sqrt_pos.mpr (m.value_pos z.2)
  rw [le_div_iff₀ (by positivity : 0 < 1 + ‖z.2‖ ^ 2)]
  rw [Spectrum.actual, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Xweight] at hz
  exact le_trans (le_of_eq (by field_simp)) hz

theorem Y_norm (u : Spectrum.Space) : (∫ z, ‖u z‖^2) = ‖u‖^2 := by
  apply Complex.ofReal_injective
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [MeasureTheory.L2.inner_def] at hi
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hi
  rw [← integral_complex_ofReal]
  exact hi

/-- Dominated convergence in the precise conjugated Y space. -/
theorem Y_limit {U : ℕ → Spectrum.Space} {u : Spectrum.Space}
    (hU : ∀ j, XBound m (U j) a) (hu : XBound m u a)
    (he : ∀ᵐ z, Tendsto (fun j => Spectrum.actual m (U j) z) atTop
      (𝓝 (Spectrum.actual m u z))) : Tendsto U atTop (𝓝 u) := by
  have hi : Tendsto (fun j => ∫ z, ‖(U j - u) z‖^2) atTop (𝓝 (∫ _z : Phase, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ (Y_majorant (a+a)) ?_ ?_
    · exact fun j => (((Lp.stronglyMeasurable (U j - u)).measurable.norm).pow_const 2).aestronglyMeasurable
    · intro j
      filter_upwards [(hU j).raw, hu.raw, Lp.coeFn_sub (U j) u] with z hz hw hd
      rw [Real.norm_of_nonneg (sq_nonneg _), hd, add_div]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hz hw)) _
    · filter_upwards [he, ae_all_iff.mpr fun j => Lp.coeFn_sub (U j) u] with z hz hd
      let c : ℂ := ↑(Real.sqrt (m.value z.2))
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos _)).ne'
      have hh : Tendsto (fun j => U j z) atTop (𝓝 (u z)) := by
        change Tendsto (fun j => c * U j z) atTop (𝓝 (c * u z)) at hz
        simpa only [mul_div_cancel_left₀ _ hc] using hz.div_const c
      simpa only [hd, Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using
        (hh.sub_const (u z)).norm.pow 2
  simp only [Y_norm, integral_zero] at hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hi.sqrt


def ConvergesY (m : Maxwell) (F : ℕ → Rep) (f : Rep) (t : ℝ) :=
  ∃ (U : ℕ → Spectrum.Space) (u : Spectrum.Space),
    (∀ j, ∀ᵐ z, Spectrum.actual m (U j) z = (F j (t,z) : ℂ)) ∧
    (∀ᵐ z, Spectrum.actual m u z = (f (t,z) : ℂ)) ∧ Tendsto U atTop (𝓝 u)

theorem convergesY_of_X {F : ℕ → Rep}
    (hF : ∀ j, Measurable (F j)) (hf : Measurable f)
    (hb : ∀ j, ∀ᵐ z : Phase, |F j (t,z)| * Xweight m z.2 ≤ a)
    (he : ∀ᵐ z, Tendsto (fun j => F j (t,z)) atTop (𝓝 (f (t,z)))) :
    ConvergesY m F f t := by
  have hb' : ∀ᵐ z : Phase, |f (t,z)| * Xweight m z.2 ≤ a := by
    filter_upwards [he,ae_all_iff.mpr hb] with z hz hw
    exact le_of_tendsto' (hz.abs.mul_const _) hw
  obtain ⟨u,hu,eu⟩ := X_lift (hf.comp (measurable_const.prodMk measurable_id)) hb'
  choose U hU eU using fun j =>
    X_lift ((hF j).comp (measurable_const.prodMk measurable_id)) (hb j)
  refine ⟨U,u,eU,eu,Y_limit hU hu ?_⟩
  filter_upwards [he,eu,ae_all_iff.mpr eU] with z hz hw hv
  simp only [hv,hw]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp hz

theorem Setup.core_convergence (A : Setup q m V η) {F : ℕ → Rep}
    (hF : ∀ j, Bound q 0 T (F j) a) (hf : Bound q 0 T f a) (he : Lim T F f)
    (ht : t ∈ Icc 0 T) : ConvergesY m (fun j => core m V (F j)) (core m V f) t := by
  obtain ⟨l,_,⟨H⟩,⟨L⟩⟩ := A.both
  obtain ⟨d,hd,hD⟩ := core_bound A.R m V
  refine convergesY_of_X (a := d * a) (fun j => core_meas _ _ (hF j).meas)
    (core_meas _ _ hf.meas) ?_ ?_
  · intro j
    have hb := (hF j).le t ht
    simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hb
    exact (hD (hF j).meas hf.nn hb).mono fun _ h => h.2
  · filter_upwards [H.limit (fun j => (hF j).reweight l) (hf.reweight l) he t ht,
      L.limit (fun j => (hF j).reweight l) (hf.reweight l) he t ht] with z hz hw
    exact hz.sub hw


/-- A single X bound for all compact-source corrections from a bounded family.
The constant depends on the time horizon through the homogeneous estimate. -/
theorem Setup.Z_X (A : Setup q m V η) (h : Damping T θ)
    (hS : Spectrum.linearFlow m S) (hX : LocalX m S T C) (a : ℝ) :
    ∃ d : ℝ, ∀ {W Z : Rep}, Bound q 0 T W a → Mild q m T θ univ 0 (core m V W) Z →
      ∀ t ∈ Icc 0 T, ∀ᵐ z : Phase, |Z (t,z)| * Xweight m z.2 ≤ d := by
  obtain ⟨D, hd, hD⟩ := core_bound A.R m V
  refine ⟨T * (C * (D*a)), ?_⟩
  intro W Z hw hz t ht
  obtain ⟨U,p,hp,_⟩ := A.Z_formula h hS hX hw hz
  apply hp.X h hX (mul_nonneg hd hw.nn) _ ht
  intro s hs
  have hb := hw.le s hs
  simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hb
  filter_upwards [hD hw.meas hw.nn hb, hp.source s hs] with z h₁ h₂
  rw [h₂,Complex.norm_real,Real.norm_eq_abs]
  exact h₁.2

theorem Bound.of_lim {F : ℕ → Rep} (hF : ∀ j, Bound q 0 T (F j) a)
    (hf : Measurable f) (he : Lim T F f) : Bound q 0 T f a := by
  refine ⟨hf, (hF 0).nn, fun t ht => ?_⟩
  filter_upwards [he t ht, ae_all_iff.mpr fun j => (hF j).le t ht] with z hz hw
  exact le_of_tendsto' ((hz.abs.mul_const _).const_mul _) hw

/-- Both Y limits in Lemma 2.2, with the correction written as g - W. -/
theorem Setup.Y_convergence (A : Setup q m V η) (h : Damping T θ)
    (hS : Spectrum.linearFlow m S) (hX : LocalX m S T C)
    {W Z : ℕ → Rep} {w z : Rep}
    (hW : ∀ j, Bound q 0 T (W j) a)
    (hZ : ∀ j, Mild q m T θ univ 0 (core m V (W j)) (Z j))
    (hw : Measurable w) (hz : Measurable z)
    (ew : Lim T W w) (ez : Lim T Z z) (ht : t ∈ Icc 0 T) :
    ConvergesY m (fun j => core m V (W j)) (core m V w) t ∧ ConvergesY m Z z t := by
  obtain ⟨d,hd⟩ := A.Z_X h hS hX a
  refine ⟨A.core_convergence hW (Bound.of_lim hW hw ew) ew ht,
    convergesY_of_X ?_ hz (fun j => hd (hW j) (hZ j) t ht) (ez t ht)⟩
  intro j
  obtain ⟨_,hb⟩ := (hZ j).1
  exact hb.meas

end ExactFluid.LinearSource
end
