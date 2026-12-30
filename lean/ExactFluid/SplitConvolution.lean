-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SplitKinetic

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


open LinearSource (Rep)

theorem damp_eq (θ : ℝ → ℝ) {s t : ℝ} (h : s ≤ t) :
    SplitProjection.damp θ t s = LinearSource.damp θ t s := by
  rw [SplitProjection.damp,intervalIntegral.integral_of_le h]
  rfl

theorem up_down_actual {u : Space} {f : State}
    (hm : ∀ᵐ z, Spectrum.actual m u z = (f z : ℂ)) : up (down u) = u := by
  rw [up_down]
  apply Lp.ext
  filter_upwards [realPart_ae u,hm] with z hz he
  rw [hz]
  have h : (Real.sqrt (m.value z.2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (root_pos m z).ne'
  apply mul_left_cancel₀ h
  change (Real.sqrt (m.value z.2) : ℂ) * ((u z).re : ℂ) = Spectrum.actual m u z
  rw [he,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simpa [Spectrum.actual] using congrArg Complex.re he

theorem x_down {u : Space} {r : ℝ} (h : LinearSource.XBound m u r) :
    XBound (down u) r := by
  have he : ∀ᵐ z, ‖u z‖ ≤ r * weight z := (x_iff _ _ _).mp h
  filter_upwards [he,down_ae u] with z hz hw
  rw [hw]
  exact (Complex.abs_re_le_norm _).trans hz

theorem down_state {u : Space} {x : Gas}
    (hx : ∀ᵐ z, (Spectrum.actual m u z).re = density q x z) :
    stateInY q m x (down u) := by
  filter_upwards [hx,actual_down m u] with z hz he
  change (Spectrum.actual m u z).re = x z / poly q z.2 at hz
  rw [← he,mul_comm] at hz
  exact (div_eq_iff (poly_pos _ _).ne').mp hz.symm

theorem state_density {u : Y} {x : Gas} (hx : stateInY q m x u) :
    ∀ᵐ z, density q x z = rootM m z * u z := by
  filter_upwards [hx] with z hz
  change x z / poly q z.2 = _
  rw [hz,mul_div_cancel_right₀ _ (poly_pos _ _).ne', mul_comm]

theorem source_density {u : Y} {x : Gas} (hx : sourceInY q m x u) :
    ∀ᵐ z, density q x z * nu m z.2 = rootM m z * u z := by
  filter_upwards [hx] with z hz
  rw [hz,factor,starWeight,← mul_div_assoc, mul_div_cancel₀ _ (root_pos _ _).ne']
  change x z / poly q z.2 * nu m z.2 = _
  ring

theorem convolution_Y (h : LinearSource.Damping T θ) (hr : Restriction L P)
    (hX : LinearSource.LocalX m (flow P.S) T C)
    {n Z : Rep} {U : ℝ → Space} {p : ℝ × ℝ × Phase → ℝ}
    (hc : LinearSource.Convolution m (flow P.S) T θ n Z U p)
    (ha : 0 ≤ a) (hu : ∀ s ∈ Icc 0 T, LinearSource.XBound m (U s) a)
    (hz : Measurable Z) (ht : t ∈ Icc 0 T) :
    let f := fun s => SplitProjection.damp θ t s • L.S (t-s) (down (U s))
    IntervalIntegrable f volume 0 t ∧
      ∀ᵐ z : Phase, Z (t,z) = rootM m z * (∫ s in (0:ℝ)..t, f s) z := by
  intro f
  let k := fun u : ℝ × Phase => LinearSource.damp θ t u.1 * p (u.1,t,u.2) / rootM m u.2
  have hk : Measurable k :=
    (((LinearSource.damp_meas h.meas).comp (measurable_const.prodMk measurable_fst)).mul
      (hc.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).div
      (show Measurable (fun u : ℝ × Phase => rootM m u.2) by unfold rootM; fun_prop)
  have hs (s : ℝ) (h' : s ∈ Ioo 0 t) : s ∈ Icc 0 T := ⟨h'.1.le,h'.2.le.trans ht.2⟩
  have ho (s : ℝ) (h' : s ∈ Ioo 0 t) :
      f s = LinearSource.damp θ t s • down (P.S (t-s) (U s)) := by
    unfold f
    rw [damp_eq _ h'.2.le,hr.apply (sub_nonneg.mpr h'.2.le),
      up_down_actual (f := fun z => n (s,z)) (hc.source s (hs s h'))]
  have he (s : ℝ) (h' : s ∈ Ioo 0 t) : ∀ᵐ z, f s z = k (s,z) := by
    rw [ho s h']
    filter_upwards [hc.orbit t ht s h',actual_down m (P.S (t-s) (U s)),
      Lp.coeFn_smul (LinearSource.damp θ t s) (down (P.S (t-s) (U s)))] with z hp hd he
    change p (s,t,z) = (Spectrum.actual m (P.S (t-s) (U s)) z).re at hp
    simp only [he,Pi.smul_apply,smul_eq_mul,k,hp,← hd]
    rw [mul_left_comm, mul_div_cancel_left₀ _ (root_pos _ _).ne']
  have hb (s : ℝ) (h' : s ∈ Ioo 0 t) : XBound (f s) (C*a) := by
    have hy : XBound (down (P.S (t-s) (U s))) (C*a) :=
      x_down (hX.le _ _ ha (hu s (hs s h')) _ ⟨sub_nonneg.mpr h'.2.le,
        (sub_le_self _ h'.1.le).trans ht.2⟩)
    rw [ho s h']
    filter_upwards [hy,Lp.coeFn_smul (LinearSource.damp θ t s)
      (down (P.S (t-s) (U s)))] with z hz he
    rw [he,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos
      (show 0 < LinearSource.damp θ t s from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.le_one h'.1.le ht.2)).trans hz
  obtain ⟨v,_,hv⟩ := LinearSource.X_lift
    (hz.comp (measurable_const.prodMk measurable_id)) (hc.X h hX ha hu ht)
  have hrep : ∀ᵐ z, rootM m z * down v z = Z (t,z) := by
    filter_upwards [hv,actual_down m v] with z hz he
    rw [he,hz,Complex.ofReal_re]
    rfl
  have hv' : ∀ᵐ z, down v z = ∫ s in (0:ℝ)..t, k (s,z) := by
    filter_upwards [hrep,hc.formula t ht] with z hz he
    dsimp only [k]
    rw [intervalIntegral.integral_div,← he,← hz,mul_div_cancel_left₀ _ (root_pos _ _).ne']
  obtain ⟨hi,hi'⟩ := kernel_integral ht.1 hk he (mul_nonneg hX.nn ha) hb hv'
  rw [← hi']
  exact ⟨hi,hrep.mono fun _ h' => h'.symm⟩


variable {x : Gas} {N g : ℝ → Gas}

/-- The constants in the W estimate and the core bound are independent
of the window and damping, as required for the split source estimate. -/
theorem wz_law (A : LinearSource.Setup q m V η) (hS : Spectrum.linearFlow m (flow P.S))
    (hx : P.X = kineticX) (hr : Restriction L P)
    (ha : 0 ≤ a) (hrate : ∀ v, a ≤ η * nu m v) :
    ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), ∀ θ, WZLaw q m L θ a C T
      (LinearSource.Equation q m univ T θ) := by
  obtain ⟨D,hD,hcore⟩ := A.core_X
  have hη := A.pos
  refine ⟨D + η⁻¹,by positivity,?_⟩
  intro T hT θ x N g hsol
  obtain ⟨C,hX⟩ := localX P hx m hT
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  have hd := hsol.1
  obtain ⟨n,f,B,_,hn,_⟩ := hsol.2
  have hg := hsol.rep H hn
  obtain ⟨_,_,hw,hz,he,_,W,hW,hle⟩ := A.lemma22 hd x hn
  obtain ⟨_,hw'⟩ := hw.1
  obtain ⟨_,hz'⟩ := hz.1
  obtain ⟨U,p,hc,d,hd',hU⟩ := A.Z_formula hd hS hX hw' hz
  have hy := fun t ht => convolution_Y hd hr hX hc hd' hU hz'.meas (t := t) ht
  refine ⟨⟨W,fun s => down (U s),?_,?_,fun t ht => (hy t ht).1,?_⟩⟩
  · intro s hs c hnn hN
    have hb : LinearSource.past a s N ≤ c := by
      apply csSup_le (insert_nonempty _ _)
      rintro u (rfl|⟨r,hrr,rfl⟩)
      · exact hnn
      · exact hN r hrr
    refine (hle a ha hrate s hs).trans ?_
    change (exp (-a*(s-0))*‖x‖ + _) / η ≤ _
    rw [sub_zero,div_eq_inv_mul]
    apply mul_le_mul (le_add_of_nonneg_left hD) (add_le_add le_rfl hb) _ (by positivity)
    exact add_nonneg (by positivity) (hn.budget ha hs.2).nn
  · intro s hs
    apply x_down (m := m)
    filter_upwards [hc.source s hs,hcore hw'.meas hW s hs] with z hz hc'
    rw [hz,Complex.norm_real,Real.norm_eq_abs]
    exact hc'.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  · intro t ht
    filter_upwards [Lp.coeFn_sub (g t) (W t),hg t ht,hW t ht,he t ht,(hy t ht).2]
      with z hsub hu hw0 he0 hy0
    rw [hu,Pi.add_apply,hw0,hy0] at he0
    change g t z / poly q z.2 = W t z / poly q z.2 + _ at he0
    rw [hsub,Pi.sub_apply,← div_eq_iff (poly_pos q z.2).ne',sub_div,he0,add_sub_cancel_left,mul_comm]

theorem equation_sub (A : LinearSource.Setup q m V η)
    {y : Gas} {M f : ℝ → Gas}
    (hg : LinearSource.Equation q m univ T θ x N g)
    (hf : LinearSource.Equation q m univ T θ y M f) :
    LinearSource.Equation q m univ T θ (x-y) (fun t => N t - M t) (fun t => g t - f t) := by
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  have he : LinearSource.forcingDiff m θ θ N M f = fun t => N t - M t := by
    funext t
    simp [LinearSource.forcingDiff]
  have h := hg.sub hf H
  rw [he] at h
  exact h

end ExactFluid.SplitBridge
end
