-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralFlights

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Real ExactFluid.Spectrum

def realPart : Space →L[ℝ] Space :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2 volume

theorem realPart_ae (x : Space) : ∀ᵐ z : Phase, realPart x z = ((x z).re : ℂ) :=
  (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL x

/-- The flow T only has algebraic linearity. Its extension at negative times
is normalized to the identity. Free transport and the velocity kernel act
on the conjugated space. -/
structure LinearData (m : Maxwell) where
  T : Flow
  linear : linearFlow m T
  negative : ∀ t < 0, ∀ x, T t x = x
  ν : ℝ
  νpos : 0 < ν
  freq : Velocity → ℝ
  lower : ∀ v, ν ≤ freq v
  U : CFlow
  freeCont : Continuous (fun p : ℝ × Space => U p.1 p.2)
  flight : ∀ t ≥ 0, ∀ x : Space, ∀ᵐ z : Phase,
    U t x z = exp (-freq z.2*t) • x (Flights.move z.1 t z.2,z.2)
  K : Space →L[ℂ] Space
  realK : ∀ x, realPart (K x) = K (realPart x)
  d : ℝ
  dnn : 0 ≤ d
  weighted : ∃ k, Flights.Acts K k ∧ Flights.WeightedRows k d
  duhamel : ∀ t ≥ 0, ∀ x, T t x = U t x + ∫ s in (0:ℝ)..t, U (t-s) (K (T s x))

namespace LinearData
variable {m : Maxwell} (P : LinearData m)

theorem strong (x : Space) : Continuous (fun t => P.T t x) := by
  have he : (fun t => P.T t x) = fun t => P.T (max 0 t) x := by
    funext t
    rcases le_or_gt 0 t with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h.le,P.negative _ h,P.linear.1.zero]
  rw [he]
  exact (P.linear.1.continuous x).comp_continuous (continuous_const.max continuous_id')
    (fun _ => le_max_left _ _)

theorem pointwise {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    ∀ᵐ z : Phase, ‖P.U t x z‖ ≤ exp (-P.ν*t)*‖x (Flights.move z.1 t z.2,z.2)‖ := by
  filter_upwards [P.flight t ht x] with z hz
  rw [hz,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  gcongr
  exact P.lower _

theorem small_free {t : ℝ} (ht : 0 ≤ t) : exp (-P.ν*t) ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.νpos.le) ht)

theorem transport : Flights.Transport P.U := by
  intro t ht x
  filter_upwards [P.pointwise ht x] with z hz
  exact hz.trans (mul_le_of_le_one_left (norm_nonneg _) (P.small_free ht))

theorem freeY {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    ‖P.U t x‖ ≤ exp (-P.ν*t)*‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq,norm_sq]
  have hs := Flights.shear t
  let F := fun z : Phase => (Flights.move z.1 t z.2,z.2)
  have hx : Integrable (fun z => ‖x z‖^2) (Measure.map F volume) := by
    rw [show Measure.map F volume = volume from hs.map_eq]
    exact sq_integrable x
  have hi := (integrable_map_measure hx.aestronglyMeasurable hs.measurable.aemeasurable).mp hx
  have he := integral_map hs.measurable.aemeasurable hx.aestronglyMeasurable
  rw [hs.map_eq] at he
  rw [he,← integral_const_mul]
  apply integral_mono_ae (sq_integrable _) (hi.const_mul _)
  filter_upwards [P.pointwise ht x] with z hz
  simpa only [mul_pow, Function.comp_apply,F] using pow_le_pow_left₀ (norm_nonneg _) hz 2

theorem free (W : Balls Space) (hW : W = kineticX ∨ W = ambient Space)
    (t : ℝ) (ht : 0 ≤ t) (r : ℝ) (_hr : 0 ≤ r) (x : Space) (hx : x ∈ W.ball r) :
    P.U t x ∈ W.ball (exp (-P.ν*t)*r) := by
  rcases hW with rfl|rfl
  · have hh : ∀ᵐ z : Phase, ‖x z‖ ≤ r*weight z := hx
    filter_upwards [P.pointwise ht x,(Flights.shear t).quasiMeasurePreserving.ae hh] with z hz he
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  · exact (P.freeY ht x).trans (mul_le_mul_of_nonneg_left hx (exp_pos _).le)

def k := max P.d ‖P.K‖
theorem knn : 0 ≤ P.k := P.dnn.trans (le_max_left _ _)

theorem kernel (W : Balls Space) (hW : W = kineticX ∨ W = ambient Space)
    (r : ℝ) (hr : 0 ≤ r) (x : Space) (hx : x ∈ W.ball r) :
    P.K x ∈ W.ball (P.k*r) := by
  rcases hW with rfl|rfl
  · obtain ⟨k,hk,hw⟩ := P.weighted
    exact kineticX.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
      (Flights.schur_X hw hk hr hx)
  · exact (P.K.le_opNorm x).trans (mul_le_mul (le_max_right _ _) hx (norm_nonneg _) P.knn)

theorem free_real {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    realPart (P.U t x) = P.U t (realPart x) := by
  apply Lp.ext
  filter_upwards [realPart_ae (P.U t x),P.flight t ht x,P.flight t ht (realPart x),
    (Flights.shear t).quasiMeasurePreserving.ae (realPart_ae x)] with z hz h₁ h₂ h₃
  rw [hz,h₁,h₂,h₃]
  generalize exp (-P.freq z.2*t) = a
  simp

def iterate (x : Space) : ℕ → ℝ → Space
  | 0, _ => 0
  | n+1, t => P.U t x + ∫ s in (0:ℝ)..t, P.U (t-s) (P.K (iterate x n s))

theorem continuous_step {f : ℝ → Space} (hf : Continuous f) :
    Continuous (Function.uncurry (fun t s => P.U (t-s) (P.K (f s)))) :=
  P.freeCont.comp ((continuous_fst.sub continuous_snd).prodMk
    (P.K.continuous.comp (hf.comp continuous_snd)))

theorem continuous_iterate (x : Space) (n : ℕ) : Continuous (P.iterate x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (P.freeCont.comp (continuous_id'.prodMk continuous_const)).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (P.continuous_step ih) continuous_id')

theorem integrable_step {f : ℝ → Space} (hf : Continuous f) (t : ℝ) :
    IntervalIntegrable (fun s => P.U (t-s) (P.K (f s))) volume 0 t :=
  ((P.continuous_step hf).comp (continuous_const.prodMk continuous_id')).intervalIntegrable 0 t

def τ := (2*(P.k+1))⁻¹

theorem τpos : 0 < P.τ := by
  have hk := P.knn
  unfold τ
  positivity

theorem short {t : ℝ} (ht : t ≤ P.τ) : t*P.k ≤ 1/2 := by
  have hk := P.knn
  apply le_trans (mul_le_mul_of_nonneg_right ht hk)
  unfold τ
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith

theorem short_bound {W : Balls Space} (hW : W = kineticX ∨ W = ambient Space)
    {r : ℝ} (hr : 0 ≤ r) {x : Space} (hx : x ∈ W.ball r) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ P.τ) : P.iterate x n t ∈ W.ball (2*r) := by
  have hk := P.knn
  induction n generalizing t with
  | zero => exact W.zero (by positivity)
  | succ n ih =>
    have h₁ := W.mono (mul_le_of_le_one_left hr (P.small_free ht)) (P.free W hW t ht r hr x hx)
    have h₂ : (∫ s in (0:ℝ)..t, P.U (t-s) (P.K (P.iterate x n s))) ∈
        W.ball ((t-0)*(P.k*(2*r))) := by
      apply W.integral (by positivity) ht
      intro s hs
      apply W.mono (mul_le_of_le_one_left (by positivity) (P.small_free (sub_nonneg.mpr hs.2)))
      exact P.free W hW _ (sub_nonneg.mpr hs.2) _ (by positivity) _
        (P.kernel W hW _ (by positivity) _ (ih hs.1 (hs.2.trans ht')))
    exact W.mono (by linarith only [mul_le_mul_of_nonneg_right (P.short ht') hr])
      (W.add h₁ h₂)

theorem short_error {x : Space} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 P.τ, ‖P.T t x‖ ≤ M) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ P.τ) :
    ‖P.T t x - P.iterate x n t‖ ≤ (1/2:ℝ)^n * M := by
  have hk := P.knn
  induction n generalizing t with
  | zero => simpa [iterate] using h t ⟨ht,ht'⟩
  | succ n ih =>
    rw [iterate,P.duhamel t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (P.integrable_step (P.strong x) t)
        (P.integrable_step (P.continuous_iterate x n) t)]
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=P.k*((1/2:ℝ)^n*M)) ?_)
    · rw [sub_zero,abs_of_nonneg ht,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right (P.short ht')
        (show 0 ≤ (1/2:ℝ)^n*M by positivity)]
    · intro s hs
      rw [uIoc_of_le ht] at hs
      rw [← map_sub,← map_sub]
      apply (P.freeY (sub_nonneg.mpr hs.2) _).trans
      apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (P.small_free (sub_nonneg.mpr hs.2)))
      exact (P.K.le_opNorm _).trans (mul_le_mul (le_max_right _ _)
        (ih hs.1.le (hs.2.trans ht')) (norm_nonneg _) hk)

theorem converges (x : Space) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ P.τ) :
    Tendsto (fun n => P.iterate x n t) atTop (𝓝 (P.T t x)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=0) (b:=P.τ)).bddAbove_image
    (P.strong x).norm.continuousOn
  have h (s : ℝ) (hs : s ∈ Icc 0 P.τ) : ‖P.T s x‖ ≤ M := hM ⟨s,hs,rfl⟩
  have hn := (norm_nonneg _).trans (h t ⟨ht,ht'⟩)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const M
  rw [zero_mul] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ hl
  intro n
  rw [dist_comm,dist_eq_norm]
  exact P.short_error hn h n ht ht'

theorem short_real (x : Space) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ P.τ) :
    realPart (P.T t x) = P.T t (realPart x) := by
  have h (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      realPart (P.iterate x n s) = P.iterate (realPart x) n s := by
    induction n generalizing s with
    | zero => simp [iterate]
    | succ n ih =>
      rw [iterate,iterate,map_add,P.free_real hs,
        ← realPart.intervalIntegral_comp_comm (P.integrable_step (P.continuous_iterate x n) s)]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs]
      intro r hr
      dsimp only
      rw [P.free_real (sub_nonneg.mpr hr.2),P.realK,ih r hr.1]
  exact tendsto_nhds_unique ((realPart.continuous.tendsto _).comp (P.converges x ht ht'))
    ((P.converges (realPart x) ht ht').congr (fun n => (h n t ht).symm))

theorem on_interval (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (hn : t ≤ n * P.τ) (x : Space) :
    realPart (P.T t x) = P.T t (realPart x) ∧
    ∀ W : Balls Space, W = kineticX ∨ W = ambient Space → ∀ r ≥ 0,
      x ∈ W.ball r → P.T t x ∈ W.ball (2^n*r) := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := le_antisymm (by simpa using hn) ht
    simp [this,P.linear.1.zero]
  | succ n ih =>
    let s := min P.τ t
    have hs₁ : 0 ≤ s := le_min P.τpos.le ht
    have hs₂ : s ≤ P.τ := min_le_left _ _
    have hu : 0 ≤ t-s := sub_nonneg.mpr (min_le_right _ _)
    have hnu : t-s ≤ n * P.τ := by
      push_cast at hn
      unfold s
      have hh : 0 ≤ n * P.τ := mul_nonneg (Nat.cast_nonneg n) P.τpos.le
      rcases le_total P.τ t with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    obtain ⟨he,hb⟩ := ih hu hnu
    have heq (y : Space) : P.T t y = P.T s (P.T (t-s) y) := by
      simpa using P.linear.1.add s (t-s) hs₁ hu y
    constructor
    · rw [heq x,heq (realPart x),P.short_real _ hs₁ hs₂,he]
    · intro W hW r hr hx
      rw [heq x,pow_succ',mul_assoc]
      exact (W.closed _).mem_of_tendsto (P.converges _ hs₁ hs₂)
        (Eventually.of_forall fun i => P.short_bound hW (by positivity)
          (hb W hW r hr hx) i hs₁ hs₂)

theorem bounded (t : ℝ) (_ht : 0 ≤ t) :
    ∃ M ≥ (0:ℝ), ∀ W : Balls Space, W = kineticX ∨ W = ambient Space →
    ∀ s ∈ Icc 0 t, ∀ r ≥ 0, ∀ x ∈ W.ball r, P.T s x ∈ W.ball (M*r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t/P.τ)
  refine ⟨2^n,by positivity,?_⟩
  intro W hW s hs r hr x hx
  exact (P.on_interval n hs.1 (hs.2.trans ((div_lt_iff₀ P.τpos).mp hn).le) x).2 W hW r hr hx

theorem commutes (t : ℝ) (ht : 0 ≤ t) (x : Space) :
    realPart (P.T t x) = P.T t (realPart x) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t/P.τ)
  exact (P.on_interval n ht ((div_lt_iff₀ P.τpos).mp hn).le x).1

theorem time_continuous (t : ℝ) : Continuous (P.T t) := by
  rcases le_or_gt 0 t with ht|ht
  · obtain ⟨M,_,hb⟩ := P.bounded t ht
    exact ((P.T t).mkContinuous M fun x =>
      hb (ambient Space) (Or.inr rfl) t ⟨ht,le_rfl⟩ ‖x‖ (norm_nonneg _) x (le_refl ‖x‖)).continuous
  · exact continuous_id.congr fun x => (P.negative t ht x).symm

def evolution : Evolution Space where
  X := kineticX
  ν := P.ν
  νpos := P.νpos
  k := P.k
  knn := P.knn
  U := P.U
  S t := ⟨P.T t,P.time_continuous t⟩
  K := P.K
  law := P.linear.1
  freeCont := P.freeCont
  strong := P.strong
  duhamel := P.duhamel
  embedding := embedding
  free := P.free
  kernel := P.kernel
  bounded := P.bounded

end LinearData
end ExactFluid.SpectralSplit
end
