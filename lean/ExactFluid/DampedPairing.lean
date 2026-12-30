-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedGrad

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The undamped Grad gap and the explicit projection pairing. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {g : Profile} {A : ℝ}

def amount (m : Maxwell) (a : Coeff) :=
  m.mass * (a.1^2 + m.temperature * (∑ i, a.2.1 i ^ 2) + 6*a.2.2^2)

theorem amount_nonneg (m : Maxwell) (a : Coeff) : 0 ≤ amount m a := by
  have hm := m.mass_pos
  have ht := m.temp_pos
  unfold amount
  positivity

theorem coeff_bound (m : Maxwell) :
    ∃ b > (0:ℝ), ∀ a, b * ‖a‖^2 ≤ amount m a := by
  let c := min 1 m.temperature
  have hm := m.mass_pos
  have ht := m.temp_pos
  have hc : 0 < c := lt_min zero_lt_one ht
  have hc1 : c ≤ 1 := min_le_left _ _
  have hct : c ≤ m.temperature := min_le_right _ _
  refine ⟨m.mass*c, mul_pos hm hc, fun a => ?_⟩
  have hsum : 0 ≤ ∑ i, a.2.1 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : ‖a.2.1‖^2 ≤ ∑ i, a.2.1 i ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) hsum]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hsum, sq_abs]
    exact Finset.single_le_sum (f := fun i => a.2.1 i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [amount,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  have h₁ := mul_le_mul_of_nonneg_right hc1 (sq_nonneg a.1)
  have h₂ := mul_le_mul_of_nonneg_right hct hsum
  have h₃ := mul_le_mul_of_nonneg_right hc1 (sq_nonneg a.2.2)
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |a.1| (max ‖a.2.1‖ |a.2.2|) with h|h
  · rw [max_eq_right h]
    rcases le_total ‖a.2.1‖ |a.2.2| with h'|h'
    · rw [max_eq_right h', sq_abs]
      linarith only [h₃, sq_nonneg a.1, mul_nonneg ht.le hsum, sq_nonneg a.2.2]
    · rw [max_eq_left h']
      linarith only [mul_le_mul_of_nonneg_left hv hc.le,h₂,sq_nonneg a.1,sq_nonneg a.2.2]
  · rw [max_eq_left h, sq_abs]
    linarith only [h₁,mul_nonneg ht.le hsum,sq_nonneg a.2.2]

theorem weighted_power (m : Maxwell) :
    ∃ C > (0:ℝ), ∀ f : Profile, (∫ v, collisionEnergy m (macroX m f) v) ≤
      C * amount m (coordinates m f) := by
  obtain ⟨b,hb,h⟩ := coeff_bound m
  let Q := modeMap m (fun v => Real.sqrt (nu m v)) (mode_memν m)
  let L : Coeff →L[ℝ] Yv := ⟨Q,Q.continuous_of_finiteDimensional⟩
  refine ⟨(‖L‖^2+1)/b,by positivity,fun f => ?_⟩
  let a := coordinates m f
  have he : (∫ v, collisionEnergy m (macroX m f) v) = ‖L a‖^2 := by
    change _ = ‖modeMap m _ (mode_memν m) (coordinates m f)‖^2
    rw [mode_norm]
    apply integral_congr_ae
    filter_upwards with v
    rw [collisionEnergy,mul_pow,Real.sq_sqrt ((frequency m).nu_pos v).le,
      ← projected_mode, mul_pow, mul_left_comm]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm a) 2).trans ?_
  rw [mul_pow,div_mul_eq_mul_div, le_div_iff₀ hb]
  exact (show ‖L‖^2 * ‖a‖^2 * b = ‖L‖^2 * (b * ‖a‖^2) by ring).trans_le
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (h a) (by positivity) (by positivity))

def pairing (m : Maxwell) (f : Profile) (v : Velocity) :=
  (1/poly 2 v)^2 * (f v * macroX m f v)

theorem pairing_eq (m : Maxwell) (f : Profile) (v : Velocity) :
    pairing m f v = gaussian m v * f v * polynomial m (coordinates m f) v := by
  have he := projected_mode m f v
  have hv : gaussian m v = Real.sqrt (m.value v) / poly 2 v := by
    rw [gaussian,Xweight,inv_div,poly_eq,show (2:ℝ)/2 = 1 by norm_num,Real.rpow_one]
  unfold mode at he
  rw [pairing,hv]
  calc
    _ = 1/poly 2 v*f v*(1/poly 2 v * macroX m f v) := by ring
    _ = _ := by rw [he]; ring

theorem pairing_integral (m : Maxwell) (hg : Measurable g) (hb : ∀ w, |g w| ≤ A) :
    Integrable (pairing m g) ∧ (∫ v, pairing m g v) = amount m (coordinates m g) := by
  let f := fun v => gaussian m v * g v
  let a := coordinates m g
  let u := fun (i : Fin 3) v => ((v-m.mean) i * f v) * a.2.1 i
  let e := fun v => (temperatureMode m v * f v) * a.2.2
  obtain ⟨D,h⟩ := physical_weighted m hg hb
  have hq : (6:ℝ) < 7 := by norm_num
  have hi : Integrable (fun v => f v * a.1) := (h.mass hq).mul_const _
  have hu (i : Fin 3) : Integrable (u i) := (h.velocity hq m.mean i).mul_const _
  have he : Integrable e := (h.energy hq m).mul_const _
  have hj : Integrable (fun v => ∑ i, u i v) := integrable_finsetSum _ (fun i _ => hu i)
  have hk : Integrable (fun v => f v * a.1 + ∑ i, u i v) := hi.add hj
  have hp : pairing m g = fun v => (f v * a.1 + ∑ i, u i v) + e v := by
    funext v
    rw [pairing_eq]
    simp only [polynomial,Fin.sum_univ_three,u,e,temperatureMode,a,f]
    ring
  rw [hp]
  refine ⟨hk.add he,?_⟩
  rw [integral_add hk he,integral_add hi hj,integral_finsetSum _ (fun i _ => hu i)]
  have ht := m.temp_pos
  have hm := m.mass_pos
  have h₀ : (∫ v, f v) = a.1 * m.mass := by
    change _ = ((∫ v, f v) / m.mass) * m.mass
    rw [div_mul_cancel₀ _ hm.ne']
  have h₁ (i : Fin 3) : (∫ v, (v-m.mean) i * f v) = a.2.1 i * m.mass * m.temperature := by
    change _ = ((∫ v, (v-m.mean) i * f v) / m.temperature / m.mass) * m.mass * m.temperature
    rw [div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ ht.ne']
  have h₂ : (∫ v, temperatureMode m v * f v) = a.2.2 * m.mass * 6 := by
    change _ = ((∫ v, temperatureMode m v * f v) / 6 / m.mass) * m.mass * 6
    rw [div_mul_cancel₀ _ hm.ne',div_mul_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  simp only [u,e,integral_mul_const,h₀,h₁,h₂,amount,Fin.sum_univ_three]
  unfold a
  ring

/-- The original undamped quadratic form in X coordinates. -/
def Rows.gain (H : Rows m) (f : Profile) (v : Velocity) :=
  (1/poly 2 v)^2 * (f v * ∫ w, H.k v w * f w)

theorem Rows.gain_int (H : Rows m) (hg : Measurable g) (hb : ∀ v, |g v| ≤ A) :
    Integrable (H.gain g) := by
  have ha := (abs_nonneg _).trans (hb 0)
  have hm : Measurable (fun v => ∫ w, H.k v w * g w) :=
    integral_meas (H.meas.mul (hg.comp measurable_snd))
  have hi : Measurable (H.gain g) :=
    ((measurable_const.div (measurable_poly 2)).pow_const 2).mul (hg.mul hm)
  refine (vel_int.mul_const (A * (H.L*A))).mono' hi.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs,Rows.gain,abs_mul,abs_of_nonneg (sq_nonneg (_ : ℝ)),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb v)
    (row_bound (H.integrable v) (H.row v) ha hb) (abs_nonneg _) ha) (sq_nonneg _)

theorem Rows.form_identity (H : Rows m) (hg : Measurable g) (hb : ∀ v, |g v| ≤ A) :
    (∫ v, gainEnergy H.kernel g v) = (∫ v, H.gain g v) - amount m (coordinates m g) := by
  obtain ⟨hp,he⟩ := pairing_integral m hg hb
  rw [← he, ← integral_sub (H.gain_int hg hb) hp]
  apply integral_congr_ae
  filter_upwards with v
  have h : macroX m g v = ∫ w, projectionRow m v w * g w := by
    rw [macroX, projection_formula m hg hb, gaussian, mul_inv_cancel_left₀ (Xweight_pos _ _).ne']
  change (1/poly 2 v)^2 * (g v * ∫ w, H.subP v w * g w) = H.gain g v - pairing m g v
  rw [H.split_integral hg hb, Rows.gain, pairing, h]
  ring

/-- Lemma Grad(ii), for the original gain K, with ν and P from
MemoryPDE. This only requires the velocity quadratic form domain. -/
structure Gap (H : Rows m) where
  c : ℝ
  pos : 0 < c
  bound : ∀ f : Profile, Measurable f → (∃ A, ∀ v, |f v| ≤ A) →
    Integrable (collisionEnergy m f) →
    c * (∫ v, collisionEnergy m (f - macroX m f) v) ≤
      (∫ v, collisionEnergy m f v) - ∫ v, H.gain f v

/-- Subtracting P restores macroscopic dissipation. The sign and size
of the pairing are computed directly from the five moments. -/
def Gap.grad {H : Rows m} (G : Gap H) : Grad H.kernel := by
  let C := (weighted_power m).choose
  have hC := (weighted_power m).choose_spec
  refine ⟨G.c,C,fun f => amount m (coordinates m f), fun _ => amount_nonneg _ _,
    G.pos,hC.1,?_⟩
  intro f hf hb hi
  obtain ⟨D,hD⟩ := hb
  obtain ⟨_,_,hp⟩ := macro_control m
  have ip := (hp f).1
  refine ⟨ip,micro_int hf hi ip,hC.2 f,?_⟩
  rw [H.form_identity hf hD]
  linarith only [G.bound f hf ⟨D,hD⟩ hi]

end
end ExactFluid.DampedCore
