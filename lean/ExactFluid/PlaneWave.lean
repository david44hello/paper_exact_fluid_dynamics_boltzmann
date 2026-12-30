-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectrumForward

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlaneWave
open SlowGas.Modes SpectralSplit Spectrum ModeEnergy

variable {m : Maxwell} {k : Wave} {ψ : Profile} {c : ℂ} {A B C : ℝ}

def unweight (m : Maxwell) (ψ : Profile) (v : Velocity) : ℂ :=
  ψ v / (Real.sqrt (m.value v) : ℂ)

theorem cancel (m : Maxwell) (ψ : Profile) (v : Velocity) :
    ↑(Real.sqrt (m.value v)) * unweight m ψ v = ψ v :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne')

theorem measurable (h : Domain m ψ) : Measurable (unweight m ψ) := by
  exact h.1.div (Complex.continuous_ofReal.measurable.comp (measurable_maxwell m).sqrt)

theorem unweight_mem (h : Domain m ψ) : MemLp (unweight m ψ) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (measurable h).aestronglyMeasurable).mpr
  apply h.2.mono' ((measurable h).norm.pow_const _).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _),unweight,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (m.value_pos _).le,energy]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (sq_nonneg _))) (m.value_pos _).le

def plane (m : Maxwell) (k : Wave) (ψ : Profile) (z : Phase) :=
  character (-k) z.1 * unweight m ψ z.2

theorem plane_mem (h : Domain m ψ) (k : Wave) : MemLp (plane m k ψ) 2 := by
  have hm := ((Fluid.char_measurable (-k)).comp measurable_fst).mul
    ((measurable h).comp (measurable_snd (α:=Box)))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hh := (memLp_two_iff_integrable_sq_norm (measurable h).aestronglyMeasurable).mp
    (unweight_mem h)
  apply (hh.comp_snd (volume : Measure Box)).congr
  filter_upwards with z
  simp [Fluid.char_norm]

def vector (h : Domain m ψ) (k : Wave) : Space := (plane_mem h k).toLp _

theorem vector_eq (h : Domain m ψ) (k : Wave) :
    ⇑(vector h k) =ᵐ[volume] plane m k ψ := (plane_mem h k).coeFn_toLp

theorem displays (h : Domain m ψ) (k : Wave) :
    ∀ᵐ z : Phase, actual m (vector h k) z = character (-k) z.1 * ψ z.2 := by
  filter_upwards [vector_eq h k] with z hz
  rw [actual,hz,plane,mul_left_comm,cancel]

theorem nonzero (h : Domain m ψ) (k : Wave) (hne : ¬ ∀ᵐ v, ψ v = 0) : vector h k ≠ 0 := by
  intro hx
  have ha := displays h k
  rw [hx] at ha
  have hv : ∀ᵐ z : Phase, ψ z.2 = 0 := by
    filter_upwards [ha] with z hz
    have hn : character (-k) z.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [Fluid.char_norm]; simp)
    exact (mul_eq_zero.mp (hz.symm.trans (by simp [actual]))).resolve_left hn
  have hsec := Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Box))
    (ν:=(volume : Measure Velocity)) (p:=fun z => ψ z.2 = 0) hv
  obtain ⟨a,ha⟩ := hsec.exists
  exact hne ha

theorem linear_gain (h : Domain m ψ)
    (hg : Physical.GradFormula m A B) (G : Flights.Grad (Physical.kernel m A B) C) :
    ∀ᵐ v : Velocity, linear m ψ v + ↑(collisionRate m.value v) * ψ v =
      ↑(Real.sqrt (m.value v)) * ∫ w, Physical.kernel m A B v w * unweight m ψ w := by
  have hv := velocity_of_real G (fun _ _ => rfl) (real_velocity hg) _ (unweight_mem h)
  have hc (p : ℂ →L[ℝ] ℝ) := hv p (fun w => p (ψ w)) (p.continuous.measurable.comp h.1)
    (ae_of_all _ fun w => by rw [cancel])
  filter_upwards [hc Complex.reCLM,hc Complex.imCLM] with v hr hi
  apply Complex.ext
  · simpa [linear,rate] using hr
  · simpa [linear,rate] using hi


theorem flight (h : Domain m ψ) (k : Wave) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ z : Phase, Free.flow (rate m) t (vector h k) z =
      Complex.exp (↑t * exponent (rate m) k z.2) * vector h k z := by
  filter_upwards [Free.flow_ae (rate m) t ht (vector h k),vector_eq h k,
    (Flights.shear t).quasiMeasurePreserving.ae (vector_eq h k)] with z hu hv hf
  have hn : frequencyVector (-k) = -frequencyVector k := by
    ext j
    simp [frequencyVector]
  have he : character (-k) (Flights.move z.1 t z.2) =
      character (-k) z.1 *
        Complex.exp (↑(-t) * (-Complex.I * ↑(inner ℝ (frequencyVector (-k)) z.2))) :=
    Conservation.character_flow (-k) z (-t)
  change vector h k (Flights.move z.1 t z.2,z.2) = _ at hf
  rw [hu,hf,hv,plane,plane,he,hn,inner_neg_left,Complex.real_smul,Complex.ofReal_exp,exponent]
  rw [show (t:ℂ) * (-↑((rate m).freq z.2) - Complex.I * ↑(inner ℝ (frequencyVector k) z.2)) =
      ↑(-((rate m).freq z.2)*t) + ↑(-t) * (-Complex.I * ↑(-inner ℝ (frequencyVector k) z.2)) by
        push_cast; ring,Complex.exp_add]
  ring

theorem kernel (h : Domain m ψ) (k : Wave)
    (G : Flights.Grad (Physical.kernel m A B) C) :
    ∀ᵐ z : Phase, Raw.collisionMap G (vector h k) z =
      character (-k) z.1 * ∫ w, Physical.kernel m A B z.2 w * unweight m ψ w := by
  have hv := Measure.ae_ae_of_ae_prod (μ:=(volume : Measure Box))
    (ν:=(volume : Measure Velocity)) (p:= fun z => vector h k z = plane m k ψ z) (vector_eq h k)
  filter_upwards [Raw.collisionMap_acts G (vector h k),
    (Measure.quasiMeasurePreserving_fst (ν:=(volume : Measure Velocity))).ae hv] with z hz hw
  rw [hz,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw] with w he
  rw [he,plane,mul_left_comm]

theorem eigen_identity (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C) (h : SlowGas.Modes.Mode m (frequencyVector k) c ψ) :
    ∀ᵐ z : Phase, (c • vector h.1 k - Raw.collisionMap G (vector h.1 k) : Space) z =
      exponent (rate m) k z.2 * vector h.1 k z := by
  have hv : ∀ᵐ v, c * unweight m ψ v -
      (∫ w, Physical.kernel m A B v w * unweight m ψ w) =
      exponent (rate m) k v * unweight m ψ v := by
    filter_upwards [linear_gain h.1 hg G,h.2.2] with v hp he
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (m.value_pos v)).ne')
    rw [mul_sub,mul_left_comm _ c,cancel,← hp,mul_left_comm _ (exponent _ _ _),cancel]
    unfold SlowGas.Modes.generator at he
    unfold exponent
    change _ = (-(collisionRate m.value v : ℂ) - _) * _
    linear_combination -he
  filter_upwards [Lp.coeFn_sub (c • vector h.1 k) (Raw.collisionMap G (vector h.1 k)),
    Lp.coeFn_smul c (vector h.1 k),kernel h.1 k G,vector_eq h.1 k,
    (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure Box))).ae hv]
    with z hs hc hk he hz
  rw [hs,Pi.sub_apply,hc,Pi.smul_apply,smul_eq_mul,hk,he,plane]
  linear_combination character (-k) z.1 * hz

end PlaneWave

end ExactFluid
end
