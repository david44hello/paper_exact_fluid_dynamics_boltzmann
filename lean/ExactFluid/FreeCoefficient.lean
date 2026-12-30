-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.VelocityGraph
public import ExactFluid.SlowGenerator
public import ExactFluid.DuhamelDerivative
public import ExactFluid.SliceKernel

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Spectrum SpectralSplit

def Slice (k : Wave) (J : Space →L[ℂ] H) : Prop :=
  ∀ f : Space, ∀ᵐ v : Velocity, J f v = ∫ x, character k x * f (x,v)

variable {k : Wave} {J : Space →L[ℂ] H}

theorem char_cont (k : Wave) : Continuous (character k) := by
  unfold character
  fun_prop

theorem Slice.represents (hJ : Slice k J) {x : Space} {m : Maxwell} {q : ℝ}
    {g : Gas} (hr : IsReal x) (hg : density q g =ᵐ[volume] physical m x) :
    Represents m q g k (J x) := by
  have hreal := realPart_ae x
  rw [show realPart x = x from hr] at hreal
  have he : ∀ᵐ v : Velocity, ∀ᵐ a : Box,
      (density q g (a,v) : ℂ) = ↑(Real.sqrt (m.value v)) * x (a,v) := by
    apply Measure.ae_ae_of_ae_prod (μ:= (volume : Measure Velocity))
      (ν:= (volume : Measure Box))
      (p:=fun z => (density q g z.swap : ℂ) = ↑(Real.sqrt (m.value z.1)) * x z.swap)
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hreal] with z hz hx
    rw [hz,physical,actual,hx]
    simp
  filter_upwards [he,hJ x] with v hv hj
  rw [Fluid.coefficient,hj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hv] with a ha
  rw [ha]
  ring

theorem Slice.kernel (hJ : Slice k J) (m : Maxwell) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {K : Space →L[ℂ] Space} (hK : Flights.Acts K (Physical.kernel m A B)) (f : Space) :
    ∀ᵐ v : Velocity, J (K f) v = ∫ w, Physical.kernel m A B v w * J f w :=
  SliceKernel.commute _ (char_cont k) (Fluid.char_norm k) J hJ _
    (physical_row m hA.le hB.le) f (K f) (hK f)

def exponent (p : Free.Rate) (k : Wave) (v : Velocity) :=
  -(p.freq v : ℂ) - Complex.I * ↑(inner ℝ (frequencyVector k) v)

theorem Slice.flight (hJ : Slice k J) (p : Free.Rate) (f : Space) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ v : Velocity, J (Free.flow p t f) v =
      Complex.exp ((t:ℂ) * exponent p k v) * J f v := by
  have hf : ∀ᵐ v : Velocity, ∀ᵐ x : Box, Free.flow p t f (x,v) =
      Real.exp (-p.freq v*t) • f (Flights.move x t v,v) :=
    Measure.ae_ae_of_ae_prod (μ:= (volume : Measure Velocity))
      (ν:= (volume : Measure Box))
      (p:=fun z => Free.flow p t f z.swap =
        Real.exp (-p.freq z.1*t) • f (Flights.move z.2 t z.1,z.1))
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Free.flow_ae p t ht f))
  filter_upwards [hJ (Free.flow p t f),hJ f,hf] with v hU hj hv
  let a : Box := fun j => ↑(t * v j)
  have mp : MeasurePreserving (fun x : Box => x + a) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
      (f := fun j x => x + a j) (fun j => measurePreserving_add_right volume (a j))
  rw [hU,hj,← mp.integral_comp (MeasurableEquiv.addRight a).measurableEmbedding,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [mp.quasiMeasurePreserving.ae hv] with x hx
  have hm : Flights.move (x+a) t v = x := by
    ext j
    simp [Flights.move,Flights.fold,a]
  have hc : character k (x+a) = character k x *
      Complex.exp (↑t * (-Complex.I * ↑(inner ℝ (frequencyVector k) v))) :=
    Conservation.character_flow k (x,v) t
  rw [hx,hm,hc,Complex.real_smul,Complex.ofReal_exp,exponent,
    show (t:ℂ) * (-↑(p.freq v) - Complex.I * ↑(inner ℝ (frequencyVector k) v)) =
      (t:ℂ) * (-Complex.I * ↑(inner ℝ (frequencyVector k) v)) + ↑(-p.freq v*t) by
        push_cast; ring, Complex.exp_add]
  ring

end ModeEnergy

end ExactFluid
end
