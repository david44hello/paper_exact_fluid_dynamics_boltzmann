-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveFlow

@[expose] public section
noncomputable section
namespace ExactFluid.PositiveFlow
open MeasureTheory Set Filter
open SlowGas (flow shiftL)
open scoped ENNReal

variable {q a b s t : ℝ} {m : Maxwell} {M : Gas}
variable {g h H K : ℝ → Gas}

namespace Transport

theorem congrOn (he : Transport q m a b g H) (hab : a ≤ b)
    (eg : EqOn g h (Icc a b)) (eH : EqOn H K (Icc a b)) :
    Transport q m a b h K := he.restrict le_rfl hab le_rfl eg eH

theorem equilibrium (h : ExactFluid.equilibrium q m M) (a b : ℝ) :
    Transport q m a b (fun _ => M) 0 := by
  refine ⟨fun _ z => m.value z.2,0,(SlowGas.maxwell_measurable m).comp measurable_snd.snd,
    measurable_const,fun _ _ => ?_,fun _ _ => ?_,?_⟩
  · filter_upwards [h] with z hz using hz.symm
  · exact ae_of_all _ fun z => by simp [rhs,density]
  exact ae_of_all _ fun z _ _ => ⟨intervalIntegrable_const,by simp [flow]⟩

theorem background (hm : ExactFluid.equilibrium q m M) :
    Transport q m a b (fun u => M + g u) H ↔ Transport q m a b g H := by
  constructor
  · intro he
    have hsub := he.sub (equilibrium hm a b)
    rw [sub_zero,show (fun u => M + g u) - (fun _ => M) = g by
      funext u; simp] at hsub
    exact hsub
  · intro he
    have hh := (equilibrium hm a b).add he
    rw [zero_add] at hh
    exact hh

/-- Changing both origins preserves the simultaneous exceptional set.
The new characteristic starts at the inverse time shift of the translated
point, as opposed to translating each time slice separately. -/
theorem move (he : Transport q m a b g H) (d : ℝ) (c : Box)
    (ha : d+s = a) (hb : d+t = b) :
    Transport q m s t (fun u => shiftL c (g (d+u))) (fun u => shiftL c (H (d+u))) := by
  subst a b
  obtain ⟨f,j,hf,hj,hu,hh,hl⟩ := he
  have mem {u} (h : u ∈ Icc s t) : d+u ∈ Icc (d+s) (d+t) :=
    ⟨by gcongr; exact h.1,by gcongr; exact h.2⟩
  have meas {v : SlowGas.Rep} (hv : Measurable (Function.uncurry v)) :
      Measurable (Function.uncurry (SlowGas.move d c v)) :=
    hv.comp ((measurable_const.add measurable_fst).prodMk
      ((origin_preserves c).measurable.comp measurable_snd))
  refine ⟨SlowGas.move d c f,SlowGas.move d c j,meas hf,meas hj,
    fun u h => ?_,fun u h => ?_,?_⟩
  · filter_upwards [(origin_preserves c).quasiMeasurePreserving.ae (hu _ (mem h)),
      SlowGas.density_shift q c (g (d+u))] with z hz hw using hz.trans hw.symm
  · filter_upwards [(origin_preserves c).quasiMeasurePreserving.ae (hh _ (mem h)),
      SlowGas.density_shift q c (H (d+u))] with z hz hw
    exact hz.trans (congrArg (MemoryPDE.nu m z.2 * ·) hw.symm)
  filter_upwards [(SlowGas.base_preserves d c).quasiMeasurePreserving.ae hl] with z hz u h
  have hi := hz _ (mem h)
  simp only [SlowGas.move_eval]
  let v := fun r => j r (flow r (SlowGas.base d c z))
  refine ⟨?_,?_⟩
  · simpa only [add_sub_cancel_left] using hi.1.comp_add_left d
  · rw [intervalIntegral.integral_comp_add_left (f := v)]
    exact hi.2

theorem timeShift (he : Transport q m a b g H) (d : ℝ) (ha : d+s = a) (hb : d+t = b) :
    Transport q m s t (fun u => g (d+u)) (fun u => H (d+u)) := by
  simpa only [SlowGas.shiftL_apply,shift_zero] using he.move d 0 ha hb

theorem spaceShift (he : Transport q m a b g H) (c : Box) :
    Transport q m a b (shiftL c ∘ g) (shiftL c ∘ H) := by
  simpa only [zero_add,Function.comp_def] using he.move 0 c (zero_add a) (zero_add b)

end Transport
end ExactFluid.PositiveFlow
end
