-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Periodic
public import ExactFluid.DampedCore

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open MemoryPDE

/-- Proposition 3.1 in all windows, including infinite time. For periodic
data the same functional returns periodic solutions on the whole space.
The periods can be any additive subgroup of the translations. -/
theorem proposition_3_1 {q : ℝ} {m : Maxwell}
    (R : R1 q) (H : GainLarge q m) (K : DampedCore.Rows m)
    (gap : DampedCore.Gap K) :
    ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧
      ∀ {I : Set ℝ} (W : Window I), ∃ fn : Functional I ε,
        FadingMemory q m I W ε C l fn ∧
        (∀ Λ : AddSubgroup Velocity, ∀ p x, ∀ (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
          periodicHistory Λ p → periodicField Λ x → periodicHistory Λ (fn p x hp hx)) ∧
        (∀ {J : Set ℝ} (W' : Window J) (f : Functional J ε), FadingMemory q m J W' ε C l f →
          ∀ incl : I ⊆ J, ∀ p x, ∀ (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
            ∃ hb : ‖restrictHistory incl p‖ ≤ ε,
              restrictHistory incl (f p x hp hx) = fn (restrictHistory incl p) x hb hx) := by
  obtain ⟨ε,C,l,he,hC,hl,h⟩ := DampedCore.fadingMemory gap R H
  refine ⟨ε,C,l,he,hC,hl,?_⟩
  intro I W
  obtain ⟨fn,hfn⟩ := h W
  exact ⟨fn,hfn,fun Λ _ _ hp hx => hfn.periodic Λ hp hx,
    fun _ _ h' incl _ _ hp hx => hfn.restrict h' incl hp hx⟩

end ExactFluid
end
