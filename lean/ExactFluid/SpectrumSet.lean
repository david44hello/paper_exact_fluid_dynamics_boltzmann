-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Essential
public import ExactFluid.Exterior
public import ExactFluid.ModeEnergy

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace FrequencySpectrum
open HighFrequency ExactFluid.Semigroup

/-- The wave vectors of the torus give only finitely many possible
exceptions to the exclusion of nontrivial finite-dimensional closures. -/
theorem finite_exceptions {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ m, Physical.GradFormula m A B) (m : Maxwell) :
    ∃ J : Finset Wave, ∀ w ∉ J, ∀ T : ℝ → Module.End ℂ Y₀,
      IsContinuousSemigroup T →
      (∀ x : (generator T).domain, Physical.boltzmannGraph m (frequencyVector w) x (generator T x)) →
      ∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥ := by
  obtain ⟨k₀,_,no⟩ := Physical.no_closure_of_gradFormula A B hA hB hg
  obtain ⟨J,hJ⟩ := FiniteModes.modes (k₀ * m.mass)
  refine ⟨J,?_⟩
  intro w hw T hT hgen
  have hbound : k₀ * m.mass ≤ ‖frequencyVector w‖ := by
    rw [ModeEnergy.frequency_norm]
    exact le_of_not_gt fun h => hw (hJ w h)
  exact ((no m _ hbound).2 T ⟨hT,hgen⟩).1

/-- Spectral set for the physical graph after adding a bounded linear perturbation.
The inverse sought is a bounded everywhere-defined inverse to B + L - z. -/
def spectralSet (m : Maxwell) (k : Velocity) (L : Y₀ →L[ℂ] Y₀) : Set ℂ :=
  {z | ¬ ∃ R : Y₀ →L[ℂ] Y₀, ∀ x f : Y₀, R f = x ↔
    Physical.boltzmannGraph m k x (f + z • x - L x)}

/-- Essential spectrum in the compact-perturbation sense. -/
def essentialSet (m : Maxwell) (k : Velocity) : Set ℂ :=
  {z | ∀ L : Y₀ →L[ℂ] Y₀, IsCompactOperator L → z ∈ spectralSet m k L}

variable {m : Maxwell} {A B : ℝ} {K : Y₀ →L[ℂ] Y₀}

theorem mem_spectralSet (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (hK : Represents m A B K) (k : Velocity) (L : Y₀ →L[ℂ] Y₀) (z : ℂ) :
    z ∈ spectralSet m k L ↔ ¬ Resolves m k (K + L) z := by
  simp only [spectralSet, mem_ofPred_eq, Resolves, Physical.boltzmannGraph_eq m hA hB hg k]
  apply not_congr
  apply exists_congr
  intro R
  apply forall_congr'
  intro x
  apply forall_congr'
  intro f
  apply iff_congr Iff.rfl
  unfold Physical.graph
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [hK x,Lp.coeFn_sub (f + z • x) (L x),Lp.coeFn_add f (z • x),
      Lp.coeFn_smul z x,Lp.coeFn_add (K x) (L x)] with v hv hs ha hz hp
  rw [hs,Pi.sub_apply,ha,Pi.add_apply,hz,Pi.smul_apply,smul_eq_mul,
    show (K + L) x = K x + L x from rfl,hp,Pi.add_apply,← hv,symbol]
  constructor <;> intro e <;> linear_combination e

theorem noEigen_of_physical (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (hK : Represents m A B K) (k : Velocity) (z : ℂ)
    (h : ∀ u, Physical.boltzmannGraph m k u (z • u) → u = 0) :
    NoEigen m k K z := by
  intro x hd he
  apply h
  rw [Physical.boltzmannGraph_eq m hA hB hg k]
  refine ⟨hd,?_⟩
  filter_upwards [he,hK x,Lp.coeFn_smul z x] with v hv hk hs
  rw [hs,Pi.smul_apply,smul_eq_mul,← hk]
  unfold symbol at hv
  linear_combination -hv

/-- For a compact physical integral term, high frequency leaves precisely the
closed range of the collision and transport symbol. Every point of this set
remains spectral under every compact perturbation. -/
theorem spectral_equality (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ m, Physical.GradFormula m A B)
    (hr : SpectralSplit.RieszReduction.SingleOperatorRiesz Y₀) :
    ∃ k₀ > (0:ℝ), ∀ m : Maxwell, ∀ K : Y₀ →L[ℂ] Y₀,
      Represents m A B K → IsCompactOperator K → ∀ k : Velocity, k₀ * m.mass ≤ ‖k‖ →
        spectralSet m k 0 = closure (range (symbol m k)) ∧
        essentialSet m k = spectralSet m k 0 ∧
        ∀ z : ℂ, ∀ u, Physical.boltzmannGraph m k u (z • u) → u = 0 := by
  obtain ⟨k₀,hh,no⟩ := Physical.no_closure_of_gradFormula A B hA hB hg
  refine ⟨k₀,hh,?_⟩
  intro m K hK hc k hk
  have h := (no m k hk).1
  have sub : closure (range (symbol m k)) ⊆ essentialSet m k := by
    intro z hz L hL
    exact (mem_spectralSet hA hB (hg m) hK k L z).mpr (essential m k _ z (hc.add hL) hz)
  have sub' : essentialSet m k ⊆ spectralSet m k 0 :=
    fun _ hz => hz 0 isCompactOperator_zero
  have eq : spectralSet m k 0 = closure (range (symbol m k)) := by
    refine Subset.antisymm ?_ (sub.trans sub')
    intro z hz
    by_contra out
    have e := (mem_spectralSet hA hB (hg m) hK k 0 z).mp hz
    rw [add_zero] at e
    exact e (exterior m k K z hc hr (noEigen_of_physical hA hB (hg m) hK k z (h z)) out)
  exact ⟨eq,Subset.antisymm sub' (eq ▸ sub),h⟩

end FrequencySpectrum

end ExactFluid
end
