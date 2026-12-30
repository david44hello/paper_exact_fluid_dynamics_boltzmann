-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedOrbit

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Homogeneous decay for essential supremum data. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {E : Evolution K}

/-- Erase only points exceeding an essential upper bound. Taking the
countable intersection keeps joint measurability for parameter families. -/
def good (g : Density) (z : Point) : Prop :=
  ∀ q : ℚ, (∀ᵐ p : Point, |g p| ≤ (q : ℝ)) → |g z| ≤ (q : ℝ)

open scoped Classical in
def clean (g : Density) (z : Point) := if good g z then g z else 0

theorem clean_ae (g : Density) : clean g =ᵐ[volume] g := by
  have h : ∀ᵐ z : Point, good g z := by
    rw [show (good g) = (fun z => ∀ q : ℚ, (∀ᵐ p : Point, |g p| ≤ (q : ℝ)) →
      |g z| ≤ (q : ℝ)) from rfl]
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : ∀ᵐ p : Point, |g p| ≤ (q : ℝ)
    · exact hq.mono fun _ hz _ => hz
    · exact ae_of_all _ fun _ hc => False.elim (hq hc)
  filter_upwards [h] with z hz
  exact ite_eq_left hz

theorem clean_bound {g : Density} {A : ℝ} (hA : 0 ≤ A) (h : ∀ᵐ z : Point, |g z| ≤ A)
    (z : Point) : |clean g z| ≤ A := by
  unfold clean
  split
  · rename_i hz
    by_contra! hlt
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    exact hq'.not_ge (hz q (h.mono fun _ hu => hu.trans hq.le))
  · rwa [abs_zero]

theorem clean_meas {α : Type*} [MeasurableSpace α] {f : α → Density}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a : α × Point => clean (f a.1) a.2) := by
  unfold clean
  refine Measurable.ite ?_ hf measurable_const
  simp only [good, ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  let S := {a : α × Point | ¬ |f a.1 a.2| ≤ (q:ℝ)}
  have hm : MeasurableSet S := (measurableSet_le hf.abs measurable_const).compl
  have hq : Measurable (fun t : α => (volume : Measure Point) (Prod.mk t ⁻¹' S)) :=
    measurable_measure_prodMk_left hm
  have hn : MeasurableSet {a : α × Point | ∀ᵐ p : Point, |f a.1 p| ≤ (q:ℝ)} :=
    measurableSet_eq_fun (hq.comp measurable_fst) measurable_const
  simp only [imp_iff_not_or, ofPred_or]
  exact hn.compl.union (measurableSet_le hf.abs measurable_const)

def datum (m : Maxwell) (g : Density) : Density :=
  clean (fun z => g z * Xweight m z.2)

theorem datum_meas {α : Type*} [MeasurableSpace α] {f : α → Density}
    (m : Maxwell) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a : α × Point => datum m (f a.1) a.2) :=
  clean_meas (f := fun t z => f t z * Xweight m z.2)
    (hf.mul ((Xweight_meas m).comp measurable_snd.snd))

theorem measurable_datum {g : Density} (m : Maxwell) (hg : Measurable g) :
    Measurable (datum m g) :=
  (datum_meas (f := fun _ : Unit => g) m (hg.comp measurable_snd)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

theorem datum_bound {g : Density} {A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ᵐ z : Point, |g z| * Xweight m z.2 ≤ A) (z : Point) : |datum m g z| ≤ A := by
  refine clean_bound ha ?_ z
  filter_upwards [hg] with p hp
  rwa [abs_mul, abs_of_pos (Xweight_pos _ _)]

theorem datum_ae (m : Maxwell) (g : Density) :
    ∀ᵐ z : Point, gaussian m z.2 * datum m g z = g z := by
  filter_upwards [clean_ae (fun z => g z * Xweight m z.2)] with z hz
  unfold datum gaussian
  rw [hz, mul_comm (g z), inv_mul_cancel_left₀ (Xweight_pos _ _).ne']

/-- A representative of the same homogeneous flow, in physical coordinates. -/
def propagator (E : Evolution K) : Propagator :=
  fun t g z => gaussian m z.2 * E.S (datum m g) t z

theorem decay_of_local (G : LocalEstimate E) :
    ∃ σ > (0:ℝ), ∃ B ≥ (0:ℝ), GaussianDecay m (propagator E) σ B := by
  obtain ⟨σ,hσ,B,hB,h⟩ := X_decay G
  refine ⟨σ,hσ,B,hB,?_⟩
  intro t ht g D hg hd hb
  filter_upwards with z
  rw [propagator, abs_mul, abs_of_pos (gaussian_pos _ _), gaussian, mul_comm _ |E.S _ _ _|,
    mul_assoc, inv_mul_cancel₀ (Xweight_pos _ _).ne', mul_one]
  exact h _ D (measurable_datum _ hg) hd (datum_bound hd hb) t ht z

end
end ExactFluid.DampedCore
