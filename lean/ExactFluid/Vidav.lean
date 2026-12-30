-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LocalEnergy
public import ExactFluid.VidavDouble
public import ExactFluid.VidavWeight
public import ExactFluid.DuhamelSmall

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Damped

/-- Local energy at each spatial center. W controls the velocity-weighted norm.
X and Y separate its microscopic and macroscopic parts. P is the unweighted
macroscopic energy, and D is the collision dissipation. -/
structure Energy (c C α : ℝ) where
  E : ℝ → ℝ
  dE : ℝ → ℝ
  W : ℝ → ℝ
  X : ℝ → ℝ
  Y : ℝ → ℝ
  P : ℝ → ℝ
  D : ℝ → ℝ
  derivative : ∀ t ≥ 0, HasDerivWithinAt E (dE t) (Ici 0) t
  lower : ∀ t ≥ 0, α * E t ≤ W t
  nonneg : ∀ t ≥ 0, 0 ≤ E t
  micro : ∀ t ≥ 0, 0 ≤ X t
  macro_energy : ∀ t ≥ 0, 0 ≤ P t
  split : ∀ t ≥ 0, W t ≤ 2*(X t + Y t)
  dim : ∀ t ≥ 0, Y t ≤ C * P t
  coercivity : ∀ t ≥ 0, c * X t ≤ D t

/-- The admissible transport loss and decay rate are uniform in the center. -/
theorem weighted_energy {c C α : ℝ} (hc : 0 < c) (hC : 0 < C) (ha : 0 < α) :
    ∃ ε > (0:ℝ), ∃ rate > (0:ℝ), ∀ e : Energy c C α,
      (∀ t ≥ 0, e.dE t ≤ ε * e.W t - 2*(e.D t + e.P t)) →
      ∀ t ≥ 0, Real.sqrt (e.E t) ≤ Real.exp (-rate * t) * Real.sqrt (e.E 0) := by
  obtain ⟨l,hl,h⟩ := LocalEnergy.coercive c C hc hC
  refine ⟨l, hl, l*α/2, by positivity, ?_⟩
  intro e hE t ht
  have hd (s : ℝ) (hs : 0 ≤ s) : e.dE s ≤ -2 * (l*α/2) * e.E s := by
    have hw := mul_le_mul_of_nonneg_left (e.lower s hs) hl.le
    have hv := h _ _ _ _ _ (e.micro s hs) (e.macro_energy s hs)
      (e.split s hs) (e.dim s hs) (e.coercivity s hs)
    linarith only [hw,hv,hE s hs]
  have he := LocalEnergy.local_decay e.E e.dE _ e.derivative hd t ht
  apply (Real.sqrt_le_iff.mpr ⟨by positivity, he.trans_eq ?_⟩)
  rw [mul_pow,Real.sq_sqrt (e.nonneg _ le_rfl),sq (Real.exp _),← Real.exp_add]
  ring_nf

def iteratedWeight (ν d : ℝ) (y : ℝ → ℝ) (t s r : ℝ) :=
  Real.exp (-ν*(t-r)) * (1+s-r)^(3/2:ℝ) * Real.exp (d*(s-r)) * y r

def iterated (ν d : ℝ) (y : ℝ → ℝ) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, ∫ r in (0:ℝ)..s, iteratedWeight ν d y t s r

/-- A past local energy bound controls the double Duhamel integral. -/
theorem iterated_bound (ν l d : ℝ) (hl : 0 < l) (hd : 0 ≤ d) (hgap : l + d < ν) :
    ∃ K > (0:ℝ), ∀ (y : ℝ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ r ≥ 0, y r ≤ A * Real.exp (-l*r)) → ∀ t ≥ 0,
      (∀ s ∈ Icc 0 t, IntervalIntegrable (iteratedWeight ν d y t s) volume 0 s) →
      IntervalIntegrable (fun s => ∫ r in (0:ℝ)..s, iteratedWeight ν d y t s r) volume 0 t →
      iterated ν d y t ≤ K * A * Real.exp (-l*t) := by
  obtain ⟨C,hC,b,hb,h⟩ := VidavWeight.vidav ν l d hl hd hgap
  refine ⟨C/b^2, by positivity, ?_⟩
  intro y A ha hy t ht hi hii
  let M := A * (C * Real.exp (-l*t))
  have hstep (s : ℝ) (hs : s ∈ Icc 0 t) (r : ℝ) (hr : r ∈ Icc 0 s) :
      iteratedWeight ν d y t s r ≤ M * Real.exp (-b*(t-s)) * Real.exp (-b*(s-r)) := by
    unfold iteratedWeight
    have hsr : 0 ≤ 1+s-r := by linarith [hr.2]
    have h₁ := mul_le_mul_of_nonneg_left (hy r hr.1) (show 0 ≤
      Real.exp (-ν*(t-r)) * (1+s-r)^(3/2:ℝ) * Real.exp (d*(s-r)) by positivity)
    apply h₁.trans
    have h₂ := mul_le_mul_of_nonneg_left (h t s r hr.1 hr.2 hs.2) ha
    unfold M
    linarith only [h₂]
  exact (VidavDouble.double t b M ht hb (by unfold M; positivity) _ hstep hi hii).trans_eq
    (by unfold M; ring)

theorem vidav_decay (ν l d : ℝ) (hl : 0 < l) (hd : 0 ≤ d) (hgap : l + d < ν) :
    ∃ K > (0:ℝ), ∀ (g y : ℝ → ℝ) (A B D ε : ℝ), 0 ≤ A → 0 ≤ B → 0 ≤ D →
      0 ≤ ε → ε ≤ 1/2 → (∀ r ≥ 0, y r ≤ A * Real.exp (-l*r)) →
      (∀ t ≥ 0, ∀ s ∈ Icc 0 t, IntervalIntegrable (iteratedWeight ν d y t s) volume 0 s) →
      (∀ t ≥ 0, IntervalIntegrable (fun s => ∫ r in (0:ℝ)..s, iteratedWeight ν d y t s r) volume 0 t) →
      (∀ T ≥ 0, ∃ C, ∀ t ∈ Icc 0 T, g t ≤ C) →
      (∀ t ≥ 0, 0 ≤ g t) →
      (∀ t ≥ 0, ∀ M ≥ 0, (∀ s ∈ Icc 0 t, Real.exp (l*s)*g s ≤ M) →
        g t ≤ Real.exp (-l*t)*B + D * iterated ν d y t + ε*Real.exp (-l*t)*M) →
      ∀ t ≥ 0, g t ≤ 2 * (B + D*K*A) * Real.exp (-l*t) := by
  obtain ⟨K,hK,h⟩ := iterated_bound ν l d hl hd hgap
  refine ⟨K,hK,?_⟩
  intro g y A B D ε hA hB hD he hε hy hi hii hC hg hiter T ht
  refine DuhamelSmall.absorb _ _ _ (by positivity) he hε g T ht (hC T ht)
    (fun t h => hg t h.1) ?_
  intro t hT M hM hm
  have hbound := h y A hA hy t hT.1 (hi t hT.1) (hii t hT.1)
  linarith only [hiter t hT.1 M hM hm, mul_le_mul_of_nonneg_left hbound hD]

end Damped

end ExactFluid
end
