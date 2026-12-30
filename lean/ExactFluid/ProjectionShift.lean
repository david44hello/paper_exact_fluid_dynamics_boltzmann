-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Adapted
public import ExactFluid.SplitAssembly

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

/-!
# Spatial covariance of the physical projections

Use the witnesses `Q, L, D, hs, hL, hi` and the representation `R` of
`SplitBridge.StrongResult`. With `A := hs.adapted hab hc ha`, the three
intertwining laws in the adapted norm are

* `SplitBridge.adapted_i_shift hs hab hc D hi A`
* `hL.adapted_data_shift hs hab hc D R A`
* `hL.adapted_src_shift hs hab hc D R A`.

The projections use the same real slow space and physical inclusion throughout.
Continuity in the translation parameter is proved on L² and on the finite-
dimensional slow space. The passage through Gas uses only bounded a.e. limits.
-/

open MeasureTheory Filter Topology Spectrum

theorem ambientShift_zero (x : Space) : ambientShift 0 x = x := by
  apply Lp.ext
  filter_upwards [ambientShift_ae 0 x] with z hz
  simpa only [origin, zero_add, Prod.mk.eta] using hz

theorem ambientShift_add (u v : Box) (x : Space) :
    ambientShift (u + v) x = ambientShift u (ambientShift v x) := by
  apply Lp.ext
  filter_upwards [ambientShift_ae (u + v) x, ambientShift_ae u (ambientShift v x),
    (origin_preserves u).quasiMeasurePreserving.ae (ambientShift_ae v x)] with z ha hu hv
  rw [ha, hu, hv]
  simp only [origin, add_comm u v, add_assoc]

/-- Strong continuity for the actual pullback on Gaussian L². -/
theorem continuous_ambientShift (x : Space) : Continuous (fun u => ambientShift u x) := by
  have hj : Continuous (Function.uncurry origin) := by
    change Continuous (fun p : Box × Phase => (p.1 + p.2.1, p.2.2))
    exact (continuous_fst.add continuous_snd.fst).prodMk continuous_snd.snd
  let F : Box → C(Phase, Phase) :=
    fun u => ⟨origin u, hj.comp (continuous_const.prodMk continuous_id')⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ hj
  have _ : SigmaCompactSpace Phase := inferInstance
  have _ : BorelSpace Phase := inferInstance
  have _ : Measure.InnerRegularCompactLTTop (volume : Measure Phase) := inferInstance
  have _ : IsLocallyFiniteMeasure (volume : Measure Phase) := inferInstance
  exact (continuous_const (y := x)).compMeasurePreservingLp (μ := (volume : Measure Phase))
    hF (fun u => origin_preserves u) (by norm_num)

namespace AdaptedCoordinates

variable {S : CFlow} {γ γ₁ : ℝ} {Q : Splitting S γ} (A : AdaptedCoordinates Q γ₁)

@[simp] theorem T_zero (y : realSlow S γ) : A.T 0 y = y := by
  apply A.change.symm.injective
  apply Subtype.ext
  rw [← A.translation, ambientShift_zero]

theorem T_add (u v : Box) (y : realSlow S γ) :
    A.T (u + v) y = A.T u (A.T v y) := by
  apply A.change.symm.injective
  apply Subtype.ext
  rw [← A.translation, ← A.translation, ← A.translation, ambientShift_add]

@[simp] theorem T_neg_apply (u : Box) (y : realSlow S γ) : A.T (-u) (A.T u y) = y := by
  rw [← A.T_add, neg_add_cancel, A.T_zero]

@[simp] theorem T_apply_neg (u : Box) (y : realSlow S γ) : A.T u (A.T (-u) y) = y := by
  rw [← A.T_add, add_neg_cancel, A.T_zero]

theorem continuous_T_apply (y : realSlow S γ) : Continuous (fun u => A.T u y) := by
  have h : Continuous (fun u => A.change.symm (A.T u y)) := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    exact (continuous_ambientShift (A.change.symm y)).congr (fun u => A.translation u y)
  exact (A.change.continuous.comp h).congr (fun _ => A.change.apply_symm_apply _)

theorem continuous_T_clm : Continuous (fun u => (A.T u).toContinuousLinearMap) := by
  let := finite_real Q
  exact continuous_clm_apply.mpr A.continuous_T_apply

/-- The isometries carry the topology induced by the operator norm here. -/
theorem continuous_T :
    Continuous[_, TopologicalSpace.induced
      (fun U : realSlow S γ →ₗᵢ[ℝ] realSlow S γ => U.toContinuousLinearMap) inferInstance] A.T :=
  continuous_induced_rng.mpr A.continuous_T_clm

theorem continuous_T_eval :
    Continuous (fun p : Box × realSlow S γ => A.T p.1 p.2) :=
  (A.continuous_T_clm.comp continuous_fst).clm_apply continuous_snd

@[simp] theorem T_clm_zero : (A.T 0).toContinuousLinearMap = 1 :=
  ContinuousLinearMap.ext A.T_zero

theorem T_clm_add (u v : Box) :
    (A.T (u + v)).toContinuousLinearMap =
      (A.T u).toContinuousLinearMap * (A.T v).toContinuousLinearMap :=
  ContinuousLinearMap.ext (A.T_add u v)

end AdaptedCoordinates
end ExactFluid.SpectralSplit

namespace ExactFluid.SplitBridge

open MeasureTheory Set Filter Topology SplitProjection SpectralSplit
open Spectrum (Space)

/-! ## From the Gaussian projection to physical sources

Translation acts by pullback under the same measure-preserving map in all
three spaces. The velocity cutoff and the conversion from states to sources
are independent of the translated variable. -/

def shiftY (u : Box) : Y →ₗᵢ[ℝ] Y :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (origin_preserves u)

theorem shiftY_ae (u : Box) (x : Y) :
    ∀ᵐ z : Phase, shiftY u x z = x (origin u z) :=
  Lp.coeFn_compMeasurePreserving x (origin_preserves u)

theorem up_shiftY (u : Box) (x : Y) :
    up (shiftY u x) = ambientShift u (up x) := by
  apply Lp.ext
  filter_upwards [up_ae (shiftY u x), shiftY_ae u x, ambientShift_ae u (up x),
    (origin_preserves u).quasiMeasurePreserving.ae (up_ae x)] with z ha hb hc hd
  rw [ha, hb, hc, hd]

private theorem shift_ae (u : Box) (g : Gas) :
    ∀ᵐ z : Phase, shift u g z = g (origin u z) :=
  Lp.coeFn_compMeasurePreserving g (origin_preserves u)

theorem cut_shift (u : Box) (g : Gas) (n : ℕ) :
    cut (shift u g) n = shift u (cut g n) := by
  apply Lp.ext
  filter_upwards [cut_eq (shift u g) n, shift_ae u g, shift_ae u (cut g n),
    (origin_preserves u).quasiMeasurePreserving.ae (cut_eq g n)] with z hc hs ht hg
  rw [hc, ht, hg]
  have hp : origin u z ∈ patch n ↔ z ∈ patch n := Iff.rfl
  by_cases h : z ∈ patch n
  · rw [indicator_of_mem h, indicator_of_mem (hp.mpr h), hs]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hp.mp h)]

theorem J_shift (m : Maxwell) (u : Box) (g : Gas) :
    J m (shift u g) = shift u (J m g) := by
  apply Lp.ext
  filter_upwards [J_eq m (shift u g), shift_ae u g, shift_ae u (J m g),
    (origin_preserves u).quasiMeasurePreserving.ae (J_eq m g)] with z hj hs ht hg
  rw [hj, hs, ht, hg]
  rfl

variable {m : Maxwell} {q γ γ₁ a b C : ℝ} {P : Evolution Space} {Q : Splitting P.S γ}
  {L : Flow (realSlow P.S γ)}

theorem sourceInY_shift (u : Box) {g : Gas} {x : Y} (hx : sourceInY q m g x) :
    sourceInY q m (shift u g) (shiftY u x) := by
  filter_upwards [shiftY_ae u x, shift_ae u g, (origin_preserves u).quasiMeasurePreserving.ae hx]
    with z hy hg he
  rw [hy, he, hg]
  rfl

variable (hs : RealEstimates P Q m q a b) (hab : a < b) (hc : ShiftCommutes P.S)
  (D : Split q m L) (hL : Matches Q L)
  (hi : ∀ x, density q (D.i x) =ᵐ[volume] physical m x)

include hL in
theorem Matches.proj_shift (u : Box) (x : Y) :
    L.P (shiftY u x) = hs.slowShift hab hc u (L.P x) := by
  apply Subtype.ext
  change (L.P (shiftY u x) : Space) = ambientShift u (L.P x)
  rw [hL.proj, up_shiftY, hL.proj]
  exact hs.toEstimates.commute hab (ambientShift u).toContinuousLinearMap (hc u) (up x)

include hi in
/-- Intertwining for the given inclusion of the split. -/
theorem i_shift (u : Box) (x : realSlow P.S γ) :
    shift u (D.i x) = D.i (hs.slowShift hab hc u x) := by
  apply Lp.ext
  filter_upwards [shift_ae u (D.i x), (origin_preserves u).quasiMeasurePreserving.ae (hi x),
    ambientShift_ae u x, hi (hs.slowShift hab hc u x)] with z hg hx hu hy
  apply hg.trans
  apply (div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp
  change density q (D.i x) (origin u z) = density q (D.i (hs.slowShift hab hc u x)) z
  rw [hx, hy]
  change physical m x (origin u z) = physical m (ambientShift u x) z
  rw [physical, physical, Spectrum.actual, Spectrum.actual, hu]
  rfl

variable (R : let := hs.finite; Representation D (Module.finBasis ℝ _) C)

include hL R in
/-- Pass from the true Hilbert projection on every cutoff to the source
projection on all of Gas. The two limits use bounded a.e. convergence. -/
theorem Matches.src_shift (u : Box) (g : Gas) :
    D.src (shift u g) = hs.slowShift hab hc u (D.src g) := by
  let := hs.finite
  have he (n : ℕ) : D.src (cut (shift u g) n) = hs.slowShift hab hc u (D.src (cut g n)) := by
    obtain ⟨x, hx, _⟩ := cut_repr q m g n
    rw [cut_shift, D.agree (sourceInY_shift u hx), D.agree hx, hL.proj_shift hs hab hc]
  have ht := ((hs.slowShift hab hc u).continuous.tendsto _).comp (R.bounded_limit (cut_limit g))
  exact tendsto_nhds_unique (R.bounded_limit (cut_limit (shift u g)))
    (ht.congr (fun n => (he n).symm))

include hL R in
theorem Matches.data_shift (u : Box) (g : Gas) :
    D.data (shift u g) = hs.slowShift hab hc u (D.data g) := by
  change D.src (J m (shift u g)) = hs.slowShift hab hc u (D.src (J m g))
  rw [J_shift, hL.src_shift hs hab hc D R]

include hL hi R hab hc in
theorem Matches.slow_shift (u : Box) (g : Gas) :
    D.i (D.data (shift u g)) = shift u (D.i (D.data g)) := by
  rw [hL.data_shift hs hab hc D R, i_shift hs hab hc D hi]

include hL hi R hab hc in
theorem Matches.slowSrc_shift (u : Box) (g : Gas) :
    J m (D.i (D.src (shift u g))) = shift u (J m (D.i (D.src g))) := by
  rw [hL.src_shift hs hab hc D R, ← i_shift hs hab hc D hi, J_shift]

include hL hi R hab hc in
theorem Matches.fast_shift (u : Box) (g : Gas) :
    D.fast (shift u g) = shift u (D.fast g) := by
  change shift u g - D.i (D.data (shift u g)) = shift u (g - D.i (D.data g))
  rw [map_sub, hL.slow_shift hs hab hc D hi R]

include hL hi R hab hc in
theorem Matches.fastSrc_shift (u : Box) (g : Gas) :
    D.fastSrc (shift u g) = shift u (D.fastSrc g) := by
  change shift u g - J m (D.i (D.src (shift u g))) = shift u (g - J m (D.i (D.src g)))
  rw [map_sub, hL.slowSrc_shift hs hab hc D hi R]

/-! ## The same maps in the adapted norm of Theorem 2.1 -/

variable (A : AdaptedCoordinates Q γ₁)

theorem change_slowShift (u : Box) (x : realSlow P.S γ) :
    A.change (hs.slowShift hab hc u x) = A.T u (A.change x) := by
  apply A.change.symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [← A.translation, ContinuousLinearEquiv.symm_apply_apply]
  rfl

include hs hab hc hi in
theorem adapted_i_shift (u : Box) (y : realSlow P.S γ) :
    shift u ((D.i.comp A.change.symm.toContinuousLinearMap) y) =
      (D.i.comp A.change.symm.toContinuousLinearMap) (A.T u y) := by
  change shift u (D.i (A.change.symm y)) = D.i (A.change.symm (A.T u y))
  rw [i_shift hs hab hc D hi]
  congr 1
  apply Subtype.ext
  exact A.translation u y

include hL hab hc R in
theorem Matches.adapted_src_shift (u : Box) (g : Gas) :
    (A.change.toContinuousLinearMap.comp D.src) (shift u g) =
      A.T u ((A.change.toContinuousLinearMap.comp D.src) g) := by
  change A.change (D.src (shift u g)) = A.T u (A.change (D.src g))
  rw [hL.src_shift hs hab hc D R, change_slowShift hs hab hc A]

include hL hab hc R in
theorem Matches.adapted_data_shift (u : Box) (g : Gas) :
    (A.change.toContinuousLinearMap.comp D.data) (shift u g) =
      A.T u ((A.change.toContinuousLinearMap.comp D.data) g) := by
  change A.change (D.data (shift u g)) = A.T u (A.change (D.data g))
  rw [hL.data_shift hs hab hc D R, change_slowShift hs hab hc A]

end ExactFluid.SplitBridge
end
