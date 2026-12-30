-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralSplit

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

open MeasureTheory Set Filter Topology Spectrum

/-- Translation in the spatial variable in the ambient Gaussian space,
using the same sign convention as `ExactFluid.shift`. -/
def ambientShift (u : Box) : Space →ₗᵢ[ℝ] Space :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (origin_preserves u)

theorem ambientShift_ae (u : Box) (x : Space) :
    ∀ᵐ z : Phase, ambientShift u x z = x (origin u z) :=
  Lp.coeFn_compMeasurePreserving x (origin_preserves u)

theorem ambientShift_real (u : Box) {x : Space} (hx : IsReal x) :
    IsReal (ambientShift u x) := by
  apply Lp.ext
  filter_upwards [realPart_ae (ambientShift u x), ambientShift_ae u x,
    (origin_preserves u).quasiMeasurePreserving.ae (realPart_ae x)] with z he hs hr
  rw [show realPart x = x from hx] at hr
  rw [he, hs, ← hr]

/-- Only the positive-time commutation is needed to restrict translations. -/
def ShiftCommutes (S : CFlow) : Prop :=
  ∀ u : Box, ∀ t ≥ 0, ∀ x, ambientShift u (S t x) = S t (ambientShift u x)

namespace LinearData

variable {m : Maxwell} (P : LinearData m)

theorem shift_kernel (u : Box) (x : Space) :
    ambientShift u (P.K x) = P.K (ambientShift u x) := by
  obtain ⟨k,hk,_⟩ := P.weighted
  apply Lp.ext
  filter_upwards [ambientShift_ae u (P.K x),
    (origin_preserves u).quasiMeasurePreserving.ae (hk x), hk (ambientShift u x),
    Flights.slices (p := fun z => ambientShift u x z = x (origin u z))
      (ambientShift_ae u x)] with z hs hx he hu
  rw [hs,hx,he]
  apply integral_congr_ae
  filter_upwards [hu] with w hw
  rw [hw]
  rfl

theorem shift_free (u : Box) {t : ℝ} (ht : 0 ≤ t) (x : Space) :
    ambientShift u (P.U t x) = P.U t (ambientShift u x) := by
  apply Lp.ext
  filter_upwards [ambientShift_ae u (P.U t x),
    (origin_preserves u).quasiMeasurePreserving.ae (P.flight t ht x),
    P.flight t ht (ambientShift u x),
    (Flights.shear t).quasiMeasurePreserving.ae (ambientShift_ae u x)] with z hs hx he hu
  rw [hs,hx,he,hu]
  have hmove : Flights.move (u + z.1) t z.2 = u + Flights.move z.1 t z.2 := by
    ext i
    simp [Flights.move, Flights.fold, add_assoc]
  simp only [origin,hmove]

private theorem shift_short (u : Box) (x : Space) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ P.τ) :
    ambientShift u (P.T t x) = P.T t (ambientShift u x) := by
  let L := (ambientShift u).toContinuousLinearMap
  have h (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      L (P.iterate x n s) = P.iterate (L x) n s := by
    induction n generalizing s with
    | zero => simp [iterate]
    | succ n ih =>
      have hf {v : ℝ} (hv : 0 ≤ v) (y : Space) : L (P.U v y) = P.U v (L y) :=
        P.shift_free u hv y
      have hk (y : Space) : L (P.K y) = P.K (L y) := P.shift_kernel u y
      rw [iterate,iterate,map_add,hf hs,
        ← L.intervalIntegral_comp_comm (P.integrable_step (P.continuous_iterate x n) s)]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs]
      intro r hr
      dsimp only
      rw [hf (sub_nonneg.mpr hr.2),hk,ih r hr.1]
  exact tendsto_nhds_unique ((L.continuous.tendsto _).comp (P.converges x ht ht'))
    ((P.converges (L x) ht ht').congr (fun n => (h n t ht).symm))

/-- Commutation on all positive times follows from the free flights,
the velocity kernel, and the convergent short-time Duhamel iterates. -/
theorem shift_commutes : ShiftCommutes P.evolution.S := by
  intro u t ht x
  change ambientShift u (P.T t x) = P.T t (ambientShift u x)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/P.τ)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (div_nonneg ht P.τpos.le) hn
  let s := t / n
  have hs : 0 ≤ s := div_nonneg ht hn'.le
  have hs' : s ≤ P.τ := (div_le_iff₀ hn').mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ P.τpos).mp hn).le)
  have h (j : ℕ) : ambientShift u (P.T (j*s) x) = P.T (j*s) (ambientShift u x) := by
    induction j with
    | zero => simp [P.linear.1.zero]
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,
        P.linear.1.add _ _ hs (mul_nonneg (Nat.cast_nonneg _) hs),
        P.linear.1.add _ _ hs (mul_nonneg (Nat.cast_nonneg _) hs),P.shift_short u _ hs hs',ih]
  simpa only [s, mul_div_cancel₀ _ hn'.ne'] using h n

end LinearData

end ExactFluid.SpectralSplit
end
