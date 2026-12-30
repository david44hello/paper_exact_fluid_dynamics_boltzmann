-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.FastSolverCutoff

@[expose] public section
noncomputable section
namespace ExactFluid.FastSolver

open MeasureTheory Set Filter PositiveFlow ExactFluid.Graph ExactFluid.Manifold SplitProjection
open PositiveFlow.Model (reverse)
open Real (exp)
open scoped RealInnerProductSpace NNReal

variable {q T U R t : ℝ} {m : Maxwell} {M : Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : SplitProjection.Flow E} {D : SplitProjection.Split q m F} {r : Rates}
variable {A : Model q m M D.i D.data r}
variable {a a' k : ℝ → ℝ} {n n' : ℝ → Gas} {z w : ℝ → Fast D.data}

open LinearSource (Equation Setup Damping core tailSet Represents)
open MemoryPDE (nu frequency poly poly_pos Xweight)
open scoped ENNReal
variable {C V η B ν : ℝ} {x : Gas} {N g : ℝ → Gas}
variable {f p : LinearSource.Rep}

/-- Pack Kc W into starred coordinates, retaining the *same* physical
representative. Truncation is exact since the core has compact support. -/
theorem core_source (H : Setup q m V η) (hf : LinearSource.Bound q 0 T f B)
    {j : ℕ} (hj : V ≤ j) :
    ∃ (X : ℝ → Gas) (b : ℝ), LinearSource.Source q m T
      (fun s => cut (X s) j) (core m V f) b := by
  obtain ⟨d,hd,_⟩ := LinearSource.core_uniform H.R m V hf
  obtain ⟨X,hX,hb⟩ := hd.pack
  refine ⟨J m ∘ X,‖J m‖ * d,hd.meas,mul_nonneg (norm_nonneg _) hd.nn,
    fun t ht => (cut_le _ _).trans (((J m).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _))),fun t ht => ?_⟩
  filter_upwards [cut_eq (J m (X t)) j,J_eq m (X t),hX t ht] with z hz hu hx
  change core m V f (t,z) = cut (J m (X t)) j z / poly q z.2 * nu m z.2
  rw [hz]
  by_cases hs : z ∈ patch j
  · change core m V f (t,z) = X t z / poly q z.2 at hx
    rw [hx,indicator_of_mem hs,hu,div_right_comm,div_mul_cancel₀ _ ((frequency m).nu_pos _).ne']
  · have hV : ¬‖z.2‖ < V := fun h => hs (h.le.trans hj)
    rw [LinearSource.core_eq,ite_eq_right hV,indicator_of_notMem hs,zero_div,zero_mul]

theorem core_X_bound {v : Y} {u : Gas} {s : ℝ} (hv : sourceInY q m u v)
    (hu : ∀ᵐ z : Phase, p (s,z) = density q u z * nu m z.2)
    (h : ∀ᵐ z : Phase, |p (s,z)| * Xweight m z.2 ≤ B) : XBound v B := by
  filter_upwards [hv,hu,h] with z he hz hB
  have hroot := root_pos m z
  have hvz : v z = p (s,z) / rootM m z := by
    rw [he,hz,SplitProjection.factor,starWeight]
    change u z * (nu m z.2 / poly q z.2 / rootM m z) =
      u z / poly q z.2 * nu m z.2 / rootM m z
    ring
  change |p (s,z)| * ((1 + ‖z.2‖ ^ 2) / rootM m z) ≤ B at hB
  rw [hvz,abs_div,abs_of_pos hroot,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rwa [div_mul_eq_mul_div,mul_div_assoc]

theorem zero_cut (j : ℕ) : cut 0 j = 0 := by
  apply Lp.ext
  filter_upwards [cut_eq 0 j] with z hz
  by_cases h : z ∈ patch j <;> simp [hz,h]

theorem zero_state {v : Y} (h : stateInY q m 0 v) : v = 0 := by
  have h' := (state_iff _ _ _ _).mp h
  rw [map_zero] at h'
  apply Lp.ext
  filter_upwards [h',Lp.coeFn_zero ℝ ∞ (volume : Measure Phase),
    Lp.coeFn_zero ℝ 2 (volume : Measure Phase)] with z hz h₁ h₂
  rw [hz,h₁,h₂,Pi.zero_apply,zero_mul]

/-- The source bound supplied to WZ is over an open interval. -/
theorem small_le (hη : 0 < η) (hC : η⁻¹ ≤ C) (hB : 0 ≤ B)
    (hs : ∀ s ∈ Ioo 0 t, exp (-ν*(t-s)) * ‖N s‖ ≤ B) :
    (Memory.weight ν t 0 * ‖x‖ + LinearSource.past ν t N) / η ≤
      C * (exp (-ν*t) * ‖x‖ + B) := by
  have hp : LinearSource.past ν t N ≤ B := by
    apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | ⟨s,hs',rfl⟩)
    · exact hB
    · exact hs s hs'
  rw [Memory.weight,sub_zero,div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp) (inv_nonneg.mpr hη.le)).trans
    (mul_le_mul_of_nonneg_right hC (add_nonneg
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hB))


/-- In the decomposition of any solution, the correction is the solution
of the full problem with zero datum and the compact source. Thus agreement
on velocity cutoffs suffices to compute that correction in Y. -/
theorem Agreement.wz (YF : Agreement q m F) (H : Setup q m V η)
    (hν : 0 ≤ ν) (hr : ∀ v, ν ≤ η * nu m v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T k}, 0 ≤ T →
      WZLaw q m F k ν C T (Equation q m univ T k) := by
  obtain ⟨D₀,hD,hcore⟩ := H.core_X
  obtain ⟨j,hj⟩ := exists_nat_ge V
  obtain ⟨_,_,⟨ctrl⟩,_⟩ := H.both
  refine ⟨max η⁻¹ D₀,le_max_of_le_right hD,?_⟩
  intro T k ht x N g e
  obtain ⟨n,_,_,_,hn,_⟩ := e.2
  let f := LinearSource.solve q m k (tailSet V) x n
  obtain ⟨_,_,hw,_,hs,_,W,hW,hsmall⟩ := H.lemma22 e.1 x hn
  obtain ⟨_,hf⟩ := hw.1
  obtain ⟨X,b,hX⟩ := core_source H hf hj
  obtain ⟨Z,hZ,_⟩ := H.transport ht e.1 0 hX
  have hcut : Equation q m univ T k (cut 0 j) (fun s => cut (X s) j) Z := by
    rw [zero_cut]
    exact hZ
  obtain ⟨a,p,y,ha,hp,hy,hY⟩ := YF.cutoff j ht hcut
  rw [zero_cut] at ha
  have hcorr (t : ℝ) (h : t ∈ Icc 0 T) : g t - W t = Z t := by
    apply SlowGas.density_ext q
    filter_upwards [hs t h,e.rep ctrl hn t h,hW t h,hZ.rep ctrl hX t h,
      Model.density_sub q (g t) (W t)] with z hsum hg hw' hz hsub
    rw [hsub,← hg,hsum,Pi.add_apply,hw',hz,add_sub_cancel_left]
  refine ⟨⟨W,p,?_,?_,fun t h => (hY t h).1,?_⟩⟩
  · intro s h B hB hN
    exact (hsmall ν hν hr s h).trans (small_le H.pos (le_max_left _ _) hB hN)
  · intro s h
    apply core_X_bound (hp s h) (hX.rep s h)
    filter_upwards [hcore hf.meas hW s h] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro t h
    have he := (hY t h).2
    rw [zero_state ha,map_zero,smul_zero,zero_add] at he
    rw [hcorr t h,← he]
    exact hy t h

/-- Choose a single constant before the window, damping, data and source.
The inputs are the two velocity bounds packaged by Setup, identification
of the Y flow and fast spectral decay in X. No forced estimate is an input. -/
theorem ofDecay [CompleteSpace E] (D : SplitProjection.Split q m F)
    (H : Setup q m V η) (YF : Agreement q m F)
    (hν : 0 ≤ ν) (hr : ∀ v, ν ≤ η * nu m v)
    {β K : ℝ} (hgap : ν < β) (hK : 0 ≤ K) (hd : D.toLift.Decay β K) :
    ∃ C : ℝ, 0 ≤ C ∧ Estimates D ν C := by
  obtain ⟨W,hW,hw⟩ := YF.wz H hν hr
  obtain ⟨L,hL,hX⟩ := x_embedding (q := q) (by linarith [H.R.exponent]) m
  have hgap' := sub_pos.mpr hgap
  refine ⟨(‖D.fast‖ + L*K*W)*W*(1 + 1/(β-ν)),by positivity,?_,?_⟩
  · intro k T x N g ht e hx hn t h
    obtain ⟨c⟩ := YF.cutoffs H ht e
    obtain ⟨_,_,_,_,hp,_⟩ := e.2
    exact D.vanishes (e.1.integrable ht) hp.bd c hx hn h
  · intro k T x N g ht e _ t h
    obtain ⟨w⟩ := hw ht e
    obtain ⟨_,_,_,_,hp,_⟩ := e.2
    obtain ⟨hb,hs⟩ := budget_spec (N := N) (t := t) hν hp.nn
      (fun s hst => hp.bd s ⟨hst.1,hst.2.trans h.2⟩)
    exact w.fast_bound D hW hK hL hX hd hgap h e.1.nn hb hs

end ExactFluid.FastSolver
end
