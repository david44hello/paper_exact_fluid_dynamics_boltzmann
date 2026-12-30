-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralCore
public import ExactFluid.RieszReductionOperator

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit.RieszReduction
open ExactFluid.Semigroup ExactFluid.Spectrum Set Filter Topology Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : E →L[ℂ] E} {r : ℝ}

/-- Compact approximation to one positive power at a strict rate. -/
def SmallPower (A : E →L[ℂ] E) (r : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ K : E →L[ℂ] E, IsCompactOperator K ∧ ‖A ^ n - K‖ < r ^ n

theorem SmallPower.decomposition (h : SmallPower A r) (hr : 0 ≤ r)
    (riesz : SingleOperatorRiesz E) : Nonempty (Decomposition A r) := by
  obtain ⟨n,hn,hK⟩ := h
  obtain ⟨D⟩ := riesz _ _ hK
  exact decomposition_of_power hn hr D

theorem compact_range {V : Submodule ℂ E} [FiniteDimensional ℂ V]
    (h : ∀ x, A x ∈ V) : IsCompactOperator A := by
  have := FiniteDimensional.proper ℂ V
  exact (isCompactOperator_of_locallyCompactSpace_dom (A.codRestrict V h)).clm_comp V.subtypeL

private theorem compact_pow_sub (h : IsCompactOperator (A - B)) (n : ℕ) :
    IsCompactOperator (A^n - B^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,sub_self]
    exact isCompactOperator_zero
  | succ n ih =>
    rw [pow_succ',pow_succ',show A * A^n - B * B^n =
      A * (A^n - B^n) + (A - B) * B^n by rw [mul_sub,sub_mul]; abel]
    exact (ih.clm_comp A).add (h.comp_clm (B^n))

theorem SmallPower.perturb (h : SmallPower A r) (hc : IsCompactOperator (A - B)) :
    SmallPower B r := by
  obtain ⟨n,hn,K,hK,he⟩ := h
  refine ⟨n,hn,K - (A^n - B^n),hK.sub (compact_pow_sub hc n),?_⟩
  rwa [show B^n - (K - (A^n - B^n)) = A^n - K by abel]

theorem SmallPower.mono (h : SmallPower A r) (hr : 0 ≤ r) {s : ℝ} (hs : r ≤ s) :
    SmallPower A s := by
  obtain ⟨n,hn,K,hK,he⟩ := h
  exact ⟨n,hn,K,hK,he.trans_le (pow_le_pow_left₀ hr hs n)⟩

variable {S : CFlow}

private theorem uniform (law : IsContinuousSemigroup (flow S)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0:ℝ) τ, ‖S s‖ ≤ M := by
  have hb (x : Space) : ∃ C, ∀ s : Icc (0:ℝ) τ, ‖S s x‖ ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((law.continuous x).mono (Icc_subset_Ici_self : Icc (0:ℝ) τ ⊆ Ici 0))
    exact ⟨C,fun s => hC s s.property⟩
  obtain ⟨M,hM⟩ := banach_steinhaus (g := fun s : Icc (0:ℝ) τ => S s) hb
  exact ⟨M,(norm_nonneg _).trans (hM ⟨0,le_rfl,hτ.le⟩),fun s hs => hM ⟨s,hs⟩⟩

private theorem at_multiple (law : IsContinuousSemigroup (flow S)) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) : S t ^ n = S (n * t) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact ContinuousLinearMap.ext fun x => (law.zero x).symm
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
    exact ContinuousLinearMap.ext fun x => (law.add _ _ (by positivity) ht x).symm

/-- Apply the given compact approximation repeatedly. The remaining flight
to the next multiple of τ is bounded by Banach-Steinhaus. Strictness absorbs its
norm, so the closed exterior at the original rate is still available. -/
theorem smallPower_at (law : IsContinuousSemigroup (flow S)) {τ bar : ℝ}
    (hτ : 0 < τ) (hb : 0 ≤ bar)
    (h : ∃ t > (0:ℝ), ∃ K : Space →L[ℂ] Space, IsCompactOperator K ∧
      ‖S t - K‖ < exp (-bar*t)) : SmallPower (S τ) (exp (-bar*τ)) := by
  obtain ⟨t,ht,K,hK,hlt⟩ := h
  obtain ⟨M,hM,hS⟩ := uniform law hτ
  let R := S t - K
  let d := ‖R‖ / exp (-bar*t)
  have hd : d < 1 := (div_lt_one (exp_pos _)).mpr hlt
  have hd₀ : 0 ≤ d := div_nonneg (norm_nonneg _) (exp_pos _).le
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hd₀ hd).const_mul M
  rw [mul_zero] at htend
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (htend.eventually (gt_mem_nhds (exp_pos (-bar*τ))))).exists
  let m := ⌈(n:ℝ)*t / τ⌉₊
  let s : ℝ := m*τ - n*t
  have hm : (n:ℝ)*t ≤ m*τ := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have hm' : (m:ℝ)*τ < n*t + τ := by
    have hu : (m:ℝ) < n*t / τ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hv := mul_lt_mul_of_pos_right hu hτ
    rwa [add_mul,div_mul_cancel₀ _ hτ.ne',one_mul] at hv
  have hs : s ∈ Icc (0:ℝ) τ := ⟨sub_nonneg.mpr hm,by unfold s; linarith⟩
  have hfac : (S τ)^m = S s * S t ^ n := by
    rw [at_multiple law hτ.le,at_multiple law ht.le]
    apply ContinuousLinearMap.ext
    intro x
    have hh : S (s + n*t) x = S s (S (n*t) x) := law.add _ _ hs.1 (by positivity) x
    rwa [show s + n*t = m*τ by unfold s; ring] at hh
  have hc : IsCompactOperator (S t - R) := by
    unfold R
    rwa [sub_sub_cancel]
  refine ⟨m,Nat.ceil_pos.mpr (by positivity),S s * (S t ^ n - R ^ n),
    (compact_pow_sub hc n).clm_comp (S s),?_⟩
  rw [hfac,← mul_sub,sub_sub_cancel]
  calc
    _ ≤ ‖S s‖ * ‖R ^ n‖ := norm_mul_le _ _
    _ ≤ M * ‖R‖^n := mul_le_mul (hS _ hs) (norm_pow_le' R hn) (norm_nonneg _) hM
    _ = M * d^n * exp (-bar*(n*t)) := by
      rw [show -bar*((n:ℝ)*t) = n*(-bar*t) by ring,exp_natCast_mul,mul_assoc,← mul_pow]
      unfold d
      rw [div_mul_cancel₀ _ (exp_pos _).ne']
    _ < exp (-bar*τ) * exp (-bar*(n*t)) := mul_lt_mul_of_pos_right he (exp_pos _)
    _ ≤ exp (-bar*τ)^m := by
      rw [← exp_add,← exp_natCast_mul,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hm'.le hb]

end ExactFluid.SpectralSplit.RieszReduction
end
