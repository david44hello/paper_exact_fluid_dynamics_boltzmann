-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.TailLift
public import ExactFluid.Semigroup
public import ExactFluid.MildEigen

@[expose] public section

noncomputable section
namespace ExactFluid.PolyFlow

/-! # Remark 4.2. Invariant spaces of the polynomially decaying mild flow

In conjugated unit coordinates the unknown is a measurable function modulo
a.e. equality. Each time is allowed its own exceptional set of velocities.
The finite-dimensional space only needs an injective linear map into these
classes. We derive continuity on it directly from the mild equation.

The local time integrability of the Duhamel term suffices. No further
uniform-in-time polynomial bound is needed in the exclusion argument.
Use `polynomial_no_invariant` for a flow already acting on the subspace,
or `polynomial_no_invariant_subspace` for an ambient linear flow.
-/

open MeasureTheory Set Filter Topology
open ExactFluid.HighFrequency

def damping (k : ℝ) (v : Velocity) : ℂ :=
  ↑(UnitGas.ν ‖v‖) + ↑(k * v 0) * Complex.I

def collision (K : Velocity → Velocity → ℂ) (u : State) (v : Velocity) : ℂ :=
  ∫ w, K v w * u w

/-- For each fixed nonnegative time the integral exists and the mild identity
holds at almost every velocity. No common exceptional set in time is required. -/
def IsMild (K : Velocity → Velocity → ℂ) (k : ℝ) (u : State) (g : ℝ → State) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ᵐ v : Velocity,
    IntervalIntegrable (fun s : ℝ =>
      Complex.exp (-damping k v * (t - s)) * collision K (g s) v) volume 0 t ∧
    g t v = duhamel (damping k v) (u v) (fun s => collision K (g s) v) t

/-- Use a common terminal time to factor the damping out of the variable primitive. -/
theorem continuousOn_duhamel (β u : ℂ) (f : ℝ → ℂ) {T : ℝ} (hT : 0 ≤ T)
    (hint : IntervalIntegrable (fun s : ℝ => Complex.exp (-β * (T - s)) * f s) volume 0 T) :
    ContinuousOn (duhamel β u f) (Icc 0 T) := by
  have hp := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le hT] at hp
  have h₁ : Continuous (fun t : ℝ => Complex.exp (-β * t) * u) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => Complex.exp (-β * (t - T))) := by fun_prop
  apply (h₁.continuousOn.add (h₂.continuousOn.mul hp)).congr
  intro t _
  simp only [duhamel, Pi.add_apply, Pi.mul_apply, ← intervalIntegral.integral_const_mul]
  apply congrArg (fun a : ℂ => Complex.exp (-β * t) * u + a)
  apply intervalIntegral.integral_congr
  intro s _
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

section Representatives

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- Pick representatives just once on a basis, then extend pointwise by linearity. -/
def evaluation (j : E →ₗ[ℂ] State) (v : Velocity) : E →ₗ[ℂ] ℂ :=
  (Module.finBasis ℂ E).constr ℂ (fun i => j (Module.finBasis ℂ E i) v)

theorem evaluation_ae (j : E →ₗ[ℂ] State) (x : E) :
    ∀ᵐ v : Velocity, evaluation j v x = j x v := by
  let b := Module.finBasis ℂ E
  let f := fun i => b.equivFun x i • j (b i)
  have hsum : ∑ i, f i = j x := by
    simpa only [map_sum, map_smul, f] using congrArg j (b.sum_equivFun x)
  have h := AEEqFun.coeFn_fun_finsetSum Finset.univ f
  rw [hsum] at h
  filter_upwards [h, ae_all_iff.mpr (fun i =>
    AEEqFun.coeFn_smul (b.equivFun x i) (j (b i)))] with v hv hsmul
  rw [hv]
  change b.constr ℂ (fun i => j (b i) v) x = ∑ i, f i v
  rw [Module.Basis.constr_apply_fintype]
  exact Finset.sum_congr rfl fun i _ => (hsmul i).symm

/-- Removing any null set preserves separation. -/
theorem evaluation_separates {j : E →ₗ[ℂ] State} (hj : Function.Injective j)
    {p : Velocity → Prop} (hp : ∀ᵐ v, p v) (x : E)
    (hx : ∀ v : Subtype p, evaluation j v x = 0) : x = 0 := by
  apply hj
  rw [map_zero]
  apply AEEqFun.ext
  filter_upwards [hp, evaluation_ae j x, AEEqFun.coeFn_zero (μ := volume) (β := ℂ)]
    with v hv he hz
  exact he.symm.trans ((hx ⟨v, hv⟩).trans hz.symm)

end Representatives

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The conull set of evaluations used here may depend on the entire sequence. -/
theorem tendsto_of_ae_evaluation {j : E →ₗ[ℂ] State} (hj : Function.Injective j)
    {y : ℕ → E} {x : E}
    (h : ∀ᵐ v : Velocity, Tendsto (fun n => evaluation j v (y n)) atTop
      (𝓝 (evaluation j v x))) : Tendsto y atTop (𝓝 x) := by
  let good := fun v : Velocity =>
    Tendsto (fun n => evaluation j v (y n)) atTop (𝓝 (evaluation j v x))
  let φ : Subtype good → E →ₗ[ℂ] ℂ := fun v => evaluation j v
  have hker : LinearMap.ker (LinearMap.pi φ) = ⊥ := by
    exact LinearMap.ker_eq_bot'.mpr fun w hw =>
      evaluation_separates hj h w (fun v => congrFun hw v)
  apply (LinearMap.isClosedEmbedding_of_injective hker).tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr fun v => v.property

/-- A single mild orbit in a finite-dimensional space is continuous up to time zero.
Intersect the good sets for the sequence, its limit and one later terminal time. -/
theorem continuousOn_orbit {K : Velocity → Velocity → ℂ} {k : ℝ}
    {j : E →ₗ[ℂ] State} (hj : Function.Injective j) {u : State} {g : ℝ → E}
    (hm : IsMild K k u (fun t => j (g t))) : ContinuousOn g (Ici 0) := by
  let rhs := fun v : Velocity =>
    duhamel (damping k v) (u v) (fun s => collision K (j (g s)) v)
  have hpoint (r : Ici (0 : ℝ)) :
      ∀ᵐ v : Velocity, evaluation j v (g r) = rhs v r := by
    filter_upwards [evaluation_ae j (g r), hm r r.property] with v he hmild
    exact he.trans hmild.2
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_seq_tendsto.mpr
  intro seq hseq
  apply tendsto_of_ae_evaluation hj
  have ht : (0 : ℝ) ≤ t := t.property
  have hT : (t : ℝ) < t + 1 := by simp
  have hlim : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (continuous_subtypeVal.tendsto t).comp hseq
  have hsub : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝[Icc 0 (t + 1 : ℝ)] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds hT)] with n hn
    exact ⟨(seq n).property, le_of_lt hn⟩
  filter_upwards [ae_all_iff.mpr (fun n => hpoint (seq n)), hpoint t,
    hm _ (ht.trans hT.le)] with v hn ht' hint
  change Tendsto (fun n => evaluation j v (g (seq n))) atTop (𝓝 (evaluation j v (g t)))
  simp_rw [hn, ht']
  have hc : ContinuousOn (rhs v) (Icc 0 (t + 1 : ℝ)) :=
    continuousOn_duhamel _ _ _ (ht.trans hT.le) hint.1
  exact (hc _ ⟨ht, hT.le⟩).tendsto.comp hsub

end Continuity

section Exponential

variable {K : Velocity → Velocity → ℂ} {k : ℝ} {u : State} {g : ℝ → State}

theorem IsMild.initial (hm : IsMild K k u g) : g 0 = u := by
  apply AEEqFun.ext
  filter_upwards [hm 0 le_rfl] with v hv
  simpa [duhamel] using hv.2

/-- The values assigned at negative times do not affect the equation. -/
theorem IsMild.congr {g' : ℝ → State} (hm : IsMild K k u g)
    (he : ∀ s : ℝ, 0 ≤ s → g s = g' s) : IsMild K k u g' := by
  intro t ht
  filter_upwards [hm t ht] with v hv
  constructor
  · apply hv.1.congr
    intro s hs
    rw [uIoc_of_le ht] at hs
    simp only [he s hs.1.le]
  · rw [← he t ht, hv.2]
    unfold duhamel
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only [he s hs.1]

/-- A finite-dimensional invariant family has an exponential orbit. The algebraic
semigroup law and the mild equation suffice, with no topological data on E. -/
theorem exists_exp_eigenvector {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] {j : E →ₗ[ℂ] State}
    (hj : Function.Injective j) {S : ℝ → Module.End ℂ E}
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x))
    (hm : ∀ x, IsMild K k (j x) (fun t => j (S t x))) :
    ∃ (z : ℂ) (x : E), x ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → S t x = Complex.exp (z * t) • x := by
  let e := (Module.finBasis ℂ E).equivFun
  let := NormedAddCommGroup.induced E _ e e.injective
  let := NormedSpace.induced ℂ E _ e
  refine Semigroup.exists_exp_eigenvector_of_separating
    (fun x => hj (hm x).initial) hadd (evaluation j) ?_ ?_
  · intro x hx
    exact evaluation_separates hj (p := fun _ => True) (ae_of_all _ (fun _ => trivial))
      x (fun v => hx v)
  · intro x v
    exact (evaluation j v).continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_orbit hj (hm x))

/-- The collision integral ignores velocity null sets. This identity holds at
every output velocity, even if the input representatives depend on time. -/
theorem collision_smul (K : Velocity → Velocity → ℂ) (a : ℂ) (u : State) (v : Velocity) :
    collision K (a • u) v = a * collision K u v := by
  unfold collision
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [AEEqFun.coeFn_smul a u] with w hw
  rw [hw, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Continuity of both scalar sides extends the equality at nonnegative rational
times. Projecting the entire rational line to the half-line includes zero. -/
theorem eigen_of_rat (β z u w : ℂ)
    (hr : ∀ r : ℚ, 0 ≤ (r : ℝ) → Complex.exp (z * (r : ℝ)) * u =
      duhamel β u (fun s => Complex.exp (z * s) * w) r) :
    (z + β) * u = w := by
  let lhs := fun t : ℝ => Complex.exp (z * t) * u
  let rhs := duhamel β u (fun s => Complex.exp (z * s) * w)
  have hl : Continuous lhs := by unfold lhs; fun_prop
  have hd : Continuous rhs := by
    unfold rhs duhamel
    fun_prop
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have he : lhs ∘ (fun t => max t 0) = rhs ∘ (fun t => max t 0) := by
    apply Rat.denseRange_cast.equalizer (hl.comp hmax) (hd.comp hmax)
    funext r
    change lhs (max (r : ℝ) 0) = rhs (max (r : ℝ) 0)
    rcases le_total 0 (r : ℝ) with h | h
    · rw [max_eq_left h]
      exact hr r h
    · rw [max_eq_right h]
      simp [lhs, rhs, duhamel]
  apply MildEigen.eigen
  intro t ht
  change lhs t = rhs t
  simpa only [Function.comp_apply, max_eq_left ht] using congrFun he t

/-- Exponential behavior is an identity of classes at each time. Extract the
scalar mild equation first at rational times to avoid an uncountable intersection. -/
theorem IsMild.modeEquation (hm : IsMild K k u g) {z : ℂ}
    (hexp : ∀ t : ℝ, 0 ≤ t → g t = Complex.exp (z * t) • u) :
    HighFrequency.modeEquation K (fun v => UnitGas.ν ‖v‖) k z u := by
  have hscalar (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ v : Velocity,
      Complex.exp (z * t) * u v =
        duhamel (damping k v) (u v) (fun s => Complex.exp (z * s) * collision K u v) t := by
    filter_upwards [hm t ht, AEEqFun.coeFn_smul (Complex.exp (z * t)) u] with v hv he
    calc
      _ = g t v := by rw [hexp t ht]; exact he.symm
      _ = _ := by
        rw [hv.2]
        unfold duhamel
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        simp only [hexp s hs.1, collision_smul]
  have hr : ∀ᵐ v : Velocity, ∀ r : ℚ, 0 ≤ (r : ℝ) →
      Complex.exp (z * (r : ℝ)) * u v =
        duhamel (damping k v) (u v) (fun s => Complex.exp (z * s) * collision K u v) r := by
    apply ae_all_iff.mpr
    intro r
    apply ae_all_iff.mpr
    exact hscalar r
  filter_upwards [hr] with v hv
  rw [add_assoc]
  exact eigen_of_rat (damping k v) z (u v) (collision K u v) hv

end Exponential

section Exclusion

/-- Abstract version with the action already restricted to an invariant space.
The threshold in unit coordinates is uniform in the weight, the space and the flow. -/
theorem polynomial_flow_exclusion (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ k ≥ k₀, ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
        (j : E →ₗ[ℂ] State), Function.Injective j → (∀ x, polyClass q (j x)) →
        ∀ S : ℝ → Module.End ℂ E,
          (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) →
          (∀ x, IsMild (gradKernel A B) k (j x) (fun t => j (S t x))) →
          ∀ x : E, x = 0 := by
  obtain ⟨k₀, h₀, hexcl⟩ := polynomial_exclusion A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro k hk q hq rows E _ _ _ j hj hp S hadd hm y
  by_contra hy
  have : Nontrivial E := ⟨y, 0, hy⟩
  obtain ⟨z, x, hx, hexp⟩ := exists_exp_eigenvector hj hadd hm
  have hmode := (hm x).modeEquation (z := z) (fun t ht => by
    rw [hexp t ht, map_smul])
  have hzero := hexcl k hk q hq rows z (j x) (hp x) hmode
  apply hx
  apply hj
  rw [map_zero]
  apply AEEqFun.ext
  filter_upwards [hzero] with v hv
  simpa using hv

/-- Remark 4.2, last paragraph. The endomorphisms of E are the restrictions of
the mild flow. No extension to all measurable functions is needed. -/
theorem polynomial_no_invariant (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ k ≥ k₀, ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ E : Submodule ℂ State, FiniteDimensional ℂ E →
        (∀ x ∈ E, polyClass q x) →
        ∀ S : ℝ → Module.End ℂ E,
          (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) →
          (∀ x : E, IsMild (gradKernel A B) k x (fun t => S t x)) → E = ⊥ := by
  obtain ⟨k₀, h₀, hexcl⟩ := polynomial_flow_exclusion A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro k hk q hq rows E hE hp S hadd hm
  have hzero := hexcl k hk q hq rows E E.subtype Subtype.val_injective
    (fun x => hp x x.property) S hadd hm
  exact eq_bot_iff.mpr fun x hx => congrArg Subtype.val (hzero ⟨x, hx⟩)

/-- Ambient form of Remark 4.2. The ambient space F can itself be a weighted
space of equivalence classes via j. Only the orbits starting in E must obey
the mild equation and the semigroup law. -/
theorem polynomial_no_invariant_subspace (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ k₀ > (0 : ℝ), ∀ k ≥ k₀, ∀ q > (6 : ℝ), TailRows (gradKernel A B) q →
      ∀ (F : Type*) [AddCommGroup F] [Module ℂ F] (j : F →ₗ[ℂ] State),
        Function.Injective j → ∀ (T : ℝ → Module.End ℂ F) (E : Submodule ℂ F),
        FiniteDimensional ℂ E → (∀ x ∈ E, polyClass q (j x)) →
        (∀ t : ℝ, 0 ≤ t → ∀ x ∈ E, T t x ∈ E) →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ E, T (s + t) x = T s (T t x)) →
        (∀ x ∈ E, IsMild (gradKernel A B) k (j x) (fun t => j (T t x))) →
        E = ⊥ := by
  obtain ⟨k₀, h₀, hexcl⟩ := polynomial_flow_exclusion A B hA hB
  refine ⟨k₀, h₀, ?_⟩
  intro k hk q hq rows F _ _ j hj T E hE hp hinv hadd hm
  let S : ℝ → Module.End ℂ E := fun t =>
    (T (max t 0)).restrict (hinv _ (le_max_right t 0))
  have hS (t : ℝ) (ht : 0 ≤ t) (x : E) : (S t x : F) = T t x := by
    simp only [S, LinearMap.coe_restrict_apply, max_eq_left ht]
  have hzero : ∀ x : E, x = 0 := by
    refine hexcl k hk q hq rows E (j.comp E.subtype) (hj.comp Subtype.val_injective)
      (fun x => hp x x.property) S ?_ ?_
    · intro s t hs ht x
      apply Subtype.ext
      rw [hS _ (add_nonneg hs ht), hS s hs, hS t ht, hadd _ _ hs ht x x.property]
    · intro x
      exact (hm x x.property).congr fun t ht => congrArg j (hS t ht x).symm
  exact eq_bot_iff.mpr fun x hx => congrArg Subtype.val (hzero ⟨x, hx⟩)

end Exclusion

end ExactFluid.PolyFlow
end
