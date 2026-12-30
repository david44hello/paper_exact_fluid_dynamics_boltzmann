-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SpectralDuhamel

@[expose] public section
noncomputable section
namespace ExactFluid.SpectralSplit

/-!
# Homogeneous spectral splitting for Lemma 2.3

Use `lemma23_real` for `Spectrum.linearFlow`, or `spectral_split` when the
single Duhamel identity on Y is already available. `Raw.Conclusion` includes
the actual time maps, the essential spectral radius estimate in terms of
compact approximants to powers, and the real identification of the modes.
`Estimates` gives the bounds in the Y norm and in the closed X balls.
`Xball_iff` expresses these balls using the Maxwellian weight.

The dependencies follow the proof in reverse order. `SpectralDuhamel` lifts
characteristics to Y. `SpectralFree` constructs free transport.
`SpectralEvolution` proves the local bounds. `SpectralFlights` treats Schur's
test and the torus. `SpectralKinetic` constructs finite rank approximations.
`SpectralCore` contains the abstract two-space argument and `RieszTheorem`,
derived from the bounded-operator theorem in RieszReduction.
-/

open MeasureTheory Set Filter Topology Real ExactFluid.Spectrum
open scoped ENNReal

def IsReal (x : Space) := realPart x = x

def realSlow (S : CFlow) (γ : ℝ) : Submodule ℝ Space :=
  (slowSpace (flow S) γ).restrictScalars ℝ ⊓ LinearMap.ker (realPart - 1).toLinearMap

theorem mem_realSlow {S : CFlow} {γ : ℝ} {x : Space} :
    x ∈ realSlow S γ ↔ x ∈ slowSpace (flow S) γ ∧ IsReal x := by
  change (_ ∧ realPart x - x = 0) ↔ _
  rw [sub_eq_zero]
  rfl

theorem finite_real {S : CFlow} {γ : ℝ} (Q : Splitting S γ) :
    FiniteDimensional ℝ (realSlow S γ) := by
  have h := Q.finite
  have h' : FiniteDimensional ℝ (slowSpace (flow S) γ) :=
    FiniteDimensional.trans ℝ ℂ _
  let i : realSlow S γ →ₗ[ℝ] slowSpace (flow S) γ :=
    { toFun := fun x => ⟨x, (mem_realSlow.mp x.property).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective i fun _ _ hxy =>
    Subtype.ext (congrArg (fun x : slowSpace (flow S) γ => (x : Space)) hxy)

private theorem zero_of_gap {a b C : ℝ} {x : Space} (hab : a < b)
    (h : ∀ t ≥ 0, ‖x‖ ≤ C*exp (a*t)*exp (-b*t)) : x = 0 := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 _ (sub_pos.mpr hab)).const_mul C
  simp only [rpow_zero,one_mul,mul_zero] at hl
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [mul_assoc,← Real.exp_add,show a*t + -b*t = -(b-a)*t by ring] using h t ht

namespace Estimates
variable {P : Evolution Space} {a b γ : ℝ} {Q : Splitting P.S γ}
variable (h : Estimates P Q a b) (hab : a < b)
variable (A : Space →L[ℝ] Space) (hA : ∀ t ≥ 0, ∀ x, A (P.S t x) = P.S t (A x))

include h hA hab in
theorem preserve_slow {x : Space} (hx : x ∈ slowSpace (flow P.S) γ) :
    A x ∈ slowSpace (flow P.S) γ := by
  obtain ⟨D,hD,hd⟩ := h.backward
  obtain ⟨H,hH,hf⟩ := h.forward
  have hz : A x - Q.proj (A x) = 0 := by
    apply zero_of_gap (C:=H*‖1-Q.proj‖*‖A‖*D*‖x‖) hab
    intro t ht
    let y := Q.backward t x
    have hy : P.S t y = x := (Q.backward_spec P.law ht hx).2.1
    have he : P.S t (A y - Q.proj (A y)) = A x - Q.proj (A x) := by
      rw [map_sub,← Q.comm t ht,← hA t ht,hy]
    rw [← he]
    apply (hf t ht _ (by rw [map_sub,Q.fix _ (Q.mem _),sub_self])).trans
    have h₁ : ‖A y - Q.proj (A y)‖ ≤ ‖1-Q.proj‖*‖A y‖ := (1-Q.proj).le_opNorm _
    calc
      _ ≤ H * exp (-b*t) * (‖1-Q.proj‖ * (‖A‖ * (D*exp (a*t)*‖x‖))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply h₁.trans
        exact mul_le_mul_of_nonneg_left ((A.le_opNorm y).trans
          (mul_le_mul_of_nonneg_left (hd t ht x) (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  exact (sub_eq_zero.mp hz).symm ▸ Q.mem (A x)

include h hA hab in
theorem preserve_fast {x : Space} (hx : Q.proj x = 0) : Q.proj (A x) = 0 := by
  obtain ⟨D,hD,hd⟩ := h.backward
  obtain ⟨H,hH,hf⟩ := h.forward
  apply zero_of_gap (C:=D*‖Q.proj‖*‖A‖*H*‖x‖) hab
  intro t ht
  have he : Q.backward t (Q.proj (A (P.S t x))) = Q.proj (A x) := by
    rw [hA t ht,Q.comm t ht]
    exact (Q.backward_spec P.law ht (Q.mem _)).2.2
  rw [← he]
  apply (hd t ht _).trans
  calc
    _ ≤ D*exp (a*t)*(‖Q.proj‖*(‖A‖*(H*exp (-b*t)*‖x‖))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (Q.proj.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hf t ht x hx) (norm_nonneg _))
    _ = _ := by ring

include h hA hab in
theorem commute (x : Space) : Q.proj (A x) = A (Q.proj x) := by
  have hz := h.preserve_fast hab A hA (x:=x - Q.proj x)
    (by rw [map_sub,Q.fix _ (Q.mem _),sub_self])
  rw [map_sub,map_sub,Q.fix _ (h.preserve_slow hab A hA (Q.mem x))] at hz
  exact sub_eq_zero.mp hz

end Estimates

def physical (m : Maxwell) (x : Space) : State := fun z => (actual m x z).re

theorem actual_add (m : Maxwell) (x y : Space) :
    actual m (x+y) =ᵐ[volume] actual m x + actual m y := by
  filter_upwards [Lp.coeFn_add x y] with z hz
  simp only [actual,hz,Pi.add_apply,mul_add]

theorem actual_scale (m : Maxwell) (c : ℂ) (x : Space) :
    actual m (c • x) =ᵐ[volume] c • actual m x := by
  filter_upwards [Lp.coeFn_smul c x] with z hz
  simp only [actual,hz,Pi.smul_apply,smul_eq_mul]
  ring

theorem physical_add (m : Maxwell) (x y : Space) :
    physical m (x+y) =ᵐ[volume] physical m x + physical m y := by
  filter_upwards [actual_add m x y] with z hz
  simp [physical,hz]

theorem physical_scale (m : Maxwell) (c : ℝ) (x : Space) :
    physical m (c • x) =ᵐ[volume] c • physical m x := by
  filter_upwards [Lp.coeFn_smul c x] with z hz
  simp [physical,actual,hz]
  ring

theorem physical_zero (m : Maxwell) : physical m 0 =ᵐ[volume] 0 := by
  filter_upwards with z
  simp [physical,actual]

theorem actual_span (m : Maxwell) {T : Flow} {γ : ℝ} {x : Space}
    (hx : x ∈ slowSpace T γ) :
    ∀ p : ℂ →L[ℝ] ℝ, ∃ f ∈ Submodule.span ℝ (slowGenerators m T γ),
      (fun z => p (actual m x z)) =ᵐ[volume] f := by
  unfold slowSpace at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,n,hn⟩ := hx
    exact fun p => ⟨_,Submodule.subset_span ⟨w,hw,n,x,hn,p,rfl⟩,EventuallyEq.rfl⟩
  | zero =>
    intro p
    refine ⟨0,Submodule.zero_mem _,?_⟩
    filter_upwards with z
    simp [actual]
  | add x y _ _ ix iy =>
    intro p
    obtain ⟨f,hf,he⟩ := ix p
    obtain ⟨g,hg,he'⟩ := iy p
    refine ⟨f+g,Submodule.add_mem _ hf hg,?_⟩
    filter_upwards [actual_add m x y,he,he'] with z hz hf' hg'
    simp only [hz,Pi.add_apply,map_add,hf',hg']
  | smul c x _ ix =>
    intro p
    obtain ⟨f,hf,he⟩ := ix (p.comp (c • ContinuousLinearMap.id ℝ ℂ))
    refine ⟨f,hf,?_⟩
    filter_upwards [actual_scale m c x,he] with z hz he'
    rw [hz]
    exact he'

theorem realPart_isReal (x : Space) : IsReal (realPart x) := by
  apply Lp.ext
  filter_upwards [realPart_ae (realPart x), realPart_ae x] with z hz hz'
  simp only [hz,hz',Complex.ofReal_re]

theorem physical_part (m : Maxwell) (x : Space) :
    physical m (realPart x) =ᵐ[volume] physical m x := by
  filter_upwards [realPart_ae x] with z hz
  simp [physical,actual,hz]

theorem functional (p : ℂ →L[ℝ] ℝ) :
    ∃ c : ℂ, ∀ z : ℂ, p z = (c*z).re := by
  refine ⟨⟨p 1,-p Complex.I⟩,?_⟩
  intro z
  have he : z.re • (1:ℂ) + z.im • Complex.I = z := by apply Complex.ext <;> simp
  have h := congrArg p he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [← h, Complex.mul_re]
  dsimp
  ring

theorem span_real (m : Maxwell) {S : CFlow} {γ : ℝ}
    (hp : ∀ x ∈ slowSpace (flow S) γ, realPart x ∈ slowSpace (flow S) γ)
    {f : State} (hf : f ∈ Submodule.span ℝ (slowGenerators m (flow S) γ)) :
    ∃ x ∈ realSlow S γ, physical m x =ᵐ[volume] f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,hw,n,y,hy,p,rfl⟩ := hf
    obtain ⟨c,hc⟩ := functional p
    have hym : y ∈ slowSpace (flow S) γ := Submodule.subset_span ⟨w,hw,n,hy⟩
    refine ⟨realPart (c • y),mem_realSlow.mpr
      ⟨hp _ (Submodule.smul_mem _ c hym),realPart_isReal _⟩,(physical_part m _).trans ?_⟩
    filter_upwards [actual_scale m c y] with z hz
    rw [physical,hz,hc]
    rfl
  | zero => exact ⟨0,Submodule.zero_mem _,physical_zero m⟩
  | add f g _ _ ih ih' =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,he'⟩ := ih'
    exact ⟨x+y,Submodule.add_mem _ hx hy,(physical_add m x y).trans (he.add he')⟩
  | smul c f _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    refine ⟨c • x,Submodule.smul_mem _ c hx,(physical_scale m c x).trans ?_⟩
    filter_upwards [he] with z hz
    simp only [Pi.smul_apply,hz]

/-- Conversion of an X vector to the exact polynomial gas space. -/
theorem gas_vector (m : Maxwell) {q : ℝ} (hq : 0 ≤ q) {x : Space} {R : ℝ}
    (hR : 0 ≤ R) (hx : x ∈ kineticX.ball R) :
    ∃ g : Gas, density q g =ᵐ[volume] physical m x := by
  let f : State := fun z => physical m x z * bracket z.2 ^ q
  obtain ⟨D,_,hD⟩ := MemoryPDE.maxwell_weighted m (q:=q+q) (by linarith)
  have hf : MemLp f ∞ volume := by
    refine memLp_top_of_bound ?_ (√(|D|+1) * R) ?_
    · have hm : Measurable (fun z : Phase => √(m.value z.2)) := by
        unfold Maxwell.value; fun_prop
      have hw : Measurable (fun z : Phase => bracket z.2 ^ q) := by
        unfold bracket; fun_prop
      have hx' := Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x)
      have he : f = fun z : Phase => √(m.value z.2) * (x z).re * bracket z.2 ^ q := by
        funext z
        simp [f,physical,actual]
      rw [he]
      exact (hm.aestronglyMeasurable.mul hx').mul hw.aestronglyMeasurable
    · have hh := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Box))
        (ν := (volume : Measure Velocity))).ae hD
      filter_upwards [hh,show ∀ᵐ z, ‖x z‖ ≤ R*weight z from hx] with z hz hx'
      change |m.value z.2| * (bracket z.2 ^ (q+q)) ≤ D at hz
      have hp := Real.rpow_pos_of_pos (bracket_pos z.2) q
      have hm := Real.sqrt_pos.mpr (m.value_pos z.2)
      have h₁ : √(m.value z.2) * (bracket z.2 ^ q) ≤ √(|D|+1) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow,Real.sq_sqrt (m.value_pos _).le,sq (bracket _ ^ q)]
        rw [abs_of_pos (m.value_pos _), Real.rpow_add (bracket_pos _)] at hz
        linarith [le_abs_self D]
      have h₂ : |(x z).re| ≤ R := by
        apply (Complex.abs_re_le_norm _).trans
        apply hx'.trans
        exact mul_le_of_le_one_right hR (div_le_one_of_le₀
          (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
      simp only [f,physical,actual,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Real.norm_eq_abs,abs_mul,
        abs_of_pos hp, abs_of_pos hm]
      rw [mul_right_comm]
      exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hf.toLp f,?_⟩
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [density,hz]
  exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne'

private theorem density_inj {q : ℝ} {g h : Gas} (he : density q g =ᵐ[volume] density q h) :
    g = h := by
  apply Lp.ext
  filter_upwards [he] with z hz
  exact (div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp hz

private theorem physical_inj {m : Maxwell} {x y : Space} (hx : IsReal x) (hy : IsReal y)
    (he : physical m x =ᵐ[volume] physical m y) : x = y := by
  apply Lp.ext
  filter_upwards [he,realPart_ae x,realPart_ae y] with z hz h₁ h₂
  simp only [physical,actual,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hz
  rw [show realPart x = x from hx] at h₁
  rw [show realPart y = y from hy] at h₂
  exact h₁.trans ((congrArg Complex.ofReal
    (mul_left_cancel₀ (Real.sqrt_pos.mpr (m.value_pos _)).ne' hz)).trans h₂.symm)

/-- Identify the real part of the Riesz range, including all generalized
eigenvectors, with the space used by the graph construction. -/
theorem representation {P : Evolution Space} (hX : P.X = kineticX)
    {a b γ : ℝ} {Q : Splitting P.S γ} (h : Estimates P Q a b) (hab : a < b)
    (hr : ∀ t ≥ 0, ∀ x, realPart (P.S t x) = P.S t (realPart x))
    (m : Maxwell) {q : ℝ} (hq : 0 ≤ q) :
    ∃ i : realSlow P.S γ →L[ℝ] Gas, Function.Injective i ∧
      (∀ x, density q (i x) =ᵐ[volume] physical m x) ∧ representsSpace m (flow P.S) q γ i := by
  have hfin := finite_real Q
  obtain ⟨A,hA,hreg⟩ := h.regular
  rw [hX] at hreg
  have hv (x : realSlow P.S γ) : ∃ g : Gas, density q g =ᵐ[volume] physical m x :=
    gas_vector m hq (by positivity) (hreg x (mem_realSlow.mp x.property).1)
  choose i hi using hv
  let L : realSlow P.S γ →ₗ[ℝ] Gas := {
    toFun := i
    map_add' := by
      intro x y
      apply density_inj (q:=q)
      apply (hi (x+y)).trans
      apply (physical_add m x y).trans
      filter_upwards [hi x,hi y,Lp.coeFn_add (i x) (i y)] with z hx hy hz
      simp only [Pi.add_apply,← hx,← hy,density,hz,add_div]
    map_smul' := by
      intro c x
      apply density_inj (q:=q)
      apply (hi (c • x)).trans
      apply (physical_scale m c x).trans
      filter_upwards [hi x,Lp.coeFn_smul c (i x)] with z hx hz
      simp only [RingHom.id_apply,Pi.smul_apply,← hx,density,hz,smul_eq_mul,mul_div_assoc] }
  refine ⟨L.toContinuousLinearMap,?_,hi,?_,?_⟩
  · intro x y he
    change i x = i y at he
    apply Subtype.ext
    apply physical_inj (m:=m) (mem_realSlow.mp x.property).2 (mem_realSlow.mp y.property).2
    exact (hi x).symm.trans (he.symm ▸ hi y)
  · intro x
    obtain ⟨f,hf,he⟩ := actual_span m (mem_realSlow.mp x.property).1 Complex.reCLM
    exact ⟨f,hf,(hi x).trans he⟩
  · intro f hf
    obtain ⟨x,hx,he⟩ := span_real m (fun _ hx => h.preserve_slow hab realPart hr hx) hf
    exact ⟨⟨x,hx⟩,(hi ⟨x,hx⟩).trans he⟩

/-- Real form of the splitting including the physical identification of E.
The condition on realPart expresses that S is the complexification of a
real evolution. Invariance of the two subspaces under realPart follows from
the strict gap and the estimates proved above. -/
structure RealEstimates (P : Evolution Space) {γ : ℝ} (Q : Splitting P.S γ)
    (m : Maxwell) (q a b : ℝ) : Prop extends Estimates P Q a b where
  finite : FiniteDimensional ℝ (realSlow P.S γ)
  real_proj : ∀ x, IsReal x → Q.proj x ∈ realSlow P.S γ
  real_back : ∀ t ≥ 0, ∀ x ∈ realSlow P.S γ, Q.backward t x ∈ realSlow P.S γ
  identification : ∃ i : realSlow P.S γ →L[ℝ] Gas, Function.Injective i ∧
    (∀ x, density q (i x) =ᵐ[volume] physical m x) ∧ representsSpace m (flow P.S) q γ i

theorem real_estimates {P : Evolution Space} (hX : P.X = kineticX)
    {a b γ : ℝ} {Q : Splitting P.S γ} (h : Estimates P Q a b) (hab : a < b)
    (hr : ∀ t ≥ 0, ∀ x, realPart (P.S t x) = P.S t (realPart x))
    (m : Maxwell) {q : ℝ} (hq : 0 ≤ q) : RealEstimates P Q m q a b := by
  refine ⟨h,finite_real Q,?_,?_,representation hX h hab hr m hq⟩
  · intro x hx
    refine mem_realSlow.mpr ⟨Q.mem _,?_⟩
    unfold IsReal at *
    rw [← h.commute hab realPart hr,hx]
  · intro t ht x hx
    obtain ⟨hmem,hreal⟩ := mem_realSlow.mp hx
    obtain ⟨hy,he,_⟩ := Q.backward_spec P.law ht hmem
    refine mem_realSlow.mpr ⟨hy,?_⟩
    have h₁ := (Q.backward_spec P.law ht (h.preserve_slow hab realPart hr hy)).2.2
    rw [← hr t ht,he,show realPart x = x from hreal] at h₁
    exact h₁.symm

/-- Entry point for the homogeneous part of Lemma 2.3. -/
theorem lemma23 (P : Evolution Space) (hX : P.X = kineticX) (hk : P.SmoothingKernels)
    (hr : ∀ t ≥ 0, ∀ x, realPart (P.S t x) = P.S t (realPart x))
    (riesz : RieszTheorem) (m : Maxwell) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < P.ν) (hc : cut (flow P.S) bar γ) :
    (upperSpectrum (flow P.S) bar).Finite ∧
    ∃ (Q : Splitting P.S γ) (a b : ℝ),
      0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧ RealEstimates P Q m q a b := by
  obtain ⟨hf,Q,a,b,ha,hag,hgb,hb,h⟩ := P.kinetic_split hX hk riesz hbar hc
  exact ⟨hf,Q,a,b,ha,hag,hgb,hb,real_estimates hX h (hag.trans hgb) hr m hq⟩

/-- Instantiation for Spectrum.linearFlow. No assumption of a local X
bound on S, of strong continuity on X, or of a prior spectral split. -/
theorem linear_split {m : Maxwell} (P : LinearData m) (hk : Flights.GradCutoffs P.K)
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < P.ν) (hc : cut P.T bar γ) :
    (upperSpectrum P.T bar).Finite ∧
    ∃ (Q : Splitting P.evolution.S γ) (a b : ℝ),
      0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧ RealEstimates P.evolution Q m q a b :=
  lemma23 P.evolution rfl (Flights.smoothing_kernels rfl P.transport hk)
    P.commutes riesz m hq hbar hc

theorem Evolution.nat_power (P : Evolution Space) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    P.S t ^ n = P.S (n*t) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact ContinuousLinearMap.ext fun x => (P.law.zero x).symm
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
    exact ContinuousLinearMap.ext fun x =>
      (P.law.add _ _ (mul_nonneg (Nat.cast_nonneg _) ht) ht x).symm

/-- Essential spectral radius at time t in the compact-approximation form
of the spectral radius formula. Every larger radius eventually bounds
the distance of each power to the compact operators. -/
theorem Evolution.essential_powers (P : Evolution Space) (h : P.Approximation)
    {t r : ℝ} (ht : 0 < t) (hr : exp (-P.ν*t) < r) :
    ∀ᶠ n : ℕ in atTop, ∃ K : Space →L[ℂ] Space, IsCompactOperator K ∧
      ‖P.S t ^ n - K‖ < r^n := by
  have hcont : Continuous (fun b : ℝ => exp (-b*t)) := by fun_prop
  obtain ⟨b,hb,hb'⟩ := (eventually_mem_nhdsWithin.and
    (((hcont.continuousAt.eventually (gt_mem_nhds hr))).filter_mono
      (nhdsWithin_le_nhds (s:=Iio P.ν)))).exists
  have hn : Tendsto (fun n : ℕ => (n:ℝ)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  filter_upwards [hn.eventually (P.essential_growth h hb)] with n hK
  obtain ⟨K,hk,he⟩ := hK
  refine ⟨K,hk,?_⟩
  rw [P.nat_power ht.le]
  apply he.trans_le
  rw [show -b*(↑n*t) = ↑n*(-b*t) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (le_of_lt hb') _

/-- Raw cutoff version. In particular, the unweighted column estimate for
the error and the linear maps associated to the cut kernels are conclusions. -/
theorem split_of_grad {m : Maxwell} (P : LinearData m)
    {k : Velocity → Velocity → ℂ} {C : ℝ} (hK : Flights.Acts P.K k) (hg : Flights.Grad k C)
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < P.ν) (hc : cut P.T bar γ) :
    (upperSpectrum P.T bar).Finite ∧
    ∃ (Q : Splitting P.evolution.S γ) (a b : ℝ),
      0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧ RealEstimates P.evolution Q m q a b :=
  linear_split P (hg.cutoffs hK) riesz hq hbar hc

namespace Raw

/-- Extend by the identity on negative times. Spectrum uses only the right
derivative, so this does not affect eigenvectors or generalized eigenvectors. -/
def normalized (T : Flow) : Flow := fun t => T (max 0 t)

theorem agrees (T : Flow) {t : ℝ} (ht : 0 ≤ t) : normalized T t = T t := by
  simp [normalized,ht]

theorem linear {m : Maxwell} {T : Flow} (h : linearFlow m T) : linearFlow m (normalized T) := by
  constructor
  · constructor
    · simpa [normalized] using h.1.zero
    · intro s t hs ht x
      rw [agrees _ (add_nonneg hs ht),agrees _ hs,agrees _ ht]
      exact h.1.add s t hs ht x
    · intro x
      exact (h.1.continuous x).congr fun t ht => by rw [agrees T ht]
  · intro x p
    obtain ⟨f,hf,he,hi⟩ := h.2 x p
    exact ⟨f,hf,fun t ht => by rw [agrees T ht]; exact he t ht,hi⟩

open ExactFluid.Semigroup

theorem same_generator (T : Flow) : generator (normalized T) = generator T := by
  have he (x y : Space) :
      (∃ hx : x ∈ (generator (normalized T)).domain, generator (normalized T) ⟨x,hx⟩ = y) ↔
      (∃ hx : x ∈ (generator T).domain, generator T ⟨x,hx⟩ = y) := by
    rw [← hasDerivWithinAt_iff_generator,← hasDerivWithinAt_iff_generator]
    constructor <;> intro h <;> apply h.congr_of_mem _ (show (0:ℝ) ∈ Ici 0 from le_rfl)
    · intro t ht
      rw [agrees T ht]
    · intro t ht
      rw [agrees T ht]
  apply LinearPMap.ext
  · ext x
    constructor
    · intro hx
      exact ((he x _).mp ⟨hx,rfl⟩).choose
    · intro hx
      exact ((he x _).mpr ⟨hx,rfl⟩).choose
  · intro x hx _
    exact ((he x _).mp ⟨hx,rfl⟩).choose_spec.symm

theorem same_eigen (T : Flow) : eigen (normalized T) = eigen T := by
  unfold eigen
  rw [same_generator]

theorem same_root (T : Flow) (w : ℂ) (n : ℕ) : root (normalized T) w n = root T w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [root,ih]
    rw [same_generator]

theorem same_generators (m : Maxwell) (T : Flow) (γ : ℝ) :
    slowGenerators m (normalized T) γ = slowGenerators m T γ := by
  unfold slowGenerators
  simp_rw [same_root]

theorem same_space (T : Flow) (γ : ℝ) : slowSpace (normalized T) γ = slowSpace T γ := by
  unfold slowSpace
  simp_rw [same_root]

end Raw

namespace Flights.Grad

variable {k : Velocity → Velocity → ℂ} {C : ℝ}

theorem real_kernel (G : Grad k C) (hr : ∀ v w, (k v w).im = 0)
    {K : Space →L[ℂ] Space} (hK : Acts K k) (x : Space) :
    realPart (K x) = K (realPart x) := by
  let p := Complex.ofRealCLM.comp Complex.reCLM
  apply Lp.ext
  filter_upwards [realPart_ae (K x),hK x,hK (realPart x),
    (action_spec G.schur G.positive G.positive.le x).2,
    slices (p:=fun z => realPart x z = ((x z).re : ℂ)) (realPart_ae x)]
      with z hz hz' he hi hx
  rw [hz,hz',he]
  change p (∫ w, k z.2 w * x (z.1,w)) = _
  rw [← p.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [hx] with w hw
  rw [hw]
  apply Complex.ext <;> simp [p,hr]

/-- A single approximation, together with the unweighted row mass,
already bounds the full weighted rows. -/
theorem weighted (G : Grad k C) : ∃ d ≥ (0:ℝ), WeightedRows k d := by
  obtain ⟨l,R,_,hR,_,_,_,hs,_,_,hw⟩ := G.approximants 1 zero_lt_one
  have hC := G.positive
  let d := max 1 (C * (1+R^2))
  have hd : 1 ≤ d := le_max_left _ _
  refine ⟨d,zero_le_one.trans hd,?_⟩
  intro v
  have hm' : Measurable (k v) := G.measurable.comp measurable_prodMk_left
  have hb (w : Velocity) : ‖k v w‖*weight (0,w) ≤ ‖k v w‖ :=
    mul_le_of_le_one_right (norm_nonneg _)
      (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
  have hi : Integrable (fun w : Velocity => ‖k v w‖*weight (0,w)) := by
    apply (G.rows v).1.mono'
    · exact (hm'.norm.mul (show Measurable (fun w : Velocity => weight (0,w)) by
        unfold weight; fun_prop)).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (weight_pos _).le)]
    exact hb w
  refine ⟨hi,?_⟩
  rcases le_or_gt ‖v‖ R with hv|hv
  · apply (integral_mono hi (G.rows v).1 hb).trans
    apply (G.rows v).2.trans
    unfold weight
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    apply le_trans _ (show C*(1+R^2) ≤ d from le_max_right _ _)
    dsimp only
    gcongr
  · have hh := hw v
    simp only [show ∀ w, l v w = 0 from fun w => hs v w (Or.inl hv),sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hd (weight_pos _).le)

end Flights.Grad

namespace Raw

open Flights

/-- The uncut operator is also constructed from the velocity kernel. -/
def collisionMap {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Grad k C) : Space →L[ℂ] Space :=
  (of_schur G.schur G.positive G.positive.le).choose

theorem collisionMap_acts {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Grad k C) :
    Acts (collisionMap G) k :=
  (of_schur G.schur G.positive G.positive.le).choose_spec

/-- Complete output on the original spectral flow. All nonnegative time
maps agree with T, and identification uses the original generator. -/
def Conclusion (m : Maxwell) (T : Flow) (q ν bar γ : ℝ) : Prop :=
  (upperSpectrum T bar).Finite ∧
  ∃ P : Evolution Space, P.X = kineticX ∧ P.ν = ν ∧
    (∀ t ≥ 0, ∀ x, P.S t x = T t x) ∧
    (∀ t > 0, ∀ r > exp (-ν*t), ∀ᶠ n : ℕ in atTop,
      ∃ K : Space →L[ℂ] Space, IsCompactOperator K ∧ ‖P.S t ^ n - K‖ < r^n) ∧
    ∃ (Q : Splitting P.S γ) (a b : ℝ), 0 < a ∧ a < γ ∧ γ < b ∧ b < bar ∧
      RealEstimates P Q m q a b ∧ slowSpace (flow P.S) γ = slowSpace T γ ∧
      ∃ i : realSlow P.S γ →L[ℝ] Gas, Function.Injective i ∧ representsSpace m T q γ i

/-- Lemma 2.3 up to the start of the discussion of sources. Inputs are the
given linear evolution, its free characteristic propagator, the symmetric
velocity kernel with the row approximations of Lemma 1.2(i), the single
Duhamel formula, and the semigroup Riesz decomposition. -/
theorem split {m : Maxwell} {T : Flow} (hT : linearFlow m T)
    (U : CFlow) (hU : Continuous (fun p : ℝ × Space => U p.1 p.2))
    {ν : ℝ} (hn : 0 < ν) (freq : Velocity → ℝ) (hl : ∀ v, ν ≤ freq v)
    (hflight : ∀ t ≥ 0, ∀ x : Space, ∀ᵐ z : Phase,
      U t x z = exp (-freq z.2*t) • x (move z.1 t z.2,z.2))
    {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Grad k C) (hr : ∀ v w, (k v w).im = 0)
    (hd : ∀ t ≥ 0, ∀ x, T t x = U t x +
      ∫ s in (0:ℝ)..t, U (t-s) (collisionMap G (T s x)))
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < ν) (hc : cut T bar γ) : Conclusion m T q ν bar γ := by
  obtain ⟨d,hd₀,hw⟩ := G.weighted
  have hd' : ∀ t ≥ 0, ∀ x, normalized T t x = U t x +
      ∫ s in (0:ℝ)..t, U (t-s) (collisionMap G (normalized T s x)) := by
    intro t ht x
    rw [agrees T ht, hd t ht x]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    dsimp only
    rw [agrees T hs.1]
  let D : LinearData m :=
    { T := normalized T
      linear := linear hT
      negative := by
        intro t ht x
        unfold normalized
        rw [max_eq_left ht.le]
        exact hT.1.zero x
      ν := ν
      νpos := hn
      freq := freq
      lower := hl
      U := U
      freeCont := hU
      flight := hflight
      K := collisionMap G
      realK := G.real_kernel hr (collisionMap_acts G)
      d := d
      dnn := hd₀
      weighted := ⟨k,collisionMap_acts G,hw⟩
      duhamel := hd' }
  have hc' : cut D.T bar γ := by
    change cut (normalized T) bar γ
    unfold cut
    rw [same_eigen]
    exact hc
  obtain ⟨hf,Q,a,b,ha,hag,hgb,hb,he⟩ :=
    split_of_grad D (collisionMap_acts G) G riesz hq hbar hc'
  have happrox : D.evolution.Approximation := D.evolution.approximation_kinetic rfl
    (smoothing_kernels rfl D.transport (G.cutoffs (collisionMap_acts G)))
  refine ⟨?_,D.evolution,rfl,rfl,?_,fun _ ht _ hr' =>
    D.evolution.essential_powers happrox ht hr',Q,a,b,ha,hag,hgb,hb,he,same_space T γ,?_⟩
  · change (upperSpectrum (normalized T) bar).Finite at hf
    unfold upperSpectrum at hf
    rwa [same_eigen] at hf
  · intro t ht x
    exact congrArg (fun F : Module.End ℂ Space => F x) (agrees T ht)
  · obtain ⟨i,hi,_,hi'⟩ := he.identification
    refine ⟨i,hi,?_⟩
    change representsSpace m (normalized T) q γ i at hi'
    unfold representsSpace at hi'
    rw [same_generators] at hi'
    exact hi'

end Raw

/-- Main kinetic entry point. In addition to the flow and spectral cutoff
of Spectrum, use the frequency lower bound, the real symmetric Grad kernel
and the single homogeneous Duhamel identity on Y. -/
theorem spectral_split {m : Maxwell} {T : Flow} (hT : linearFlow m T)
    (p : Free.Rate) {ν : ℝ} (hn : 0 < ν) (hl : ∀ v, ν ≤ p.freq v)
    {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Flights.Grad k C)
    (hr : ∀ v w, (k v w).im = 0)
    (hd : ∀ t ≥ 0, ∀ x, T t x = Free.flow p t x +
      ∫ s in (0:ℝ)..t, Free.flow p (t-s) (Raw.collisionMap G (T s x)))
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < ν) (hc : cut T bar γ) : Raw.Conclusion m T q ν bar γ :=
  Raw.split hT (Free.flow p) (Free.flow_continuous p) hn p.freq hl
    (Free.flow_ae p) G hr hd riesz hq hbar hc

/-- The characteristic formulation of the homogeneous part of Lemma 2.3.
The instantaneous kernel identity suffices in place of Duhamel's formula. -/
theorem characteristic_split {m : Maxwell} {T : Flow} (hT : linearFlow m T)
    (p : Free.Rate) {ν : ℝ} (hn : 0 < ν) (hl : ∀ v, ν ≤ p.freq v)
    {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Flights.Grad k C)
    (hr : ∀ v w, (k v w).im = 0)
    (hK : Duhamel.KernelLaw m p (Raw.collisionMap G))
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < ν) (hc : cut T bar γ) : Raw.Conclusion m T q ν bar γ :=
  spectral_split hT p hn hl G hr (Duhamel.identity hK hT) riesz hq hbar hc

/-- Lemma 2.3, homogeneous part, with only velocity-level analytic
inputs beyond the given linear flow and the spectral decomposition. -/
theorem lemma23_of_velocity {m : Maxwell} {T : Flow} (hT : linearFlow m T)
    (p : Free.Rate) {ν : ℝ} (hn : 0 < ν) (hl : ∀ v, ν ≤ p.freq v)
    {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Flights.Grad k C)
    (hr : ∀ v w, (k v w).im = 0)
    (hK : Duhamel.VelocityLaw m p k)
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < ν) (hc : cut T bar γ) : Raw.Conclusion m T q ν bar γ :=
  characteristic_split hT p hn hl G hr (Duhamel.of_velocity (Raw.collisionMap_acts G) hK)
    riesz hq hbar hc

/-- A real velocity-only formulation of the remaining collision input.
The L² argument is the conjugated velocity profile. -/
def RealVelocityLaw (m : Maxwell) (r : Free.Rate) (k : Velocity → Velocity → ℂ) : Prop :=
  ∀ u : Velocity → ℝ, MemLp u 2 volume → ∀ f : Velocity → ℝ, Measurable f →
    (∀ᵐ v : Velocity, f v = √(m.value v) * u v) →
    ∀ᵐ v : Velocity, 2 * collision m.value f v + r.freq v * f v =
      √(m.value v) * ∫ w, (k v w).re * u w

theorem velocity_integrable {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Flights.Grad k C)
    {x : Velocity → ℂ} (hx : MemLp x 2 volume) :
    ∀ᵐ v : Velocity, Integrable (fun w => k v w * x w) := by
  let y := hx.toLp x
  have hy := (Lp.stronglyMeasurable y).measurable
  have hm : StronglyMeasurable (Function.uncurry (fun v w => k v w * y w)) :=
    (G.measurable.mul (hy.comp measurable_snd)).stronglyMeasurable
  have hg : Measurable (fun v => ∫ w, k v w * y w) := hm.integral_prod_right.measurable
  have hi := (Flights.schur_fibre_full G.schur G.positive G.positive.le
    (f:=fun w => y w) (g:=fun v => ∫ w, k v w * y w)
    ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp (Lp.memLp y))
    (hg.norm.pow_const _).aestronglyMeasurable hy (Eventually.of_forall fun _ => rfl)).1
  filter_upwards [hi] with v hv
  apply hv.congr
  filter_upwards [hx.coeFn_toLp] with w hw
  exact congrArg (fun z => k v w * z) hw

theorem velocity_of_real {m : Maxwell} {r : Free.Rate}
    {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Flights.Grad k C)
    (hr : ∀ v w, (k v w).im = 0) (hk : RealVelocityLaw m r k) :
    Duhamel.VelocityLaw m r k := by
  intro x hx p f hf he
  have hp : MemLp (fun w => p (x w)) 2 volume := p.comp_memLp' hx
  have he' : ∀ᵐ v : Velocity, f v = √(m.value v) * p (x v) := by
    filter_upwards [he] with v hv
    change f v = p (√(m.value v) • x v) at hv
    rw [hv,map_smul,smul_eq_mul]
  filter_upwards [hk _ hp f hf he',velocity_integrable G hx] with v hv hi
  rw [hv]
  let z := ∫ w, k v w * x w
  change _ = p (√(m.value v) • z)
  rw [map_smul,smul_eq_mul]
  congr 1
  unfold z
  rw [← p.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with w
  have hc : k v w = ((k v w).re : ℂ) := by apply Complex.ext <;> simp [hr]
  have heq : k v w * x w = (k v w).re • x w :=
    congrArg (fun c => c * x w) hc
  rw [heq,map_smul,smul_eq_mul]

/-- The final entry point. Both remaining analytic inputs concern velocity
alone. The Riesz theorem is used only for the abstract spectral decomposition. -/
theorem lemma23_real {m : Maxwell} {T : Flow} (hT : linearFlow m T)
    (p : Free.Rate) {ν : ℝ} (hn : 0 < ν) (hl : ∀ v, ν ≤ p.freq v)
    {k : Velocity → Velocity → ℂ} {C : ℝ} (G : Flights.Grad k C)
    (hr : ∀ v w, (k v w).im = 0) (hK : RealVelocityLaw m p k)
    (riesz : RieszTheorem) {q bar γ : ℝ} (hq : 0 ≤ q)
    (hbar : bar < ν) (hc : cut T bar γ) : Raw.Conclusion m T q ν bar γ :=
  lemma23_of_velocity hT p hn hl G hr (velocity_of_real G hr hK) riesz hq hbar hc


end ExactFluid.SpectralSplit
end
