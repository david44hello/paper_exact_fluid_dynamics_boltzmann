-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.StarChartScattering

@[expose] public section
noncomputable section
namespace ExactFluid.StarChart.Scattering
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal

local instance : IsProbabilityMeasure uniformSphere := MemoryPDE.sphere_probability

variable {q a : ℝ} {g : Velocity → ℝ}

private def weight (g : Velocity → ℝ) (v : Velocity) :=
  (1+‖v‖) * (1+‖v‖^2) * |g v|

private theorem weight_int (hq : 6 < q) (hg : MemoryPDE.Weighted q a g) :
    Integrable (weight g) := by
  have hm := hg.1
  refine ((MomentWeights.integrable_cubic q hq).const_mul (3*a)).mono'
    (by unfold weight; fun_prop) ?_
  filter_upwards [hg.2] with v hv
  change ‖weight g v‖ ≤ 3*a * ((1+‖v‖^3) / bracket v ^ q)
  rw [weight,Real.norm_of_nonneg (by positivity),← mul_div_assoc,
    le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _),mul_assoc]
  calc
    _ = (1+‖v‖) * (1+‖v‖^2) * (|g v| * MemoryPDE.poly q v) := by
      unfold MemoryPDE.poly
      ring
    _ ≤ 3 * (1+‖v‖^3) * a :=
      mul_le_mul (Fluid.cubic_bound _ (norm_nonneg _)) hv
        (mul_nonneg (abs_nonneg _) (MemoryPDE.poly_pos _ _).le) (by positivity)
    _ = _ := by ring

private def rate (g : Velocity → ℝ) (p : Pair) :=
  ‖p.1-p.2‖ * (g p.1 * g p.2)

private def term (g : Velocity → ℝ) (j : Fin 5) (f : Sample → Pair) (p : Sample) :=
  invariantTest p.1.1 j * rate g (f p)

private theorem term_int (hq : 6 < q) (hg : MemoryPDE.Weighted q a g) (j : Fin 5)
    {f : Sample → Pair} (hf : MeasurePreserving f samples volume)
    (en : ∀ p, ‖(f p).1‖^2 + ‖(f p).2‖^2 = ‖p.1.1‖^2 + ‖p.1.2‖^2) :
    Integrable (term g j f) samples := by
  have hw := weight_int hq hg
  have hm : Measurable (rate g) := by have := hg.1; unfold rate; fun_prop
  refine (hf.integrable_comp_of_integrable (hw.mul_prod hw)).mono'
    (((Fluid.measurable_test j).comp measurable_fst.fst).mul
      (hm.comp hf.measurable)).aestronglyMeasurable ?_
  filter_upwards with p
  let v := (f p).1
  let w := (f p).2
  have ht : |invariantTest p.1.1 j| ≤ (1+‖v‖^2) * (1+‖w‖^2) := by
    apply (Fluid.bound_test _ _).trans
    have he : ‖v‖^2 + ‖w‖^2 = ‖p.1.1‖^2 + ‖p.1.2‖^2 := en p
    nlinarith only [he,sq_nonneg ‖p.1.2‖,mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
  have hr : ‖v-w‖ ≤ (1+‖v‖) * (1+‖w‖) := by
    apply (norm_sub_le _ _).trans
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  change ‖invariantTest p.1.1 j * (‖v-w‖ * (g v * g w))‖ ≤ weight g v * weight g w
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_right hr (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold weight
  ring

private def both (g : Velocity → ℝ) (j : Fin 5) (p : Pair) :=
  (invariantTest p.1 j + invariantTest p.2 j) * rate g p

private theorem mapped {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {h : β → ℝ} (hh : Integrable h ν) :
    (∫ p, h (f p) ∂μ) = ∫ y, h y ∂ν := by
  have hi : AEStronglyMeasurable h (μ.map f) := by rw [hf.map_eq]; exact hh.1
  rw [← integral_map hf.measurable.aemeasurable hi,hf.map_eq]

/-- Symmetrization in the two incoming velocities. -/
private theorem twice (g : Velocity → ℝ) (j : Fin 5) (f : Sample → Pair)
    (h : Integrable (term g j f) samples)
    (hs : ∀ p : Sample, rate g (f (p.1.swap,p.2)) = rate g (f p))
    (ht : ∀ p, invariantTest (f p).1 j + invariantTest (f p).2 j =
      invariantTest p.1.1 j + invariantTest p.1.2 j) :
    Integrable (both g j ∘ f) samples ∧
    (∫ p, both g j (f p) ∂samples) = 2 * ∫ p, term g j f p ∂samples := by
  let sw : Sample → Sample := fun p => (p.1.swap,p.2)
  have hsw : MeasurePreserving sw samples samples :=
    measurePreserving_swap.prod (MeasurePreserving.id uniformSphere)
  have e : both g j ∘ f = term g j f + term g j f ∘ sw := by
    funext p
    simp only [Function.comp_apply,Pi.add_apply,sw,term,both,hs,ht,add_mul,Prod.fst_swap]
  have k := hsw.integrable_comp_of_integrable h
  refine ⟨e.symm ▸ h.add k, ?_⟩
  change (∫ p, (both g j ∘ f) p ∂samples) = _
  rw [e]
  simp only [Pi.add_apply]
  rw [integral_add h k,two_mul]
  exact congrArg (_ + ·) (mapped hsw h)

private theorem exchange (hg : Measurable g) (j : Fin 5)
    (ho : Integrable (term g j out) samples) (hi : Integrable (term g j Prod.fst) samples) :
    (∫ p, term g j out p ∂samples) = ∫ p, term g j Prod.fst p ∂samples := by
  have hs (p : Sample) : out (p.1.swap,p.2) = out p := by
    simp only [out,Prod.fst_swap,Prod.snd_swap,add_comm p.1.2 p.1.1,norm_sub_rev p.1.2 p.1.1]
  have hr (p : Sample) : rate g p.1.swap = rate g p.1 := by
    rw [rate,rate,Prod.fst_swap,Prod.snd_swap,norm_sub_rev,mul_comm (g p.1.2)]
  have hf : MeasurePreserving (Prod.fst : Sample → Pair) samples volume := measurePreserving_fst
  obtain ⟨h₁,e₁⟩ := twice g j out ho (fun p => by rw [hs]) (fun p => test_add p j)
  obtain ⟨h₂,e₂⟩ := twice g j Prod.fst hi hr (fun _ => rfl)
  have hm : Measurable (both g j) := by
    exact (((Fluid.measurable_test j).comp measurable_fst).add
      ((Fluid.measurable_test j).comp measurable_snd)).mul (by unfold rate; fun_prop)
  have hb : Integrable (both g j) volume := (hf.integrable_comp hm.aestronglyMeasurable).mp h₂
  rw [mapped out_preserves hb] at e₁
  rw [mapped hf hb] at e₂
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (e₁.symm.trans e₂)

private def average (g : Velocity → ℝ) (j : Fin 5) (f : Sample → Pair) (v : Velocity) :=
  ∫ w : Velocity, ∫ ω, term g j f ((v,w),ω) ∂uniformSphere

private theorem average_eq (j : Fin 5) {f : Sample → Pair}
    (hi : Integrable (term g j f) samples) :
    Integrable (average g j f) ∧
    (∫ v, average g j f v) = ∫ p, term g j f p ∂samples := by
  have hh : Integrable (fun p : Pair => ∫ ω, term g j f (p,ω) ∂uniformSphere)
      (volume.prod volume) := hi.integral_prod_left
  refine ⟨hh.integral_prod_left,?_⟩
  rw [integral_prod _ hi]
  exact (integral_prod _ hh).symm

private theorem loss_eq (g : Velocity → ℝ) (j : Fin 5) (v : Velocity) :
    average g j Prod.fst v = invariantTest v j * (g v * collisionRate g v) := by
  unfold average collisionRate
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [term,rate,integral_const,probReal_univ,one_smul]
  ring

private theorem gain_eq (g : Velocity → ℝ) (j : Fin 5) (v : Velocity) :
    average g j out v = invariantTest v j * gain g g v := by
  unfold average gain
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [term,rate,speed]
  simp only [out]
  ring

/-- The angular exchange and pair symmetrization apply even to signed
velocity densities. The cubic moment suffices for both triple integrals. -/
theorem collision_test (hq : 6 < q) (hg : MemoryPDE.Weighted q a g) (j : Fin 5) :
    (∫ v, invariantTest v j * collision g g v) = 0 := by
  have ho := term_int hq hg j out_preserves energy
  have hi := term_int hq hg j (f := Prod.fst) measurePreserving_fst (fun _ => rfl)
  obtain ⟨ig,eg⟩ := average_eq j ho
  obtain ⟨il,el⟩ := average_eq j hi
  have eq (v : Velocity) : invariantTest v j * collision g g v =
      average g j out v - average g j Prod.fst v := by
    rw [gain_eq,loss_eq,collision]
    ring
  simp_rw [eq]
  rw [integral_sub ig il,eg,el,exchange hg.1 j ho hi,sub_self]

theorem invariants (hq : 6 < q) : Conservation.CollisionInvariants q := by
  intro g a hg _ hw
  exact collision_test hq (a := a) ⟨hg,hw.mono fun _ hv => hv.2⟩

end ExactFluid.StarChart.Scattering
end
