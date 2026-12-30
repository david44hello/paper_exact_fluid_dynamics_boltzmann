-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearTransport

@[expose] public section
noncomputable section
namespace ExactFluid

/-! # Remark 2.6. Smallness does not imply positivity
Version 1.00. Subtracting a constant in the weighted coordinates gives a
negative polynomial tail. Even a loss exponent growing linearly in speed
leaves a free term larger in magnitude than the Maxwellian. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {q ε δ : ℝ} {m : Maxwell} {M : Gas}

/-- The same tail works for every loss exponent with a linear upper bound.
Only the speed threshold depends on the bound. -/
private theorem tail_comparison (m : Maxwell) (hq : 6 < q) (hδ : 0 < δ)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ V : ℝ, ∀ v : Velocity, V < ‖v‖ → ∀ d ≤ C * (1 + ‖v‖),
      Real.exp (-d) * (m.value v - δ / bracket v ^ q) < -m.value v := by
  let a := m.mass / (2 * Real.pi * m.temperature) ^ (3/2:ℝ)
  have ht := m.temp_pos
  have ha : 0 < a := by have := m.mass_pos; unfold a; positivity
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 zero_lt_one
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (div_pos (half_pos hδ) ha)))
  refine ⟨max L (max (1 + 2 * ‖m.mean‖) (8 * m.temperature * (C + 1))), ?_⟩
  intro v hv d hd
  obtain ⟨h₁,h₂,h₃⟩ := (max_lt_iff.mp hv).imp_right max_lt_iff.mp
  -- Reserve exp (-(1 + ‖v‖)) to absorb the polynomial after allowing for the loss.
  have he : C * (1 + ‖v‖) + (-‖v - m.mean‖^2 / (2 * m.temperature)) ≤ -1 * (1 + ‖v‖) := by
    rw [neg_div, ← sub_eq_add_neg, sub_le_comm, le_div_iff₀ (by positivity)]
    have hdist : 1 + ‖v‖ ≤ 2 * ‖v - m.mean‖ := by linarith [norm_sub_norm_le v m.mean]
    linarith only [pow_le_pow_left₀ (by positivity) hdist 2,
      mul_le_mul_of_nonneg_right (h₃.le.trans (le_add_of_nonneg_left zero_le_one))
        (by positivity : 0 ≤ 1 + ‖v‖)]
  have hp := Real.rpow_pos_of_pos (bracket_pos v) q
  have h : Real.exp (C * (1 + ‖v‖)) * m.value v < (δ/2) / bracket v ^ q := by
    rw [lt_div_iff₀ hp]
    calc
      _ = a * (bracket v ^ q * Real.exp
          (C * (1 + ‖v‖) + (-‖v - m.mean‖^2 / (2 * m.temperature)))) := by
        rw [Real.exp_add]
        unfold Maxwell.value a
        ring
      _ ≤ a * ((1 + ‖v‖) ^ q * Real.exp (-1 * (1 + ‖v‖))) := by
        gcongr
        · exact (bracket_pos v).le
        · exact sqrt_one_add_norm_sq_le v
      _ < _ := (lt_div_iff₀' ha).mp (hL _ (by linarith only [h₁]))
  have hm := (le_mul_of_one_le_left (m.value_pos v).le
    (Real.one_le_exp (by positivity : 0 ≤ C * (1 + ‖v‖)))).trans_lt h
  have hd' := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (m.value_pos v).le).trans_lt h
  rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
  rw [div_right_comm] at hm hd'
  linarith only [hm,hd']

/-- Remark 2.6. Every neighborhood of an equilibrium contains a state
whose physical density is negative almost everywhere at sufficiently
large speeds, with a positive-measure negative set above any given cutoff. -/
theorem negative_tail (hq : 6 < q) (hM : equilibrium q m M) (hε : 0 < ε) (R : ℝ) :
    ∃ F : Gas, dist F M < ε ∧
      (∀ᵐ z : Phase, density q F z = m.value z.2 - (ε/2) / bracket z.2 ^ q) ∧
      (∃ V > R, ∀ᵐ z : Phase, V < ‖z.2‖ → density q F z < 0) ∧
      0 < volume {z : Phase | R < ‖z.2‖ ∧ density q F z < 0} := by
  have hδ := half_pos hε
  have hc : MemLp (fun _ : Phase => ε/2) ∞ volume :=
    memLp_top_of_bound measurable_const.aestronglyMeasurable (ε/2)
      (ae_of_all _ fun _ => (Real.norm_of_nonneg hδ.le).le)
  let g := hc.toLp _
  have hg : ∀ᵐ z, g z = ε/2 := hc.coeFn_toLp
  have hf : ∀ᵐ z : Phase, density q (M-g) z = m.value z.2 - (ε/2) / bracket z.2 ^ q := by
    filter_upwards [hM,hg,Lp.coeFn_sub M g] with z hm hz he
    rw [← hm, density, density, he, Pi.sub_apply, hz, sub_div]
  obtain ⟨L,hL⟩ := tail_comparison m hq hδ (C := 0) le_rfl
  let V := max L (R+1)
  have hV : R < V := lt_max_of_lt_right (by linarith)
  have hn : ∀ᵐ z : Phase, V < ‖z.2‖ → density q (M-g) z < 0 := by
    filter_upwards [hf] with z hz hv
    rw [hz]
    have h := hL z.2 ((le_max_left _ _).trans_lt hv) 0 (by simp)
    simpa using h.trans (neg_neg_of_pos (m.value_pos z.2))
  refine ⟨M-g,?_,hf,⟨V,hV,hn⟩,?_⟩
  · rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound_top hδ.le ?_) (half_lt_self hε)
    filter_upwards [hg] with z hz
    rw [hz, Real.norm_of_nonneg hδ.le]
  · obtain ⟨v,hv⟩ := exists_norm_eq Velocity (show 0 ≤ |V| + 1 by positivity)
    have ho : IsOpen {z : Phase | V < ‖z.2‖} := isOpen_lt continuous_const continuous_snd.norm
    have hp := ho.measure_pos volume ⟨(0,v),show V < ‖v‖ by linarith [le_abs_self V]⟩
    apply hp.trans_le
    apply measure_mono_ae
    filter_upwards [hn] with z hz hv'
    exact ⟨hV.trans hv',hz hv'⟩

open LinearSource (Bound Rep line on_lines flow_meas)

/-- For the datum in `negative_tail`, even the damped free term is below
`-M(v)` at high speeds, uniformly on each bounded time interval. The loss
is computed along the characteristic from any measurable history `f`
uniformly bounded in the polynomial weight. This comparison makes no
assertion about the gain or a signed solution. -/
theorem negative_free_tail (hq : 6 < q) (hδ : 0 < δ) {F : Gas}
    (hF : ∀ᵐ z : Phase, density q F z = m.value z.2 - δ / bracket z.2 ^ q)
    {T B : ℝ} (hT : 0 ≤ T) {f : Rep} (hf : Bound q 0 T f B) :
    ∃ V : ℝ, ∀ᵐ z : Phase,
      let ν := fun s => collisionRate (fun w => f (s,travel z.1 z.2 s,w)) z.2
      IntervalIntegrable ν volume 0 T ∧
        (V < ‖z.2‖ → ∀ t ∈ Icc 0 T,
          Real.exp (-(∫ s in (0:ℝ)..t, ν s)) * density q F z < -m.value z.2) := by
  let J := ∫ w, MemoryPDE.momentMajorant q w
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold MemoryPDE.momentMajorant; positivity
  have hB := hf.nn
  let rate : Rep := fun u => collisionRate (fun w => f (u.1,u.2.1,w)) u.2.2
  have hm : Measurable rate := by
    unfold rate collisionRate
    apply MemoryPDE.integral_meas
    exact (measurable_fst.snd.snd.sub measurable_snd).norm.mul
      (hf.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
  have hrate : ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ‖line rate z s‖ ≤ (1 + ‖z.2‖) * B * J := by
    apply on_lines (P := fun s z => ‖rate (s,z)‖ ≤ (1 + ‖z.2‖) * B * J)
    · exact measurableSet_le hm.norm (by fun_prop)
    intro s hs
    have hw := hf.slice (Ioo_subset_Icc_self hs)
    simp only [Memory.weight, neg_zero, zero_mul, Real.exp_zero, div_one] at hw
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw] with z hz
    rw [Real.norm_eq_abs]
    apply MemoryPDE.moment_bound (k := fun w => ‖z.2-w‖) hz hq (by positivity)
    intro w
    rw [abs_norm]
    exact (norm_sub_le _ _).trans (by
      nlinarith [sq_nonneg (‖w‖-1), norm_nonneg w, mul_nonneg (norm_nonneg z.2) (sq_nonneg ‖w‖)])
  obtain ⟨V,hV⟩ := tail_comparison m hq hδ (C := T * (B * J)) (by positivity)
  refine ⟨V,?_⟩
  filter_upwards [hrate,hF] with z hz he
  let A := (1 + ‖z.2‖) * B * J
  constructor
  · have hmz : Measurable (line rate z) :=
      hm.comp (measurable_id.prodMk (flow_meas.comp (measurable_id.prodMk measurable_const)))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    exact (integrableOn_const (C := A) (by finiteness)).mono' hmz.aestronglyMeasurable hz
  · intro hv t ht
    rw [he]
    apply hV z.2 hv
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (intervalIntegrable_const (c := A))).trans ?_
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hz
      exact ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc_right ht.2) hz)
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      apply (mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ A by unfold A; positivity)).trans_eq
      unfold A
      ring

end ExactFluid
end
