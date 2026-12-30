-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedMacro

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. The conjugated projection and its integrable Gaussian row. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell}

def temperatureMode (m : Maxwell) (v : Velocity) :=
  ‖v - m.mean‖^2 / m.temperature - 3

def projectionPoly (m : Maxwell) (v w : Velocity) :=
  1 + (∑ i : Fin 3, (v-m.mean) i * (w-m.mean) i) / m.temperature +
    temperatureMode m v / 6 * temperatureMode m w

def projectionRow (m : Maxwell) (v w : Velocity) :=
  (Xweight m v * (m.value v / m.mass)) * (projectionPoly m v w * gaussian m w)

theorem projection_meas (m : Maxwell) : Measurable (Function.uncurry (projectionRow m)) := by
  unfold Function.uncurry projectionRow projectionPoly temperatureMode
  fun_prop

theorem physical_weighted (m : Maxwell) {f : Profile} (hf : Measurable f)
    {A : ℝ} (hb : ∀ v, |f v| ≤ A) :
    ∃ D, Weighted 7 D (fun v => gaussian m v * f v) := by
  obtain ⟨B,hB,h⟩ := X_embedding (by norm_num : (6:ℝ) < 7) m
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
  refine ⟨B*A,(gaussian_meas _).mul hf,?_⟩
  filter_upwards [hx] with v hv
  rw [abs_mul,abs_of_pos (gaussian_pos _ _),mul_right_comm]
  have he : gaussian m v * poly 7 v ≤ B := by
    rw [gaussian, ← div_eq_inv_mul, div_le_iff₀ (Xweight_pos _ _)]
    exact hv
  exact mul_le_mul he (hb _) (abs_nonneg _) hB.le

theorem projection_formula (m : Maxwell) {f : Profile} (hf : Measurable f)
    {A : ℝ} (hb : ∀ v, |f v| ≤ A) (v : Velocity) :
    localP m (fun w => gaussian m w * f w) v =
      gaussian m v * ∫ w, projectionRow m v w * f w := by
  let g := fun w => gaussian m w * f w
  let a := fun (i : Fin 3) (w : Velocity) => (v-m.mean) i * ((w-m.mean) i * g w)
  let b := fun w => temperatureMode m v / 6 * (temperatureMode m w * g w)
  obtain ⟨D,hg⟩ := physical_weighted m hf hb
  have hq : (6:ℝ) < 7 := by norm_num
  have ia (i : Fin 3) : Integrable (a i) := (hg.velocity hq m.mean i).const_mul _
  have ib : Integrable b := (hg.energy hq m).const_mul _
  have he (w : Velocity) : projectionRow m v w * f w =
      (Xweight m v * (m.value v / m.mass)) *
        ((g w + (∑ i, a i w) / m.temperature) + b w) := by
    unfold projectionRow projectionPoly a b g
    simp only [Fin.sum_univ_three]
    ring
  have isum : Integrable (fun w => ∑ i, a i w) := integrable_finsetSum _ (fun i _ => ia i)
  have he' : (∫ w, ((g w + (∑ i, a i w) / m.temperature) + b w)) =
      ((∫ w, g w) + (∑ i, (v-m.mean) i * ∫ w, (w-m.mean) i * g w) / m.temperature) +
        temperatureMode m v / 6 * ∫ w, temperatureMode m w * g w := by
    have ig : Integrable g := hg.mass hq
    have ig' : Integrable (fun w => g w + (∑ i, a i w) / m.temperature) := ig.add (isum.div_const _)
    rw [integral_add ig' ib, integral_add ig (isum.div_const _),
      integral_div, integral_finsetSum _ (fun i _ => ia i)]
    simp only [a,b,integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul, he', gaussian, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀
    (Xweight_pos _ _).ne', one_mul]
  rfl

theorem projection_poly_bound (m : Maxwell) :
    ∃ D > (0:ℝ), ∀ v w, |projectionPoly m v w| ≤ D * (1+‖v‖^2) * (1+‖w‖^2) := by
  have ht := m.temp_pos
  let V := velCoeff m
  let U := enCoeff m
  refine ⟨1 + 3 * V^2/m.temperature + U^2/6,by positivity,fun v w => ?_⟩
  let a := 1 + ‖v‖^2
  let b := 1 + ‖w‖^2
  have h₁ : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))
  have h₂ : |∑ i : Fin 3, (v-m.mean) i * (w-m.mean) i| ≤ 3*(V*a*(V*b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, V*a*(V*b) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (vel_test m i v) (vel_test m i w) (abs_nonneg _)
          ((abs_nonneg _).trans (vel_test m i v))
      _ = _ := by simp
  have h₃ : |temperatureMode m v / 6 * temperatureMode m w| ≤ U*a/6*(U*b) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<6)]
    exact mul_le_mul (div_le_div_of_nonneg_right (en_test m v) (by norm_num))
      (en_test m w) (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans (en_test m v)) (by norm_num))
  unfold projectionPoly
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h₃).trans ?_)
  rw [abs_one, abs_div, abs_of_pos ht]
  exact (add_le_add_left (add_le_add h₁ (div_le_div_of_nonneg_right h₂ ht.le)) _).trans_eq
    (by unfold a b; ring)

theorem sqrt_tail (m : Maxwell) :
    ∃ C > (0:ℝ), ∀ v, Real.sqrt (m.value v) * (1+‖v‖^2)^2 ≤ C := by
  obtain ⟨D,_,h⟩ := maxwell_weighted m (q := 8) (by norm_num)
  let f := fun v => Real.sqrt (m.value v) * (1+‖v‖^2)^2
  let C := Real.sqrt (|D|+1)
  have hf : Continuous f := by unfold f Maxwell.value; fun_prop
  have he : (fun v => min (f v) C) =ᵐ[volume] f := by
    filter_upwards [h] with v hv
    rw [abs_of_pos (m.value_pos _), poly_eq, show (8:ℝ)/2 = (4:ℕ) by norm_num,
      Real.rpow_natCast] at hv
    apply min_eq_left
    apply Real.le_sqrt_of_sq_le
    unfold f
    rw [mul_pow, Real.sq_sqrt (m.value_pos _).le, ← pow_mul]
    exact hv.trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  have hh := Measure.eq_of_ae_eq he (hf.min continuous_const) hf
  exact ⟨C,by unfold C; positivity, fun v => min_eq_left_iff.mp (congrFun hh v)⟩

theorem projection_dom (m : Maxwell) :
    ∃ C > (0:ℝ), ∀ v w, |projectionRow m v w| ≤ C * (1/poly 2 w)^2 := by
  obtain ⟨D,hD,h⟩ := projection_poly_bound m
  obtain ⟨B,hB,hb⟩ := sqrt_tail m
  have hm := m.mass_pos
  refine ⟨D/m.mass * (B*B),by positivity,fun v w => ?_⟩
  have hv := m.value_pos v
  have hw := m.value_pos w
  have hp := gaussian_pos m w
  have hx := Xweight_pos m v
  have hy : Xweight m v * (m.value v / m.mass) =
      (1+‖v‖^2)*Real.sqrt (m.value v)/m.mass := by
    have hh := Real.sqrt_pos.mpr hv
    unfold Xweight
    field_simp
    nlinarith only [Real.sq_sqrt hv.le]
  rw [projectionRow, abs_mul, abs_of_pos (mul_pos hx (div_pos hv hm)), abs_mul, abs_of_pos hp, hy]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h v w) hp.le)
    (by positivity)).trans ?_
  have hh := mul_le_mul (hb v) (hb w) (by positivity) hB.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (div_pos hD hm).le) (sq_nonneg _))
  rw [gaussian, Xweight, inv_div, poly_eq, show (2:ℝ)/2 = 1 by norm_num, Real.rpow_one]
  have he : 0 < 1+‖w‖^2 := by positivity
  exact le_of_eq (by field_simp)

theorem projection_integrable (m : Maxwell) (v : Velocity) :
    Integrable (projectionRow m v) := by
  obtain ⟨C,_,h⟩ := projection_dom m
  refine (vel_int.const_mul C).mono' ?_ (ae_of_all _ (h v))
  exact ((projection_meas m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

def tail (C R : ℝ) (w : Velocity) := if R < ‖w‖ then C * (1/poly 2 w)^2 else 0

theorem tail_small {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ R > (0:ℝ), Integrable (tail C R) ∧ (∫ w, tail C R w) ≤ δ := by
  have hm (R : ℝ) : Measurable (tail C R) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id.norm) (by fun_prop) measurable_const
  have hb (R : ℝ) (w : Velocity) : ‖tail C R w‖ ≤ C * (1/poly 2 w)^2 := by
    unfold tail
    rw [Real.norm_eq_abs]
    split
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity
  have ht : Tendsto (fun n : ℕ => ∫ w, tail C n w) atTop (𝓝 (∫ _w : Velocity, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n => tail C n) _
      (fun n => (hm n).aestronglyMeasurable) (vel_int.const_mul C)
      (fun n => ae_of_all _ (hb n)) ?_
    filter_upwards with w
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖w‖)] with n hn
    exact (ite_eq_right (not_lt.mpr hn)).symm
  rw [integral_zero] at ht
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (gt_mem_nhds hδ)).and
    (eventually_gt_atTop (0:ℕ))).exists
  exact ⟨n,by exact_mod_cast hn',(vel_int.const_mul C).mono' (hm n).aestronglyMeasurable
    (ae_of_all _ (hb n)), hn.le⟩

end
end ExactFluid.DampedCore
