-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.MemoryPDE
public import ExactFluid.Fourier
public import ExactFluid.Conservation

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Primitive
open MemoryPDE MeasureTheory.Measure

abbrev Vector := Fin 5 → ℝ

def localFields (q : ℝ) (g : Gas) (x : Box) : Vector :=
  fun j => ∫ v : Velocity, invariantTest v j * density q g (x,v)

theorem density_meas (q : ℝ) (g : Gas) : Measurable (density q g) := by
  have := (Lp.stronglyMeasurable g).measurable
  unfold density bracket
  fun_prop

theorem fields_meas (q : ℝ) (g : Gas) : Measurable (localFields q g) := by
  apply Measurable.of_eval
  intro j
  exact (((Fluid.measurable_test j).comp measurable_snd).mul
    (density_meas q g)).stronglyMeasurable.integral_prod_right.measurable

theorem sliced (q : ℝ) (g : Gas) :
    ∀ᵐ x : Box, Weighted q ‖g‖ (fun v => density q g (x,v)) := by
  have hb := ae_ae_of_ae_prod (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
    (p := fun z => |density q g z| * bracket z.2 ^ q ≤ ‖g‖) (Conservation.density_bound q g)
  filter_upwards [hb] with x hx
  exact ⟨(density_meas q g).comp (measurable_const.prodMk measurable_id), hx⟩

def constant (q : ℝ) : ℝ := 1 + |∫ v : Velocity, momentMajorant q v|

theorem constant_pos (q : ℝ) : 0 < constant q := by unfold constant; positivity

variable {q : ℝ}

theorem fields_bound (hq : 6 < q) (g : Gas) :
    ∀ᵐ x, ‖localFields q g x‖ ≤ constant q * ‖g‖ := by
  filter_upwards [sliced q g] with x hx
  have hc := constant_pos q
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have ht : ∀ v : Velocity, |invariantTest v j| ≤ 1 * (1 + ‖v‖ ^ 2) :=
    fun v => by simpa using Fluid.bound_test v j
  have hb := moment_bound hx hq zero_le_one ht
  rw [one_mul,mul_comm] at hb
  rw [Real.norm_eq_abs]
  exact hb.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _))

theorem fields_sub (hq : 6 < q) (g h : Gas) :
    ∀ᵐ x, localFields q (g-h) x = localFields q g x - localFields q h x := by
  have hd := ae_ae_of_ae_prod (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
    (p := fun z => (g-h : Gas) z = (g-h : Phase → ℝ) z) (Lp.coeFn_sub g h)
  filter_upwards [sliced q g,sliced q h,hd] with x hx hy he
  funext j
  have hi (g : Gas) (h : Weighted q ‖g‖ (fun v => density q g (x,v))) :=
    h.integrable_mul hq (Fluid.measurable_test j) zero_le_one
      (fun v => by simpa using Fluid.bound_test v j)
  simp only [localFields,Pi.sub_apply]
  rw [← integral_sub (hi g hx) (hi h hy)]
  apply integral_congr_ae
  filter_upwards [he] with v hv
  simp only [density,hv,Pi.sub_apply,sub_div,mul_sub]

theorem fields_lipschitz (hq : 6 < q) (g h : Gas) :
    ∀ᵐ x, ‖localFields q g x - localFields q h x‖ ≤ constant q * ‖g-h‖ := by
  filter_upwards [fields_sub hq g h, fields_bound hq (g-h)] with x he hb
  rwa [← he]

theorem fields_equilibrium {m : Maxwell} {M : Gas} (hM : equilibrium q m M) :
    ∃ a : Vector, 0 < a 0 ∧ ∀ᵐ x, localFields q M x = a := by
  let a : Vector := fun j => ∫ v : Velocity, invariantTest v j * m.value v
  refine ⟨a,?_,?_⟩
  · have hm := (maxwell_weighted m (q:=7) (by norm_num)).choose_spec
    have hi := hm.integrable_mul (by norm_num) (measurable_const (a := (1:ℝ)))
      zero_le_one (by intro v; simp)
    have hi' : Integrable m.value := by simpa using hi
    have hc : Continuous m.value := by unfold Maxwell.value; fun_prop
    have hp := integral_pos_of_integrable_nonneg_ne_zero (x := (0:Velocity))
      hc hi' (fun v => (m.value_pos v).le) (m.value_pos _).ne'
    simpa [a,invariantTest] using hp
  · have he := ae_ae_of_ae_prod (μ := (volume : Measure Box)) (ν := (volume : Measure Velocity))
      (p := fun z => density q M z = m.value z.2) hM
    filter_upwards [he] with x hx
    funext j
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    rw [hv]

theorem integrated (hq : 6 < q) (g : Gas) (k : Wave) (j : Fin 5) :
    Fluid.momentAt q g k j =
      ∫ x, character k x * ↑(localFields q g x j) := by
  have hi : Integrable (fun z : Phase =>
      character k z.1 * (invariantTest z.2 j * density q g z : ℝ)) := by
    have hm := ((Fluid.measurable_test j).comp (measurable_snd (α:=Box))).mul (density_meas q g)
    apply (Conservation.integrable_major hq ‖g‖).mono'
      (Measurable.aestronglyMeasurable (by have := Fluid.char_measurable k; have := density_meas q g; have := Fluid.measurable_test j; fun_prop))
    filter_upwards [Conservation.density_bound q g] with z hz
    rw [norm_mul,Fluid.char_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    unfold Conservation.major
    rw [← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos (bracket_pos _) _),mul_assoc]
    have hb := (Fluid.bound_test z.2 j).trans ((le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 1+‖z.2‖ by simp)).trans (Fluid.cubic_bound _ (norm_nonneg z.2)))
    have := bracket_pos z.2
    exact (mul_le_mul hb hz (by positivity) (by positivity)).trans_eq (by ring)
  unfold Fluid.momentAt
  apply (integral_prod _ hi).trans
  apply integral_congr_ae
  filter_upwards with x
  unfold localFields
  rw [integral_const_mul,integral_complex_ofReal]

end Primitive

end ExactFluid
end
