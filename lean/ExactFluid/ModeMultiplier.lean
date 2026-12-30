-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.ModeEnergy
public import ExactFluid.MacroBound
public import ExactFluid.MemoryPDE

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ModeEnergy
open Fluid

variable (m : Maxwell)

def denom (v : Velocity) : ℝ := MemoryPDE.nu m v

theorem denominator (v : Velocity) : 0 < denom m v := (MemoryPDE.frequency m).nu_pos v

theorem multiplier_estimate (u : Parameter) (v : Velocity) :
    ‖multiplier u v‖ / denom m v ≤ (MemoryPDE.frequency m).c⁻¹ * (‖u.1‖ + ‖u.2‖) := by
  let C := (MemoryPDE.frequency m).c
  have hc : 0 < C := (MemoryPDE.frequency m).pos
  have hr : 1 ≤ bracket v := Real.one_le_sqrt.mpr (by nlinarith)
  have hv : ‖v‖ ≤ bracket v := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  have h₀ : ‖multiplier u v‖ ≤ (‖u.1‖ + ‖u.2‖) * bracket v := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,add_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) hr)
      ((norm_inner_le_norm (𝕜:=ℝ) u.2 v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  apply (div_le_iff₀ (denominator m v)).mpr
  have hh : C * bracket v ≤ denom m v := (MemoryPDE.frequency m).lower v
  refine h₀.trans ?_
  rw [mul_assoc,le_inv_mul_iff₀ hc]
  calc
    _ = (‖u.1‖ + ‖u.2‖) * (C * bracket v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

def product (u : Parameter) (x : H) (v : Velocity) : ℂ :=
  multiplier u v * x v / ↑(denom m v)

theorem product_estimate (u : Parameter) (x : H) (v : Velocity) :
    ‖product m u x v‖ ≤ ((MemoryPDE.frequency m).c⁻¹ * (‖u.1‖ + ‖u.2‖)) * ‖x v‖ := by
  unfold product
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (denominator m v).le,
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (multiplier_estimate m u v) (norm_nonneg _)

theorem product_mem (u : Parameter) (x : H) : MemLp (product m u x) 2 := by
  have hm : Measurable (denom m) := MemoryPDE.measurable_nu m
  apply (Lp.memLp x).of_le_mul _ (ae_of_all _ (product_estimate m u x))
  apply Measurable.aestronglyMeasurable
  have hx := (Lp.stronglyMeasurable x).measurable
  unfold product multiplier
  fun_prop

def act (u : Parameter) (x : H) : H := (product_mem m u x).toLp _

theorem act_ae (u : Parameter) (x : H) : act m u x =ᵐ[volume] product m u x :=
  (product_mem m u x).coeFn_toLp

theorem act_le (u : Parameter) (x : H) :
    ‖act m u x‖ ≤ ((MemoryPDE.frequency m).c⁻¹ * (‖u.1‖ + ‖u.2‖)) * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [act_ae m u x] with v hv
  rw [hv]
  exact product_estimate m u x v

theorem act_add (u : Parameter) (x y : H) :
    act m u (x+y) = act m u x + act m u y := by
  apply Lp.ext
  filter_upwards [act_ae m u (x+y),act_ae m u x,act_ae m u y,Lp.coeFn_add x y,
    Lp.coeFn_add (act m u x) (act m u y)] with v h hx hy hxy ha
  simp only [h,ha,Pi.add_apply,hx,hy,product,hxy,mul_add,add_div]

def macroReal (m : Maxwell) := (macroSpace m).restrictScalars ℝ

instance : FiniteDimensional ℝ (macroReal m) := by
  change FiniteDimensional ℝ (macroSpace m)
  exact Module.Finite.trans ℂ _

def partialAction (u : Parameter) : macroReal m →L[ℝ] H :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => act m u x
    map_add' := fun x y => act_add m u x y
    map_smul' := by
      intro a x
      apply Lp.ext
      filter_upwards [act_ae m u (a • (x:H)),act_ae m u x,Lp.coeFn_smul a (x:H),
        Lp.coeFn_smul a (act m u x)] with v h hx hsm ha
      simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,h,ha,Pi.smul_apply,hx,
        product,hsm,Complex.real_smul]
      ring }

def symbolAction : Parameter →L[ℝ] (macroReal m) →L[ℝ] H :=
  LinearMap.toContinuousLinearMap {
    toFun := partialAction m
    map_add' := by
      intro u v
      ext x : 1
      change act m (u+v) x = act m u x + act m v x
      apply Lp.ext
      filter_upwards [act_ae m (u+v) x,act_ae m u x,act_ae m v x,
        Lp.coeFn_add (act m u x) (act m v x)] with w h hu hv ha
      simp only [h,ha,Pi.add_apply,hu,hv,product,multiplier,Prod.fst_add,Prod.snd_add,inner_add_left]
      push_cast
      ring
    map_smul' := by
      intro a u
      ext x : 1
      change act m (a • u) x = a • act m u x
      apply Lp.ext
      filter_upwards [act_ae m (a • u) x,act_ae m u x,Lp.coeFn_smul a (act m u x)] with w h hu ha
      simp only [h,ha,Pi.smul_apply,hu,product,multiplier,Prod.smul_fst,Prod.smul_snd,
        real_inner_smul_left,Complex.real_smul]
      push_cast
      ring }

theorem uniform_macro :
    ∃ c > (0:ℝ), ∀ u : Parameter, ∀ ψ : H, ψ ∈ macroSpace m →
      c * (‖u.1‖ + ‖u.2‖) * ‖ψ‖ ≤ ‖act m u ψ‖ := by
  have hν (v : Velocity) : 0 < denom m v ^ 2 := pow_pos (denominator m v) _
  have hA : multiplierAction (macroReal m) (fun v => denom m v ^ 2) (symbolAction m) := by
    intro u ψ
    filter_upwards [act_ae m u ψ] with v hv
    rw [Real.sqrt_sq (denominator m v).le]
    exact hv
  obtain ⟨c,hc,h⟩ := multiplier_lower (macroReal m) _ hν _ hA
  exact ⟨c,hc,fun u ψ hψ => h u ⟨ψ,hψ⟩⟩

end ModeEnergy

end ExactFluid
end
