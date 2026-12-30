-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositiveGain

@[expose] public section

noncomputable section
namespace ExactFluid.PositiveFlow

open MeasureTheory Set Filter Topology ExactFluid.Graph ExactFluid.Manifold
open scoped NNReal ENNReal RealInnerProductSpace
open SlowGas (flow Rep flow_preserves)

variable {q a b c s t : ℝ} {m : Maxwell} {M : Gas}
variable {u v w H K : ℝ → Gas}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {r : Rates} {R d τ T : ℝ}
variable {L : Dynamics r P Gas}

namespace Model
variable {A : Model q m M i P r}


/-! ## Construction of the weighted operators on the torus
A velocity operator is applied separately on each
spatial slice. No Bochner measurability of an L∞-valued slice is required. -/

open MemoryPDE (R1 Weighted nu frequency poly poly_pos)

abbrev VFun := Velocity → ℝ
abbrev Op := VFun → VFun → VFun

def raw (B : Op) (f g : Phase → ℝ) (z : Phase) :=
  B (fun v => f (z.1,v)) (fun v => g (z.1,v)) z.2

structure VelocityBound (q : ℝ) (B : Op) where
  C : ℝ
  pos : 0 < C
  meas : ∀ {f g : Phase → ℝ}, Measurable f → Measurable g → Measurable (raw B f g)
  bound : ∀ {f g : VFun} {a b}, 0 ≤ a → 0 ≤ b → Weighted q a f → Weighted q b g →
    ∀ᵐ v, |B f g v| * poly q v ≤ C*a*b*bracket v
  congr : ∀ {f g f' g' : VFun} {a b}, Weighted q a f → Weighted q b g →
    Weighted q a f' → Weighted q b g' → f =ᵐ[volume] f' → g =ᵐ[volume] g' →
    B f g =ᵐ[volume] B f' g'
  addL : ∀ {f g k : VFun} {a b c}, Weighted q a f → Weighted q b g → Weighted q c k →
    B (f+g) k =ᵐ[volume] B f k + B g k
  addR : ∀ {f g k : VFun} {a b c}, Weighted q a f → Weighted q b g → Weighted q c k →
    B k (f+g) =ᵐ[volume] B k f + B k g
  mulL : ∀ (f g : VFun) (c : ℝ) v, B (c • f) g v = c * B f g v
  mulR : ∀ (f g : VFun) (c : ℝ) v, B f (c • g) v = c * B f g v

namespace VelocityBound
variable {B : Op} (W : VelocityBound q B)

def star (q : ℝ) (m : Maxwell) (B : Op) (f g : Phase → ℝ) (z : Phase) :=
  raw B f g z * poly q z.2 / nu m z.2

include W in
theorem measurable {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (star q m B f g) :=
  ((W.meas hf hg).mul ((MemoryPDE.measurable_poly q).comp measurable_snd)).div
    ((MemoryPDE.measurable_nu m).comp measurable_snd)

theorem estimate (m : Maxwell) (x y : Gas) :
    ∀ᵐ z, ‖star q m B (density q x) (density q y) z‖ ≤ W.C / (frequency m).c * ‖x‖ * ‖y‖ := by
  have hm := W.measurable (m := m) (SlowGas.measurable_density q x) (SlowGas.measurable_density q y)
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    ‖star q m B (density q x) (density q y) z‖ ≤ W.C / (frequency m).c * ‖x‖ * ‖y‖)
    (measurableSet_le hm.norm measurable_const)).mpr ?_
  filter_upwards [slices q x,slices q y] with p hp hq
  filter_upwards [W.bound (norm_nonneg _) (norm_nonneg _) hp hq] with v hv
  simp only [star, raw, Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (poly_pos _ _),
    abs_of_pos ((frequency m).nu_pos v)]
  apply (div_le_iff₀ ((frequency m).nu_pos v)).mpr
  refine hv.trans ?_
  have hc := (frequency m).pos
  have hC := W.pos
  calc
    _ = W.C / (frequency m).c * ‖x‖ * ‖y‖ * ((frequency m).c * bracket v) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((frequency m).lower v) (by positivity)

def op (m : Maxwell) (x y : Gas) : Gas :=
  (memLp_top_of_bound (W.measurable (SlowGas.measurable_density q x)
    (SlowGas.measurable_density q y)).aestronglyMeasurable _ (W.estimate m x y)).toLp _

theorem op_eq (m : Maxwell) (x y : Gas) :
    ⇑(W.op m x y) =ᵐ[volume] star q m B (density q x) (density q y) :=
  MemLp.coeFn_toLp _

theorem weighted {x : Gas} {f : Phase → ℝ} (hf : Measurable f)
    (he : f =ᵐ[volume] density q x) : ∀ᵐ p : Box, Weighted q ‖x‖ (fun v => f (p,v)) := by
  filter_upwards [slices q x,Measure.ae_ae_of_ae_prod he] with p hp hp'
  refine ⟨hf.comp (measurable_const.prodMk measurable_id),?_⟩
  filter_upwards [hp.2,hp'] with v hv hv'
  rw [hv']
  exact hv

theorem formula {x y : Gas} {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] density q x) (hh : g =ᵐ[volume] density q y) :
    ⇑(W.op m x y) =ᵐ[volume] star q m B f g := by
  refine (W.op_eq m x y).trans ?_
  have h₁ := W.measurable (m := m) (SlowGas.measurable_density q x) (SlowGas.measurable_density q y)
  have h₂ := W.measurable (m := m) hf hg
  refine (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    star q m B (density q x) (density q y) z = star q m B f g z)
    (measurableSet_eq_fun h₁ h₂)).mpr ?_
  filter_upwards [slices q x,slices q y,weighted hf he,weighted hg hh,
    Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod hh] with p h₁ h₂ h₃ h₄ h₅ h₆
  filter_upwards [W.congr h₁ h₂ h₃ h₄ (EventuallyEq.symm h₅) (EventuallyEq.symm h₆)] with v hv
  simp only [star,raw,hv]

include W in
theorem add (x y z : Gas) :
    raw B (density q x + density q y) (density q z) =ᵐ[volume]
      raw B (density q x) (density q z) + raw B (density q y) (density q z) ∧
    raw B (density q z) (density q x + density q y) =ᵐ[volume]
      raw B (density q z) (density q x) + raw B (density q z) (density q y) := by
  have h₁ := SlowGas.measurable_density q x
  have h₂ := SlowGas.measurable_density q y
  have h₃ := SlowGas.measurable_density q z
  constructor
  · refine (Measure.ae_prod_iff_ae_ae (p := fun w : Phase =>
      raw B (density q x + density q y) (density q z) w =
      (raw B (density q x) (density q z) + raw B (density q y) (density q z)) w)
      (measurableSet_eq_fun (W.meas (h₁.add h₂) h₃) ((W.meas h₁ h₃).add (W.meas h₂ h₃)))).mpr ?_
    filter_upwards [slices q x,slices q y,slices q z] with p hp hq hr using W.addL hp hq hr
  · refine (Measure.ae_prod_iff_ae_ae (p := fun w : Phase =>
      raw B (density q z) (density q x + density q y) w =
      (raw B (density q z) (density q x) + raw B (density q z) (density q y)) w)
      (measurableSet_eq_fun (W.meas h₃ (h₁.add h₂)) ((W.meas h₃ h₁).add (W.meas h₃ h₂)))).mpr ?_
    filter_upwards [slices q x,slices q y,slices q z] with p hp hq hr using W.addR hp hq hr


theorem plus (x y : Gas) :
    density q x + density q y =ᵐ[volume] density q (x+y) :=
  EventuallyEq.symm (SlowGas.density_add _ _ _)

theorem scale (c : ℝ) (x : Gas) :
    c • density q x =ᵐ[volume] density q (c • x) := by
  filter_upwards [Lp.coeFn_smul c x] with z hz
  simp only [density,hz,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

theorem bilinear (m : Maxwell) :
    IsBoundedBilinearMap ℝ (fun p : Gas × Gas => W.op m p.1 p.2) where
  add_left := by
    intro x y z
    apply Lp.ext
    filter_upwards [W.formula (m := m)
      ((SlowGas.measurable_density q x).add (SlowGas.measurable_density q y))
      (SlowGas.measurable_density q z) (plus x y) ae_eq_rfl,
      W.op_eq m x z,W.op_eq m y z,Lp.coeFn_add (W.op m x z) (W.op m y z),(W.add x y z).1]
      with p hp hx hy hs he
    simp only [hp,hs,Pi.add_apply,hx,hy,star,he,add_mul,add_div]
  add_right := by
    intro z x y
    apply Lp.ext
    filter_upwards [W.formula (m := m) (SlowGas.measurable_density q z)
      ((SlowGas.measurable_density q x).add (SlowGas.measurable_density q y))
      ae_eq_rfl (plus x y),W.op_eq m z x,W.op_eq m z y,
      Lp.coeFn_add (W.op m z x) (W.op m z y),(W.add x y z).2] with p hp hx hy hs he
    simp only [hp,hs,Pi.add_apply,hx,hy,star,he,add_mul,add_div]
  smul_left := by
    intro c x y
    apply Lp.ext
    filter_upwards [W.formula (m := m) ((SlowGas.measurable_density q x).const_smul c)
      (SlowGas.measurable_density q y) (scale c x) ae_eq_rfl,
      W.op_eq m x y,Lp.coeFn_smul c (W.op m x y)] with p hp hx hs
    rw [hp,hs,Pi.smul_apply,hx]
    let f := fun v => density q x (p.1,v)
    let g := fun v => density q y (p.1,v)
    change B (c • f) g p.2 * _ / _ = c * (B f g p.2 * _ / _)
    rw [W.mulL,mul_assoc,mul_div_assoc]
  smul_right := by
    intro c x y
    apply Lp.ext
    filter_upwards [W.formula (m := m) (SlowGas.measurable_density q x)
      ((SlowGas.measurable_density q y).const_smul c) ae_eq_rfl (scale c y),
      W.op_eq m x y,Lp.coeFn_smul c (W.op m x y)] with p hp hx hs
    rw [hp,hs,Pi.smul_apply,hx]
    let f := fun v => density q x (p.1,v)
    let g := fun v => density q y (p.1,v)
    change B f (c • g) p.2 * _ / _ = c * (B f g p.2 * _ / _)
    rw [W.mulR,mul_assoc,mul_div_assoc]
  bound := by
    have h := div_pos W.pos (frequency m).pos
    refine ⟨_,h,fun x y => ?_⟩
    apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [W.estimate m x y,W.op_eq m x y] with z hz he
    exact he.symm ▸ hz

def lift (m : Maxwell) : SlowGas.Quadratic := (W.bilinear m).toContinuousLinearMap

theorem lift_law {x y : Gas} {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[volume] density q x) (hh : g =ᵐ[volume] density q y) :
    ∀ᵐ z, rhs q m (W.lift m x y) z = raw B f g z := by
  filter_upwards [W.formula (m := m) hf hg he hh] with z hz
  change nu m z.2 * (W.op m x y z / poly q z.2) = _
  rw [hz,star]
  have hn := (frequency m).nu_pos z.2
  have hp := poly_pos q z.2
  field_simp

end VelocityBound


theorem raw_rate_meas {f : Phase → ℝ} (hf : Measurable f) :
    Measurable (fun z : Phase => collisionRate (fun v => f (z.1,v)) z.2) := by
  apply MemoryPDE.integral_meas
  exact (measurable_fst.snd.sub measurable_snd).norm.mul
    (hf.comp (measurable_fst.fst.prodMk measurable_snd))

theorem raw_collision_meas {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (raw collision f g) := by
  have hi := SlowGas.sphere_probability
  have h : Measurable (raw gain f g) := by
    unfold raw gain
    apply Measurable.mul measurable_const
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    apply MemoryPDE.integral_meas
    let X := (Phase × Velocity) × Direction
    have hv : Measurable (fun p : X => p.1.1.2) := measurable_fst.fst.snd
    have hw : Measurable (fun p : X => p.1.2) := measurable_fst.snd
    have hc := (hv.add hw).const_smul (1/2:ℝ)
    have hd := ((hv.sub hw).norm.div_const 2).smul (measurable_subtypeVal.comp measurable_snd)
    have hp := measurable_fst.fst.fst.prodMk (hc.add hd)
    have hm := measurable_fst.fst.fst.prodMk (hc.sub hd)
    exact (hv.sub hw).norm.mul
      (((hf.comp hp).mul (hg.comp hm)).add ((hg.comp hp).mul (hf.comp hm)))
  exact h.sub (((hf.mul (raw_rate_meas hg)).add (hg.mul (raw_rate_meas hf))).div_const 2)

def quadratic (B : R1 q) : VelocityBound q collision where
  C := B.C
  pos := B.pos
  meas := raw_collision_meas
  bound := fun _ _ hf hg => (B.bound hf hg).mono fun _ h => h.2
  congr := fun hf hg hf' hg' he hh => B.congr hf hf' hg hg' he hh
  addL := by
    intro f g k a b c hf hg hk
    filter_upwards [B.bound hf hk,B.bound hg hk] with v hv hw
    exact MemoryPDE.collision_add_left hv.1 hw.1
  addR := by
    intro f g k a b c hf hg hk
    filter_upwards [B.bound hf hk,B.bound hg hk] with v hv hw
    rw [Pi.add_apply,MemoryPDE.collision_symm k,MemoryPDE.collision_add_left hv.1 hw.1,
      MemoryPDE.collision_symm f,MemoryPDE.collision_symm g]
  mulL := fun f g c v => MemoryPDE.collision_smul_left f g v c
  mulR := by
    intro f g c v
    rw [MemoryPDE.collision_symm, MemoryPDE.collision_smul_left,MemoryPDE.collision_symm]

def lossOp (f g : VFun) (v : Velocity) := collisionRate f v * g v

def lossConst (q : ℝ) := 2 * (∫ w, MemoryPDE.momentMajorant q w) + 1

theorem moment_nn (q : ℝ) : 0 ≤ ∫ w, MemoryPDE.momentMajorant q w :=
  integral_nonneg fun _ => by unfold MemoryPDE.momentMajorant; positivity

def lossEstimate (B : R1 q) : VelocityBound q lossOp where
  C := lossConst q
  pos := by unfold lossConst; have := moment_nn q; positivity
  meas := fun hf hg => (raw_rate_meas hf).mul hg
  bound := by
    intro f g a b ha hb hf hg
    filter_upwards [hg.2] with v hv
    have h₁ : 1 ≤ bracket v := by
      unfold bracket
      exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])
    have h₂ : ‖v‖ ≤ bracket v := by
      apply Real.le_sqrt_of_sq_le
      linarith
    have hr := MemoryPDE.moment_bound (k := fun w => ‖v-w‖) hf B.exponent
      (D := 1+‖v‖) (by positivity) (by
        intro w
        rw [abs_norm]
        exact (norm_sub_le _ _).trans (by
          nlinarith [sq_nonneg (‖w‖-1),norm_nonneg w,mul_nonneg (norm_nonneg v) (sq_nonneg ‖w‖)]))
    unfold lossOp collisionRate
    rw [abs_mul,mul_assoc]
    refine (mul_le_mul hr hv (by have := poly_pos q v; positivity)
      (by have := moment_nn q; positivity)).trans ?_
    have hn := moment_nn q
    calc
      _ ≤ 2 * bracket v * a * (∫ w, MemoryPDE.momentMajorant q w) * b := by
        gcongr
        linarith
      _ ≤ _ := by
        unfold lossConst
        have := mul_nonneg (mul_nonneg ha hb) (bracket_pos v).le
        linarith
  congr := by
    intro f g f' g' a b _ _ _ _ he hh
    filter_upwards [hh] with v hv
    have hr : collisionRate f v = collisionRate f' v := by
      apply integral_congr_ae
      filter_upwards [he] with w hw using congrArg (‖v-w‖ * ·) hw
    rw [lossOp,lossOp,hr,hv]
  addL := by
    intro f g k a b c hf hg _
    filter_upwards with v
    simp only [lossOp,collisionRate,Pi.add_apply,mul_add]
    rw [integral_add (hf.loss B.exponent v) (hg.loss B.exponent v),add_mul]
  addR := by
    intro f g k _ _ _ _ _ _
    filter_upwards with v
    simp only [lossOp,Pi.add_apply,mul_add]
  mulL := by
    intro f g c v
    simp only [lossOp,collisionRate,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm ‖v - _‖ c]
    rw [integral_const_mul,mul_assoc]
  mulR := by
    intro f g c v
    simp only [lossOp,Pi.smul_apply,smul_eq_mul,mul_left_comm]


theorem j_bound (m : Maxwell) (f : Gas) :
    ∀ᵐ z : Phase, ‖f z / nu m z.2‖ ≤ (frequency m).c⁻¹ * ‖f‖ := by
  filter_upwards [gas_le f] with z hz
  have hν := (frequency m).nu_pos z.2
  rw [norm_div,Real.norm_of_nonneg hν.le,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hz hν.le).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (frequency m).pos ((frequency m).min_rate _))

def embed (m : Maxwell) (f : Gas) : Gas :=
  (memLp_top_of_bound ((Lp.stronglyMeasurable f).measurable.div
    ((MemoryPDE.measurable_nu m).comp measurable_snd)).aestronglyMeasurable _ (j_bound m f)).toLp _

theorem embed_eq (m : Maxwell) (f : Gas) : ∀ᵐ z, embed m f z = f z / nu m z.2 :=
  MemLp.coeFn_toLp _

def inclLin (m : Maxwell) : Gas →ₗ[ℝ] Gas where
  toFun := embed m
  map_add' u v := by
    apply Lp.ext
    filter_upwards [embed_eq m (u+v),embed_eq m u,embed_eq m v,Lp.coeFn_add u v,
      Lp.coeFn_add (embed m u) (embed m v)] with z he hu hv h h'
    simp only [he,h',hu,hv,h,Pi.add_apply,add_div]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [embed_eq m (c • u),embed_eq m u,Lp.coeFn_smul c u,
      Lp.coeFn_smul c (embed m u)] with z he hu h h'
    simp only [RingHom.id_apply,he,h',hu,h,Pi.smul_apply,smul_eq_mul,mul_div_assoc]

def inclusion (m : Maxwell) : Gas →L[ℝ] Gas :=
  (inclLin m).mkContinuous (frequency m).c⁻¹ fun u => by
    have := (frequency m).pos
    apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [embed_eq m u,j_bound m u] with z hz hb
    change ‖embed m u z‖ ≤ _
    rwa [hz]

theorem inclusion_law (q : ℝ) (m : Maxwell) (f : Gas) :
    ∀ᵐ z, rhs q m (inclusion m f) z = density q f z := by
  filter_upwards [embed_eq m f] with z hz
  change nu m z.2 * (embed m f z / poly q z.2) = f z / poly q z.2
  rw [hz,← mul_div_assoc,mul_div_cancel₀ _ ((frequency m).nu_pos _).ne']

/-- Manufacture all three continuous operators from the velocity estimate.
The input coefficient is κ times the smooth scalar cutoff on slow states. -/
def gas (B : R1 q) (hM : equilibrium q m M) (hi : ∀ x, P (i x) = x)
    (θ : E → ℝ) (κ : ℝ) (hr : ∀ x, θ x ∈ Icc 0 κ)
    (hoff : ∀ x, ‖x‖ ≤ r.δ → θ x = 0) (hon : ∀ x, 2*r.δ ≤ ‖x‖ → θ x = κ)
    (hlip : ∀ x y, dist (θ x) (θ y) ≤ r.K * dist x y) : Model q m M i P r where
  Q := (quadratic B).lift m
  D := (lossEstimate B).lift m
  J := inclusion m
  θ := θ
  κ := κ
  eq := hM
  retract := hi
  collisionLaw _ _ hf he := (quadratic B).lift_law hf hf he he
  lossLaw g y := (lossEstimate B).lift_law (SlowGas.measurable_density q g)
    (SlowGas.measurable_density q y) ae_eq_rfl ae_eq_rfl
  incl := inclusion_law q m
  range := hr
  off := hoff
  on := hon
  lip := hlip


end Model
end ExactFluid.PositiveFlow
end
