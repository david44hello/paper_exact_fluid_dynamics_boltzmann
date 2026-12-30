-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.DampedTransport

@[expose] public section
namespace ExactFluid.DampedCore

/-! Version 1.00. Velocity coercivity and its use on individual time slices. -/
noncomputable section
open MeasureTheory Set Filter Topology MemoryPDE
open Memory (weight weight_pos weight_chain weight_self weight_le_one)
open scoped ENNReal RealInnerProductSpace


variable {m : Maxwell} {K : Kernel m} {γ : ℝ}

abbrev Profile := Velocity → ℝ

def macroX (m : Maxwell) (f : Profile) (v : Velocity) :=
  Xweight m v * localP m (fun w => gaussian m w * f w) v

def collisionEnergy (m : Maxwell) (f : Profile) (v : Velocity) :=
  (1 / poly 2 v)^2 * (nu m v * f v^2)

def gainEnergy (K : Kernel m) (f : Profile) (v : Velocity) :=
  (1 / poly 2 v)^2 * (f v * ∫ w, K.k v w * f w)

def macroEnergy (m : Maxwell) (f : Profile) :=
  ∫ v, (1 / poly 2 v)^2 * macroX m f v ^ 2

/-- The velocity-only inputs in Section 3. The last inequality
is Grad's microscopic gap written using K₁ = K − P, hence the subtracted
macroscopic power. The two constructions below use the projection norm
and the explicit moment pairing, respectively. The multiplier 1/⟨v⟩⁴ converts X coordinates to the
Gaussian quadratic form. No transport, solutions or rates occur here. -/
structure Grad (K : Kernel m) where
  c : ℝ
  C : ℝ
  power : Profile → ℝ
  nonneg : ∀ f, 0 ≤ power f
  gap_pos : 0 < c
  dim_pos : 0 < C
  estimates : ∀ f : Profile, Measurable f → (∃ A, ∀ v, |f v| ≤ A) →
    Integrable (collisionEnergy m f) →
    Integrable (collisionEnergy m (macroX m f)) ∧
    Integrable (collisionEnergy m (f - macroX m f)) ∧
    (∫ v, collisionEnergy m (macroX m f) v) ≤ C * power f ∧
    c * (∫ v, collisionEnergy m (f - macroX m f) v) ≤
      (∫ v, collisionEnergy m f v) - (∫ v, gainEnergy K f v) - power f

def Dissipative (K : Kernel m) (γ : ℝ) : Prop :=
  ∀ f : Profile, Measurable f → (∃ A, ∀ v, |f v| ≤ A) →
    Integrable (collisionEnergy m f) →
    (∫ v, gainEnergy K f v) ≤ (1-γ) * ∫ v, collisionEnergy m f v

theorem collisionEnergy_nonneg (m : Maxwell) (f : Profile) (v : Velocity) :
    0 ≤ collisionEnergy m f v :=
  mul_nonneg (sq_nonneg _) (mul_nonneg ((frequency m).nu_pos _).le (sq_nonneg _))

theorem Grad.coercive (H : Grad K) : ∃ γ > 0, γ < 1 ∧ Dissipative K γ := by
  obtain ⟨l,hl,h⟩ := LocalEnergy.coercive H.c H.C H.gap_pos H.dim_pos
  refine ⟨min l (1/2),lt_min hl (by norm_num),min_lt_of_right_lt (by norm_num),?_⟩
  intro f hf hb hi
  obtain ⟨iP,iM,hP,hM⟩ := H.estimates f hf hb hi
  have hsplit : (∫ v, collisionEnergy m f v) ≤
      2 * ((∫ v, collisionEnergy m (f - macroX m f) v) +
        ∫ v, collisionEnergy m (macroX m f) v) := by
    rw [← integral_add iM iP, ← integral_const_mul]
    refine integral_mono hi ((iM.add iP).const_mul _) (fun v => ?_)
    simp only [collisionEnergy, Pi.sub_apply]
    have hv := (frequency m).nu_pos v
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg (1/poly 2 v)) hv.le)
      (sq_nonneg (f v - 2 * macroX m f v))]
  have hd := h _ _ _ _ _ (integral_nonneg (collisionEnergy_nonneg _ _))
    (H.nonneg f) hsplit hP hM
  have hle := mul_le_mul_of_nonneg_right (min_le_left l (1/2))
    (integral_nonneg (μ := volume) (collisionEnergy_nonneg m f))
  linarith only [hd,hle]

def work (K : Kernel m) (ε l s : ℝ) (x : Velocity) (g : Density) (p : Point) :=
  2*(Real.exp (2*l*s) * (ρ ε p)^2) *
    (g (x+p.1,p.2) * gainX K g (x+p.1,p.2))

def drag (m : Maxwell) (γ ε l s : ℝ) (x : Velocity) (g : Density) (p : Point) :=
  2*(1-γ)*(Real.exp (2*l*s) * (ρ ε p)^2) *
    (nu m p.2 * g (x+p.1,p.2)^2)

/-- Integrate the velocity gap at fixed spatial point, whenever the
frequency integral is finite. This will hold for almost every time. -/
theorem slice_gap (hγ : γ < 1) (H : Dissipative K γ) (ε l s : ℝ) (x : Velocity)
    {g : Density} (hg : Measurable g) {A : ℝ} (hb : ∀ z, |g z| ≤ A)
    (ij : Integrable (work K ε l s x g)) (id : Integrable (drag m γ ε l s x g)) :
    (∫ p, work K ε l s x g p) ≤ ∫ p, drag m γ ε l s x g p := by
  refine (integral_prod _ ij).trans_le (le_trans ?_ (integral_prod _ id).symm.le)
  refine integral_mono_ae ij.integral_prod_left id.integral_prod_left ?_
  filter_upwards [id.prod_right_ae] with y hy
  let f := fun v => g (x+y,v)
  let b := 2*Real.exp (2*l*s)*Real.exp (-ε * ‖y‖)^2
  have hb' : 0 < b := by unfold b; positivity
  have hf : Measurable f := hg.comp (measurable_const.prodMk measurable_id)
  have hw : (fun v => work K ε l s x g (y,v)) = fun v => b * gainEnergy K f v := by
    funext v
    simp only [work, gainX, gainEnergy, b, f, ρ]
    ring
  have hd : (fun v => drag m γ ε l s x g (y,v)) =
      fun v => (b * (1-γ)) * collisionEnergy m f v := by
    funext v
    simp only [drag, collisionEnergy, b, f, ρ]
    ring
  rw [hd] at hy
  have hi := (integrable_const_mul_iff
    (isUnit_iff_ne_zero.mpr (mul_pos hb' (sub_pos.mpr hγ)).ne') _).mp hy
  change (∫ v, work K ε l s x g (y,v)) ≤ ∫ v, drag m γ ε l s x g (y,v)
  rw [hw, hd, integral_const_mul, integral_const_mul, mul_assoc b (1-γ)]
  exact mul_le_mul_of_nonneg_left (H f hf ⟨A,fun v => hb _⟩ hi) hb'.le

end
end ExactFluid.DampedCore
