-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingTrace

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Periodic collision maps on jointly measurable orbits. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


variable {q γ : ℝ} {m : Maxwell} {u v : Orbit} {d f k n : Representative}
    {M : Gas} (R : R1 q) (V : Frequency m)

def coll (f d : Representative) : Representative := fun r => Periodic.rawQ (f r) (d r)

theorem rep_meas_comp {α : Type*} [MeasurableSpace α] {t : α → ℝ} {p : α → Phase}
    (hf : Measurable (Function.uncurry f)) (ht : Measurable t) (hp : Measurable p) :
    Measurable (fun a => f (t a) (p a)) := hf.comp (ht.prodMk hp)

theorem coll_meas (hf : Measurable (Function.uncurry f)) (hd : Measurable (Function.uncurry d)) :
    Measurable (Function.uncurry (coll f d)) := by
  let : SFinite uniformSphere := MemoryPDE.sphere_sfinite
  have hm : Measurable (fun p : ℝ × Phase => f p.1 p.2) := hf
  have hn : Measurable (fun p : ℝ × Phase => d p.1 p.2) := hd
  have hr (g : Representative) (hg : Measurable (Function.uncurry g)) :
      Measurable (fun p : ℝ × Phase => collisionRate (fun w => g p.1 (p.2.1,w)) p.2.2) := by
    unfold collisionRate
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    refine Measurable.mul (by fun_prop) (rep_meas_comp hg (by fun_prop) (by fun_prop))
  have hg : Measurable (fun p : ℝ × Phase =>
      gain (fun w => f p.1 (p.2.1,w)) (fun w => d p.1 (p.2.1,w)) p.2.2) := by
    unfold gain
    apply Measurable.const_mul
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    apply MemoryPDE.integral_meas
    unfold Function.uncurry
    dsimp only
    refine Measurable.mul (by fun_prop) (Measurable.add (Measurable.mul ?_ ?_)
      (Measurable.mul ?_ ?_))
    · exact rep_meas_comp hf (by fun_prop) (by fun_prop)
    · exact rep_meas_comp hd (by fun_prop) (by fun_prop)
    · exact rep_meas_comp hd (by fun_prop) (by fun_prop)
    · exact rep_meas_comp hf (by fun_prop) (by fun_prop)
  exact hg.sub (((hm.mul (hr d hd)).add (hn.mul (hr f hf))).div_const _)

def pair (u v : Orbit) : Orbit := fun t => Periodic.Q R V (u t) (v t)

theorem coll_rep (hf : represents q u f) (hd : represents q v d) :
    SourceRep q m (pair R V u v) (coll f d) := by
  refine ⟨coll_meas hf.1 hd.1,fun t => ?_⟩
  exact (Periodic.Q_formula R V (hf.1.comp (measurable_const.prodMk measurable_id))
    (hd.1.comp (measurable_const.prodMk measurable_id)) (hf.2 t) (hd.2 t)).symm

theorem SourceRep.joint (hn : SourceRep q m u n) : Joint u := by
  refine ⟨fun p => n p.1 p.2 * poly q p.2.2 / nu m p.2.2,
    (hn.1.mul ((measurable_poly q).comp measurable_snd.snd)).div
      ((measurable_nu m).comp measurable_snd.snd),fun t => ?_⟩
  filter_upwards [hn.2 t] with z hz
  have hp := poly_pos q z.2
  have hv := (MemoryPDE.frequency m).nu_pos z.2
  rw [hz]
  change nu m z.2 * (u t z / poly q z.2) * poly q z.2 / nu m z.2 = u t z
  field_simp

theorem Joint.pair (hu : Joint u) (hv : Joint v) : Joint (pair R V u v) := by
  obtain ⟨f,hf⟩ := hu.rep q
  obtain ⟨d,hd⟩ := hv.rep q
  exact (coll_rep R V hf hd).joint

theorem SourceRep.add (hn : SourceRep q m u n) (hk : SourceRep q m v k) :
    SourceRep q m (u+v) (n+k) := by
  refine ⟨hn.1.add hk.1,fun t => ?_⟩
  filter_upwards [hn.2 t,hk.2 t,Periodic.density_add q (u t) (v t)] with z hz hw he
  simp only [Pi.add_apply,hz,hw,Periodic.rhs,← he, mul_add]

theorem SourceRep.smul (hn : SourceRep q m u n) (c : ℝ) :
    SourceRep q m (c • u) (c • n) := by
  refine ⟨measurable_const.mul hn.1,fun t => ?_⟩
  filter_upwards [hn.2 t,Periodic.density_smul q c (u t)] with z hz he
  simp only [Pi.smul_apply,smul_eq_mul,hz,Periodic.rhs,← he,mul_left_comm]

theorem SourceRep.sub (hn : SourceRep q m u n) (hk : SourceRep q m v k) :
    SourceRep q m (u-v) (n-k) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hn.add (hk.smul (-1))

theorem rep_smul (hd : represents q u d) (c : ℝ) : represents q (c • u) (c • d) := by
  refine ⟨measurable_const.mul hd.1,fun t => ?_⟩
  filter_upwards [hd.2 t,Periodic.density_smul q c (u t)] with z hz he
  exact (congrArg (c * ·) hz).trans he

def bg (m : Maxwell) : Representative := fun _ p => m.value p.2
def constant (M : Gas) : Orbit := fun _ => M

theorem bg_rep (hM : equilibrium q m M) : represents q (constant M) (bg m) :=
  ⟨(MemoryPDE.measurable_maxwell _).comp measurable_snd.snd,fun _ => hM.mono fun _ he => he.symm⟩

def lin (m : Maxwell) (d : Representative) : Representative := (2:ℝ) • coll (bg m) d

theorem lin_trace (m : Maxwell) (d : Representative) :
    trace (lin m d) = Tracking.linearRhs m d := rfl

theorem lin_rep (hM : equilibrium q m M) (hd : represents q u d) :
    SourceRep q m ((2:ℝ) • pair R V (constant M) u) (lin m d) :=
  (coll_rep R V (bg_rep hM) hd).smul _

theorem shifted_Q (a : Box) (g h : Gas) :
    Periodic.Q R V (shift a g) (shift a h) = shift a (Periodic.Q R V g h) := by
  have hr (u : Gas) : (density q u ∘ origin a) =ᵐ[volume] density q (shift a u) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving u (origin_preserves a)] with z hz
    exact congrArg (· / poly q z.2) hz.symm
  have hm (u : Gas) := (Periodic.measurable_density q u).comp (origin_preserves a).measurable
  have hv := Periodic.Q_formula R V (hm g) (hm h) (hr g) (hr h)
  have hu := (origin_preserves a).quasiMeasurePreserving.ae (Periodic.Q_formula R V
    (Periodic.measurable_density q g) (Periodic.measurable_density q h) ae_eq_rfl ae_eq_rfl)
  apply Lp.ext
  filter_upwards [hv,hu,hr (Periodic.Q R V g h)] with z hz hw he
  apply (div_left_inj₀ (poly_pos q z.2).ne').mp
  apply mul_left_cancel₀ (V.nu_pos z.2).ne'
  exact hz.trans (hw.symm.trans (congrArg (nu m z.2 * ·) he))

theorem shift_smul (a : Box) (c : ℝ) (g : Gas) :
    shift a (c • g) = c • shift a g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (c • g) (origin_preserves a),
    Lp.coeFn_compMeasurePreserving g (origin_preserves a),Lp.coeFn_smul c (shift a g),
    (origin_preserves a).quasiMeasurePreserving.ae (Lp.coeFn_smul c g)] with z h₁ h₂ h₃ h₄
  exact h₁.trans (h₄.trans ((congrArg (c * ·) h₂.symm).trans h₃.symm))

theorem pair_symm (u v : Orbit) : pair R V u v = pair R V v u :=
  funext fun t => Periodic.Qfield_symm R V (u t) (v t)

theorem app_add (a b : Gas →L[ℝ] Gas) (x : Gas) : (a+b) x = a x + b x := rfl
theorem app_sub (a b : Gas →L[ℝ] Gas) (x : Gas) : (a-b) x = a x - b x := rfl

theorem pair_sub (u v w : Orbit) : pair R V (u-v) w = pair R V u w - pair R V v w := by
  funext t
  simp only [pair,Pi.sub_apply,map_sub,app_sub]

theorem pair_expand (u v : Orbit) :
    pair R V (u+v) (u+v) - pair R V u u =
      (2:ℝ) • pair R V u v + pair R V v v := by
  funext t
  have he : Periodic.Q R V (v t) (u t) = Periodic.Q R V (u t) (v t) :=
    Periodic.Qfield_symm R V _ _
  simp only [pair,Pi.add_apply,Pi.sub_apply,map_add,app_add,he,
    two_smul]
  abel

def cross (F : Orbit) (M : Gas) (u : Orbit) :=
  (2:ℝ) • pair R V (F - constant M) u

theorem remainder (hM : equilibrium q m M) (F u : Orbit) (s : ℝ≥0) (a : Box)
    (hf : represents q (translate a (tailOrbit F s)) f)
    (hd : represents q (translate a (tailOrbit u s)) d) :
    source q m s a (cross R V F M u + pair R V u u)
      (rhs (f+d) - rhs f - Tracking.linearRhs m d) := by
  let f₀ := translate a (tailOrbit F s)
  let d₀ := translate a (tailOrbit u s)
  have h := ((coll_rep R V (hf.add hd) (hf.add hd)).sub (coll_rep R V hf hf)).sub
    (lin_rep R V hM hd)
  rw [pair_expand] at h
  have he : translate a (tailOrbit (cross R V F M u + pair R V u u) s) =
      (2:ℝ) • pair R V f₀ d₀ + pair R V d₀ d₀ - (2:ℝ) • pair R V (constant M) d₀ := by
    funext t
    simp only [cross,pair_sub,translate,tailOrbit,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      f₀,d₀,map_add,shift_smul,map_sub]
    simp only [pair,translate,tailOrbit,← shifted_Q,constant,Manifold.equilibrium_shift hM,smul_sub]
    abel
  rw [source,he]
  exact ⟨_,h,rfl⟩

end
end ExactFluid.TrackingSpace
