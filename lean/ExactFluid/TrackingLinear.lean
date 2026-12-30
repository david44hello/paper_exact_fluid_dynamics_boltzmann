-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.TrackingCollision

@[expose] public section
namespace ExactFluid.TrackingSpace

/-! Version 1.00. Linearity and boundedness from the raw boundary problem. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE (nu poly poly_pos measurable_poly measurable_nu R1 Frequency)
open OuterCutoff


variable {q γ C : ℝ} {m : Maxwell} {u v N D : Orbit} {M : Gas}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} (R : R1 q) (V : Frequency m)

theorem Mild.joint (h : Mild m q N u) : Joint u := by
  obtain ⟨d,_,hd,_⟩ := h
  exact joint_of_rep hd

theorem replace_trace {f n k : Representative} (hn : SourceRep q m N n)
    (hk : SourceRep q m N k) (hi : integrates f (trace n)) : integrates f (trace k) := by
  apply integrates_congr hi
  apply trace_ae hn.1 hk.1
  intro t
  filter_upwards [hn.2 t,hk.2 t] with z h h'
  exact h.trans h'.symm

include R V in
theorem Mild.add (hM : equilibrium q m M) (hu : Mild m q N u) (hv : Mild m q D v) :
    Mild m q (N+D) (u+v) := by
  obtain ⟨d,n,hd,hn,hi⟩ := hu
  obtain ⟨e,k,he,hk,hj⟩ := hv
  have h₁ := ((lin_rep R V hM hd).add hn).add ((lin_rep R V hM he).add hk)
  have h₂ := (lin_rep R V hM (hd.add he)).add (hn.add hk)
  have h : (2:ℝ) • pair R V (constant M) (u+v) + (N+D) =
      ((2:ℝ) • pair R V (constant M) u + N) + ((2:ℝ) • pair R V (constant M) v + D) := by
    funext t
    simp only [Pi.add_apply,Pi.smul_apply,pair,map_add,smul_add]
    abel
  rw [h] at h₂
  exact ⟨d+e,n+k,hd.add he,hn.add hk,replace_trace h₁ h₂ (hi.add hj)⟩

theorem integrates_smul {d : Representative} {J : Phase → ℝ → ℝ} (c : ℝ)
    (hi : integrates d J) : integrates (c • d) (c • J) := by
  filter_upwards [hi] with z hz
  intro T
  refine ⟨(hz T).1.const_mul c,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,(hz T).2,intervalIntegral.integral_const_mul,mul_add]

include R V in
theorem Mild.smul (hM : equilibrium q m M) (hu : Mild m q N u) (c : ℝ) :
    Mild m q (c • N) (c • u) := by
  obtain ⟨d,n,hd,hn,hi⟩ := hu
  have h₁ := ((lin_rep R V hM hd).add hn).smul c
  have h₂ := (lin_rep R V hM (rep_smul hd c)).add (hn.smul c)
  have h : (2:ℝ) • pair R V (constant M) (c • u) + c • N =
      c • ((2:ℝ) • pair R V (constant M) u + N) := by
    funext t
    simp only [Pi.add_apply,Pi.smul_apply,pair,map_smul,smul_add,smul_comm c (2:ℝ)]
  rw [h] at h₂
  exact ⟨c • d,c • n,rep_smul hd c,hn.smul c,replace_trace h₁ h₂ (integrates_smul c hi)⟩

theorem fast_add (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (a b : Gas) :
    Tracking.fast i P (a+b) = Tracking.fast i P a + Tracking.fast i P b := by
  simp only [Tracking.fast,map_add]
  abel

theorem fast_smul (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (c : ℝ) (a : Gas) :
    Tracking.fast i P (c • a) = c • Tracking.fast i P a := by
  simp only [Tracking.fast,map_smul,smul_sub]

namespace LinearSolver

variable (L : LinearSolver m q γ i P C)

include L in
theorem solves (y : Path) (b : Gas) :
    ∃ x : Path, Mild m q (orbit γ y) (orbit γ x) ∧
      Tracking.fast i P (eval γ 0 x) = Tracking.fast i P b ∧ ‖x‖ ≤ C * (‖y‖ + ‖b‖) := by
  obtain ⟨u,hu,he,hb⟩ := L.exists_bound _ _ (joint γ y) (weighted γ y) b
  have hx : orbit γ (pack hu.joint hb) = u := funext fun t => eval_pack _ _ t
  exact ⟨pack hu.joint hb,hx.symm ▸ hu,by rw [eval_pack,he],norm_pack _ _⟩

def solve (y : Path) (b : Gas) : Path := (L.solves y b).choose

theorem mild (y : Path) (b : Gas) :
    Mild m q (orbit γ y) (orbit γ (L.solve y b)) := (L.solves y b).choose_spec.1

theorem initial (y : Path) (b : Gas) :
    Tracking.fast i P (eval γ 0 (L.solve y b)) = Tracking.fast i P b :=
  (L.solves y b).choose_spec.2.1

theorem estimate (y : Path) (b : Gas) : ‖L.solve y b‖ ≤ C * (‖y‖ + ‖b‖) :=
  (L.solves y b).choose_spec.2.2

theorem eq_solve {x y : Path} {b : Gas} (h : Mild m q (orbit γ y) (orbit γ x))
    (he : Tracking.fast i P (eval γ 0 x) = Tracking.fast i P b) : x = L.solve y b := by
  apply ext γ
  have hf := L.unique h (L.mild y b) (he.trans (L.initial y b).symm)
    ⟨_,weighted _ _⟩ ⟨_,weighted _ _⟩
  exact fun t => congrFun hf t

variable (hM : equilibrium q m M)

include R V hM in
theorem solve_add (x y : Path) (a b : Gas) :
    L.solve (x+y) (a+b) = L.solve x a + L.solve y b := by
  symm
  apply L.eq_solve
  · rw [orbit_add,orbit_add]
    exact Mild.add R V hM (L.mild x a) (L.mild y b)
  · rw [map_add,fast_add,fast_add,L.initial,L.initial]

include R V hM in
theorem solve_smul (c : ℝ) (x : Path) (b : Gas) :
    L.solve (c • x) (c • b) = c • L.solve x b := by
  symm
  apply L.eq_solve
  · rw [orbit_smul,orbit_smul]
    exact Mild.smul R V hM (L.mild x b) _
  · rw [map_smul,fast_smul,fast_smul,L.initial]

def S : Path →L[ℝ] Path :=
  let A : Path →ₗ[ℝ] Path := {
    toFun := fun y => L.solve y 0
    map_add' := fun x y => by simpa using solve_add R V L hM x y 0 0
    map_smul' := fun c x => by simpa using solve_smul R V L hM c x 0 }
  A.mkContinuous C (fun y => by simpa only [norm_zero,zero_add,add_zero] using! L.estimate y 0)

def T : Gas →L[ℝ] Path :=
  let A : Gas →ₗ[ℝ] Path := {
    toFun := fun b => L.solve 0 b
    map_add' := fun a b => by simpa using solve_add R V L hM 0 0 a b
    map_smul' := fun c b => by simpa using solve_smul R V L hM c 0 b }
  A.mkContinuous C (fun b => by simpa only [norm_zero,zero_add,add_zero] using! L.estimate 0 b)

theorem S_norm : ‖S R V L hM‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ L.nonneg (fun y => by simpa only [norm_zero,zero_add,add_zero] using! L.estimate y 0)

theorem T_norm : ‖T R V L hM‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ L.nonneg (fun b => by simpa only [norm_zero,zero_add,add_zero] using! L.estimate 0 b)

theorem sum_eq (y : Path) (b : Gas) : S R V L hM y + T R V L hM b = L.solve y b := by
  change L.solve y 0 + L.solve 0 b = _
  rw [← solve_add R V L hM,add_zero,zero_add]

end LinearSolver

end
end ExactFluid.TrackingSpace
