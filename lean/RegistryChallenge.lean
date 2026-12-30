-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ExactFluid
abbrev Velocity := EuclideanSpace ℝ (Fin 3)
abbrev Box := Fin 3 → AddCircle (1 : ℝ)
abbrev State := Box × Velocity → ℝ
noncomputable def bracket (v : Velocity) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
abbrev Phase := Box × Velocity
abbrev Gas := Lp ℝ ∞ (volume : Measure Phase)
abbrev Orbit := ℝ≥0 → Gas
abbrev Direction := ↥(Metric.sphere (0 : Velocity) 1)
def uniformSphere : Measure Direction := let area := (volume : Measure Velocity).toSphere
  (area univ)⁻¹ • area
def density (q : ℝ) (g : Gas) (z : Phase) : ℝ := g z / (bracket z.2 ^ q)
def collisionRate (f : Velocity → ℝ) (v : Velocity) : ℝ := ∫ w, ‖v - w‖ * f w
def gain (g h : Velocity → ℝ) (v : Velocity) : ℝ := (1 / 2 : ℝ) * ∫ w : Velocity, ∫ σ : Direction,
    let c := (1 / 2 : ℝ) • (v + w)
    let d := (‖v - w‖ / 2) • σ.val
    ‖v - w‖ * (g (c + d) * h (c - d) + h (c + d) * g (c - d)) ∂uniformSphere
def collision (g h : Velocity → ℝ) (v : Velocity) : ℝ :=
  gain g h v - (g v * collisionRate h v + h v * collisionRate g v) / 2
structure Maxwell where
  mass : ℝ
  mean : Velocity
  temperature : ℝ
  mass_pos : 0 < mass
  temp_pos : 0 < temperature
def Maxwell.value (m : Maxwell) (v : Velocity) : ℝ :=
  m.mass / (2 * Real.pi * m.temperature) ^ (3 / 2 : ℝ) *
    Real.exp (-‖v - m.mean‖ ^ 2 / (2 * m.temperature))
theorem Maxwell.value_pos (m : Maxwell) (v : Velocity) : 0 < m.value v := by
  have := m.mass_pos
  have := m.temp_pos
  unfold Maxwell.value
  positivity
def equilibrium (q : ℝ) (m : Maxwell) (M : Gas) : Prop := ∀ᵐ z : Phase, density q M z = m.value z.2
def nonnegative (g : Gas) : Prop := ∀ᵐ z : Phase, 0 ≤ g z
def origin (a : Box) (z : Phase) : Phase := (a + z.1, z.2)
theorem origin_preserves (a : Box) : MeasurePreserving (origin a) volume volume := by
  have h : MeasurePreserving (fun x : Box => a + x) volume volume :=
    measurePreserving_pi (fun _ : Fin 3 => volume) (fun _ => volume)
      (f := fun j x => a j + x) (fun j => measurePreserving_add_left volume (a j))
  exact h.prod (MeasurePreserving.id (volume : Measure Velocity))
def shift (a : Box) : Gas →+ Gas := Lp.compMeasurePreserving _ (origin_preserves a)
def planar (F : Orbit) : Prop := ∀ a : Box, a 0 = 0 → ∀ t, shift a (F t) = F t
def travel (x : Box) (v : Velocity) (t : ℝ) : Box := fun j => x j + (↑(t * v j) : AddCircle (1 : ℝ))
def characteristic (q : ℝ) (F : Orbit) : Prop :=
  ∃ f : ℝ → Phase → ℝ, Measurable (Function.uncurry f) ∧
    (∀ t : ℝ≥0, ∀ᵐ z : Phase, f t z = density q (F t) z) ∧ ∀ᵐ z : Phase, ∀ T : ℝ≥0,
      let rhs := fun s : ℝ =>
        let fv := fun w => f s (travel z.1 z.2 s, w)
        collision fv fv z.2
      IntervalIntegrable rhs volume 0 T ∧
      f T (travel z.1 z.2 T, z.2) = f 0 z + ∫ s in (0 : ℝ)..T, rhs s
def tailOrbit (F : Orbit) (s : ℝ≥0) : Orbit := fun t => F (s + t)
def translate (a : Box) (F : Orbit) : Orbit := fun t => shift a (F t)
def solution (q : ℝ) (F : Orbit) : Prop := (∀ t, nonnegative (F t)) ∧
  (∀ T, ∃ C : ℝ, ∀ t ≤ T, ‖F t‖ ≤ C) ∧
  ∀ (s : ℝ≥0) (a : Box), characteristic q (translate a (tailOrbit F s))
def tracks (γ : ℝ) (F G : Orbit) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, Real.exp (γ * t) * dist (F t) (G t) ≤ C
def onGraph (S : Set Gas) (G : Orbit) : Prop := ∀ t, G t ∈ S
def partner (q γ : ℝ) (S : Set Gas) (F G : Orbit) : Prop := solution q G ∧ onGraph S G ∧ tracks γ F G
def trackingNear (q γ r : ℝ) (M : Gas) (S : Set Gas) : Prop :=
  ∀ F : Orbit, solution q F → dist (F 0) M < r → ∃! G, partner q γ S F G
def translationInvariant (S : Set Gas) : Prop := ∀ (a : Box) (g : Gas), g ∈ S → shift a g ∈ S
end ExactFluid
namespace ExactFluid.KernelGeometry
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal
abbrev V := EuclideanSpace ℝ (Fin 3)
def sep (v w : V) : ℝ := ‖v-w‖
def axial (v w : V) : ℝ := (‖w‖^2-‖v‖^2)/(2*sep v w)
end ExactFluid.KernelGeometry
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace HighFrequency
open KernelGeometry
def gradKernel (A B : ℝ) (v w : Velocity) : ℂ :=
  ↑(B * (1/sep v w * Real.exp (-(sep v w ^ 2)/8 - axial v w ^ 2/2)) -
    A * (sep v w * Real.exp (-(‖v‖^2+‖w‖^2)/4)))
end HighFrequency
end ExactFluid
namespace ExactFluid.Semigroup
open Set Filter Topology MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
structure IsContinuousSemigroup (T : ℝ → Module.End ℂ E) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T s (T t x)
  continuous : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)
variable {T : ℝ → Module.End ℂ E}
def generatorDomain (T : ℝ → Module.End ℂ E) : Submodule ℂ E where
  carrier := {x | DifferentiableWithinAt ℝ (fun t => T t x) (Ici 0) 0}
  zero_mem' := by
    simp only [mem_ofPred_eq, map_zero]
    exact differentiableWithinAt_const 0
  add_mem' := by
    intro x y hx hy
    simp only [mem_ofPred_eq, map_add] at *
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    simp only [mem_ofPred_eq, map_smul] at *
    exact hx.const_smul c
noncomputable def generator (T : ℝ → Module.End ℂ E) : E →ₗ.[ℂ] E where
  domain := generatorDomain T
  toFun :=
    { toFun := fun x => derivWithin (fun t => T t (x : E)) (Ici 0) 0
      map_add' := by
        intro x y
        simp only [Submodule.coe_add, map_add]
        exact derivWithin_fun_add (f := fun t => T t (x : E)) (g := fun t => T t (y : E))
          x.property y.property
      map_smul' := by
        intro c x
        simp only [Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
        exact derivWithin_fun_const_smul (f := fun t => T t (x : E)) c x.property }
end ExactFluid.Semigroup
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace HighFrequency
open KernelGeometry ExactFluid.Semigroup
abbrev Y₀ := Lp ℂ 2 (volume : Measure Velocity)
end HighFrequency
end ExactFluid
namespace ExactFluid.Frequency
open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace NNReal ENNReal
def unitMaxwell : Maxwell := ⟨1, 0, 1, by norm_num, by norm_num⟩
end ExactFluid.Frequency
namespace ExactFluid.Memory
open Set
open scoped NNReal
variable {I : Set ℝ} {X Y H : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
def pastSup (t : I) (a : I → ℝ) : ℝ := sSup (a '' {r | r.val ≤ t.val})
end ExactFluid.Memory
namespace ExactFluid.MemoryPDE
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
abbrev Point := Velocity × Velocity
abbrev Field := Lp ℝ ∞ (volume : Measure Point)
local notation "FunctionRep" => (ℝ × Point → ℝ)
structure Window (I : Set ℝ) : Prop where
  start : 0 ∈ I
  nonneg : ∀ t : I, 0 ≤ t.val
  past : ∀ t : I, Icc 0 t.val ⊆ I
  measurable : MeasurableSet I
variable {I : Set ℝ}
def Represents (u : I → Field) (f : FunctionRep) : Prop :=
  Measurable f ∧ ∀ t : I, ∀ᵐ z : Point, f (t.val, z) = u t z
def Joint (u : I → Field) : Prop := ∃ f, Represents u f
theorem joint_zero : Joint (0 : I → Field) := by
  refine ⟨fun _ => 0, measurable_const, fun t => ?_⟩
  exact (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Point))).symm
theorem Joint.add {u v : I → Field} (hu : Joint u) (hv : Joint v) : Joint (u + v) := by
  obtain ⟨f, hfm, hf⟩ := hu
  obtain ⟨g, hgm, hg⟩ := hv
  refine ⟨fun a => f a + g a, hfm.add hgm, fun t => ?_⟩
  filter_upwards [hf t, hg t, Lp.coeFn_add (u t) (v t)] with z hz hw ha
  exact (congrArg₂ (· + ·) hz hw).trans ha.symm
theorem Joint.smul {u : I → Field} (hu : Joint u) (c : ℝ) : Joint (c • u) := by
  obtain ⟨f, hfm, hf⟩ := hu
  refine ⟨fun a => c * f a, measurable_const.mul hfm, fun t => ?_⟩
  filter_upwards [hf t, Lp.coeFn_smul c (u t)] with z hz ha
  exact (congrArg (c * ·) hz).trans ha.symm
abbrev Bounded (I : Set ℝ) := lp (fun _ : I => Field) ∞
def paths (I : Set ℝ) : Submodule ℝ (Bounded I) where
  carrier := {u | Joint (fun t => u t)}
  zero_mem' := joint_zero
  add_mem' := fun {u v} hu hv => Joint.add (u := fun t => u t) (v := fun t => v t) hu hv
  smul_mem' := fun c u hu => Joint.smul (u := fun t => u t) hu c
abbrev Path (I : Set ℝ) := ↥(paths I)
def ev (t : I) : Path I →ₗ[ℝ] Field where
  toFun g := g.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem ev_le (t : I) (g : Path I) : ‖ev t g‖ ≤ ‖g‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero g.val t
theorem joint_ev (g : Path I) : Joint (fun t => ev t g) := g.property
def pathOf (u : I → Field) (hu : Joint u) {b : ℝ} (hb : ∀ t, ‖u t‖ ≤ b) : Path I :=
  ⟨⟨u, memℓp_infty_iff.mpr ⟨b, by rintro _ ⟨t, rfl⟩; exact hb t⟩⟩, hu⟩
def poly (q : ℝ) (v : Velocity) : ℝ := bracket v ^ q
def nu (m : Maxwell) := collisionRate m.value
def physical (q : ℝ) (g : Field) (z : Point) : ℝ := g z / poly q z.2
def StateRep (q : ℝ) (u : I → Field) (f : FunctionRep) : Prop :=
  Measurable f ∧ ∀ t : I, ∀ᵐ z : Point, f (t.val, z) = physical q (u t) z
def slice (f : FunctionRep) (a : ℝ × Point) (w : Velocity) := f (a.1, a.2.1, w)
def collide (f h : FunctionRep) (a : ℝ × Point) : ℝ := collision (slice f a) (slice h a) a.2.2
def background (m : Maxwell) (a : ℝ × Point) : ℝ := m.value a.2.2
def linearPart (m : Maxwell) (f : FunctionRep) (a : ℝ × Point) : ℝ := 2 * collide (background m) f a
def localP (m : Maxwell) (g : Velocity → ℝ) (v : Velocity) : ℝ := m.value v / m.mass * ((∫ w, g w) +
    (∑ i : Fin 3, (v - m.mean) i * (∫ w, (w - m.mean) i * g w)) / m.temperature +
    (‖v - m.mean‖ ^ 2 / m.temperature - 3) / 6 * (∫ w, (‖w - m.mean‖ ^ 2 / m.temperature - 3) * g w))
def projection (m : Maxwell) (f : FunctionRep) (a : ℝ × Point) : ℝ := localP m (slice f a) a.2.2
def kernel (f h : Velocity → ℝ) (v w : Velocity) (σ : Direction) : ℝ :=
  let c := (1 / 2 : ℝ) • (v + w)
  let d := (‖v - w‖ / 2) • σ.val
  ‖v - w‖ * (f (c + d) * h (c - d) + h (c + d) * f (c - d))
def angular (f h : Velocity → ℝ) (v w : Velocity) : ℝ := ∫ σ, kernel f h v w σ ∂uniformSphere
structure Converges (f h : Velocity → ℝ) (v : Velocity) : Prop where
  loss : Integrable (fun w => ‖v - w‖ * f w)
  inner : ∀ᵐ w : Velocity, Integrable (kernel f h v w) uniformSphere
  outer : Integrable (angular f h v)
def Weighted (q a : ℝ) (f : Velocity → ℝ) : Prop := Measurable f ∧ ∀ᵐ v, |f v| * poly q v ≤ a
structure R1 (q : ℝ) where
  exponent : 6 < q
  C : ℝ
  pos : 0 < C
  bound : ∀ {a b : ℝ} {f h : Velocity → ℝ}, Weighted q a f → Weighted q b h →
    ∀ᵐ v : Velocity, Converges f h v ∧ |collision f h v| * poly q v ≤ C * a * b * bracket v
variable {q : ℝ} {m : Maxwell}
def flow (s : ℝ) (z : Point) : Point := (z.1 + s • z.2, z.2)
def traceAt (r : FunctionRep) (z : Point) (s : ℝ) := r (s, flow s z)
def Along (I : Set ℝ) (q : ℝ) (x : Field) (f rhs : FunctionRep) : Prop :=
  ∀ᵐ z : Point, ∀ t : I, IntervalIntegrable (traceAt rhs z) volume 0 t.val ∧
    traceAt f z t.val = physical q x z + ∫ s in (0 : ℝ)..t.val, traceAt rhs z s
def damped (m : Maxwell) (f : FunctionRep) : FunctionRep := linearPart m f - projection m f
def Forced (q : ℝ) (m : Maxwell) (p : Path I) (x : Field) (g : Path I) : Prop :=
  ∃ f h, StateRep q (fun t => ev t g) f ∧ StateRep q (fun t => ev t p) h ∧
    Along I q x f (damped m f + (h + collide f f))
def projected (q : ℝ) (m : Maxwell) (x : Field) (z : Point) : ℝ :=
  localP m (fun w => physical q x (z.1, w)) z.2
def IsProjection (q : ℝ) (m : Maxwell) (g p : Path I) : Prop :=
  ∀ t : I, physical q (ev t p) =ᵐ[volume] projected q m (ev t g)
def ProjectionBound (q : ℝ) (m : Maxwell) (g : Path I) (b : ℝ) : Prop :=
  ∀ t : I, ∀ᵐ z : Point, |projected q m (ev t g) z| * poly q z.2 ≤ b
def Boltzmann (q : ℝ) (m : Maxwell) (g : Path I) : Prop := ∃ U : FunctionRep, Measurable U ∧
    (∀ t : I, ∀ᵐ z : Point, U (t.val, z) = m.value z.2 + physical q (ev t g) z) ∧
    ∀ᵐ z : Point, ∀ t : I, IntervalIntegrable (traceAt (collide U U) z) volume 0 t.val ∧
      traceAt U z t.val = U (0,z) + ∫ s in (0 : ℝ)..t.val, traceAt (collide U U) z s
open Memory (pastSup)
structure GainLarge (q : ℝ) (m : Maxwell) where
  V : ℝ
  η : ℝ
  pos : 0 < η
  le_half : η ≤ 1 / 2
  high : ∀ {g : Velocity → ℝ} {a}, 0 ≤ a → Weighted q a g → (∀ w, 0 ≤ g w) →
    ∀ᵐ v, V < ‖v‖ → (2 * gain m.value g v + m.value v * collisionRate g v) * poly q v ≤
      (1 - 2 * η) * nu m v * a
abbrev Functional (I : Set ℝ) (ε : ℝ) := (p : Path I) → (x : Field) → ‖p‖ ≤ ε → ‖x‖ ≤ ε → Path I
structure FadingMemory (q : ℝ) (m : Maxwell) (I : Set ℝ) (W : Window I)
    (ε C l : ℝ) (G : Functional I ε) : Prop where
  existence : ∀ {p x} (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
    Forced q m p x (G p x hp hx) ∧ ev ⟨0,W.start⟩ (G p x hp hx) = x ∧
      ∀ t, ‖ev t (G p x hp hx)‖ ≤ C * ε
  unique : ∀ {p x} (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε) {g : Path I},
    Forced q m p x g → (∀ t, ‖ev t g‖ ≤ C * ε) → g = G p x hp hx
  forget : ∀ {p x y} (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) (t : I),
    ‖ev t (G p x hp hx) - ev t (G p y hp hy)‖ ≤ C * Real.exp (-l * t.val) * ‖x-y‖
  history : ∀ {p h x} (hp : ‖p‖ ≤ ε) (hh : ‖h‖ ≤ ε) (hx : ‖x‖ ≤ ε)
    {s t : I}, s.val ≤ t.val → (∀ r : I, s.val < r.val → r.val ≤ t.val → ev r p = ev r h) →
    ‖ev t (G p x hp hx) - ev t (G h x hh hx)‖ ≤
      C * Real.exp (-l * (t.val - s.val)) * pastSup s (fun r => ‖ev r p - ev r h‖)
  reconstruction : ∀ {g : Path I}, Boltzmann q m g → (∀ t, ‖ev t g‖ ≤ ε / C) →
    ProjectionBound q m g ε → ∃ p : Path I, IsProjection q m g p ∧
      ∃ (hb : ‖p‖ ≤ ε) (hx : ‖ev ⟨0,W.start⟩ g‖ ≤ ε) (hz : ‖(0 : Field)‖ ≤ ε),
        g = G p (ev ⟨0,W.start⟩ g) hb hx ∧
        ∀ t : I, ‖ev t g - ev t (G p 0 hb hz)‖ ≤ C * Real.exp (-l * t.val) * ‖ev ⟨0,W.start⟩ g‖
end ExactFluid.MemoryPDE
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace HighFrequency
open KernelGeometry ExactFluid.Frequency
def gradRows (K : Velocity → Velocity → ℂ) : Prop := ∃ C : ℝ, ∀ᵐ v : Velocity,
    Integrable (fun w => (bracket v)^2 / (bracket w)^2 * ‖K v w‖) ∧
    (∫ w, (bracket v)^2 / (bracket w)^2 * ‖K v w‖) ≤ C
end HighFrequency
end ExactFluid
namespace ExactFluid.Physical
open MeasureTheory Filter HighFrequency KernelGeometry ExactFluid.Semigroup
open scoped ENNReal RealInnerProductSpace
def speed (m : Maxwell) : ℝ := Real.sqrt m.temperature
-- Use zero on the null diagonal, including for pointwise row comparisons.
def kernel (m : Maxwell) (A B : ℝ) (v w : Velocity) : ℂ := ↑(m.mass / speed m * B * (1 / sep v w *
      Real.exp (-(sep v w ^ 2) / (8 * m.temperature) -
        axial (v - m.mean) (w - m.mean) ^ 2 / (2 * m.temperature))) -
    m.mass / speed m ^ 3 * A * (sep v w *
      Real.exp (-(‖v - m.mean‖ ^ 2 + ‖w - m.mean‖ ^ 2) / (4 * m.temperature))) : ℝ)
def domain (m : Maxwell) (u : Y₀) : Prop := MemLp (fun v => (collisionRate m.value v : ℂ) * u v) 2
variable (m : Maxwell)
def unweight (f : Velocity → ℝ) (v : Velocity) : ℝ := Real.sqrt (m.value v) * f v
def compactPart (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  (2 * gain m.value (unweight m f) v - m.value v * collisionRate (unweight m f) v) /
    Real.sqrt (m.value v)
def GradFormula (A B : ℝ) : Prop := ∀ f : Velocity → ℝ, MemLp f 2 →
    ∀ᵐ v, compactPart m f v = ∫ w, (kernel m A B v w).re * f w
def linearized (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  2 * collision m.value (unweight m f) v / Real.sqrt (m.value v)
def complexify (F : (Velocity → ℝ) → Velocity → ℝ) (u : Y₀) (v : Velocity) : ℂ :=
  ↑(F (fun w => (u w).re) v) + ↑(F (fun w => (u w).im) v) * Complex.I
def boltzmannGraph (k : Velocity) (u y : Y₀) : Prop :=
  domain m u ∧ ∀ᵐ v, y v = complexify (linearized m) u v - ↑(inner ℝ k v) * Complex.I * u v
end ExactFluid.Physical
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
abbrev Wave := Fin 3 → ℤ
abbrev Fields (K : Finset Wave) := ↥K → Fin 5 → ℂ
def invariantTest (v : Velocity) : Fin 5 → ℝ := ![1, v 0, v 1, v 2, ‖v‖^2]
def character (k : Wave) (x : Box) : ℂ := (AddCircle.toCircle (∑ j, (-k j) • x j) : ℂ)
def moments (q : ℝ) (K : Finset Wave) (g : Gas) : Fields K :=
  fun k j => ∫ z : Phase, character k.val z.1 * (invariantTest z.2 j * density q g z : ℝ)
def fluidODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (K : Finset Wave) (D : Fields K →L[ℝ] E) (V : E → E) (G : Orbit) : Prop :=
  let coord := fun t : ℝ => D (moments q K (G t.toNNReal))
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt coord (V (coord t)) (Ici 0) t
def relaxes (F : Orbit) (M : Gas) : Prop := ∃ rate > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ≥0, dist (F t) M ≤ C * Real.exp (-(rate * t))
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def graphSet (M : Gas) (i : E →L[ℝ] Gas) (h : E → Gas) (δ : ℝ) : Set Gas :=
  (fun x => M + i x + h x) '' Metric.ball 0 δ
def frequencyVector (k : Wave) : Velocity := WithLp.toLp 2 (fun j => 2 * Real.pi * (k j : ℝ))
def flux (q : ℝ) (K : Finset Wave) (g : Gas) : Fields K :=
  fun k j => ∫ z : Phase, -Complex.I * character k.val z.1 *
    (inner ℝ (frequencyVector k.val) z.2 * invariantTest z.2 j * density q g z : ℝ)
def closedLaw (q : ℝ) (S : Set Gas) (K : Finset Wave) (D : Fields K →L[ℝ] E) : Prop :=
  ∃ (recover : E → Gas) (V : E → E) (C : ℝ), 0 ≤ C ∧ (∀ g ∈ S, recover (D (moments q K g)) = g) ∧
    (∀ g ∈ S, ∀ f ∈ S, ‖g-f‖ ≤ C * ‖moments q K g - moments q K f‖) ∧
    (∀ x, V x = D (flux q K (recover x))) ∧
    (∀ x ∈ (fun g => D (moments q K g)) '' S, ∀ y ∈ (fun g => D (moments q K g)) '' S,
      ‖V x - V y‖ ≤ C * ‖x-y‖) ∧ ∀ G : Orbit, solution q G → onGraph S G → fluidODE q K D V G
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Fluid
def coefficient (q : ℝ) (g : Gas) (k : Wave) (v : Velocity) : ℂ :=
  ∫ x : Box, character k x * (density q g (x,v) : ℂ)
def active (q : ℝ) (g : Gas) (k : Wave) : Prop := ¬ (∀ᵐ v, coefficient q g k v = 0)
end Fluid
end ExactFluid
namespace ExactFluid.SlowGas
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : Maxwell}
structure Decays (q σ : ℝ) (M : Gas) (S : Set Gas) (F : Orbit) : Prop where
  rate_pos : 0 < σ
  solves : solution q F
  graph : onGraph S F
  plane : planar F
  nonzero : ∀ t, F t ≠ 0
  nontrivial : ∀ t, F t ≠ M
  bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ≥0,
    c * Real.exp (-σ*t) ≤ ‖F t - M‖ ∧ ‖F t - M‖ ≤ C * Real.exp (-σ*t)
open scoped RealInnerProductSpace
namespace Modes
abbrev Profile := Velocity → ℂ
def linear (m : Maxwell) (ψ : Profile) (v : Velocity) : ℂ :=
  2 * ((collision m.value (fun u => (ψ u).re) v : ℂ) +
    Complex.I * (collision m.value (fun u => (ψ u).im) v : ℂ))
def generator (m : Maxwell) (k : Velocity) (ψ : Profile) (v : Velocity) : ℂ :=
  linear m ψ v - Complex.I * (⟪k,v⟫ : ℝ) * ψ v
def energy (m : Maxwell) (ψ : Profile) (v : Velocity) : ℝ :=
  (1 + ‖v - m.mean‖^2) * ‖ψ v‖^2 / m.value v
def Domain (m : Maxwell) (ψ : Profile) : Prop := Measurable ψ ∧ Integrable (energy m ψ)
def Equation (m : Maxwell) (k : Velocity) (c : ℂ) (ψ : Profile) : Prop :=
  ∀ᵐ v, generator m k ψ v = c * ψ v
def Mode (m : Maxwell) (k : Velocity) (c : ℂ) (ψ : Profile) : Prop :=
  Domain m ψ ∧ (¬ ∀ᵐ v, ψ v = 0) ∧ Equation m k c ψ
def HasMode (m : Maxwell) (k : Velocity) (c : ℂ) : Prop := ∃ ψ, Mode m k c ψ
def Eigenvalue (m : Maxwell) (c : ℂ) : Prop := ∃ w : Wave → Profile,
    (∀ k, Domain m (w k) ∧ Equation m (frequencyVector k) c (w k)) ∧ (∃ k, ¬ ∀ᵐ v, w k v = 0) ∧
    Summable (fun k => ∫ v, energy m (w k) v + ‖⟪frequencyVector k,v⟫‖^2 * ‖w k v‖^2 / m.value v)
abbrev first : Wave := ![1,0,0]
def unitMass (m : Maxwell) : Maxwell := {m with mass := 1, mass_pos := one_pos}
def centered (m : Maxwell) : Maxwell := {unitMass m with mean := 0}
open Asymptotics
structure Slowest (m : Maxwell) (σ Cstar : ℝ) : Prop where
  positive : 0 < σ
  attained : ∃ c : ℂ, ∃ ψ, Mode m (frequencyVector first) c ψ ∧ -c.re = σ ∧ c ≠ 0
  global : ∀ c, Eigenvalue m c → c ≠ 0 → σ ≤ -c.re
  other : ∀ k c, HasMode m (frequencyVector k) c → c ≠ 0 →
    ‖frequencyVector k‖ ≠ 2*Real.pi → Cstar / m.mass ≤ -c.re
def phase (x : Box) : ℂ := AddCircle.toCircle (x 0)
def quarter : Box := ![((1/4:ℝ) : AddCircle (1:ℝ)),0,0]
def Displays (q : ℝ) (i : E →L[ℝ] Gas) (T : ℂ →L[ℝ] E) (ψ : Profile) : Prop :=
  ∀ z : ℂ, ∀ᵐ p : Phase, density q (i (T z)) p = (z * phase p.1 * ψ p.2).re
end Modes
open Modes
def HasSlowPlane (q : ℝ) (m : Maxwell) (σ : ℝ) (i : E →L[ℝ] Gas) (S : ℝ → E →L[ℝ] E) : Prop :=
  ∃ (c : ℂ) (ψ : Profile) (T : ℂ →L[ℝ] E), c ≠ 0 ∧ c.re = -σ ∧ Mode m (frequencyVector first) c ψ ∧
    Function.Injective T ∧ Displays q i T ψ ∧
    (∀ t : ℝ, ∀ z, S t (T z) = T (Complex.exp (c * (t:ℂ)) * z)) ∧
    ∀ z, ∀ a : Box, a 0 = 0 → shift a (i (T z)) = i (T z)
end ExactFluid.SlowGas
namespace ExactFluid.PolyFlow
open MeasureTheory Set Filter Topology
open ExactFluid.HighFrequency
abbrev State := Velocity →ₘ[volume] ℂ
def duhamel (β u : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-β * t) * u + ∫ s in (0 : ℝ)..t, Complex.exp (-β * (t - s)) * f s
end ExactFluid.PolyFlow
namespace ExactFluid.PolyPhysical
open MeasureTheory Filter Set HighFrequency
open ExactFluid.Physical
open scoped ENNReal RealInnerProductSpace
abbrev State := PolyFlow.State
def Decay (q : ℝ) (f : Velocity → ℂ) : Prop := AEStronglyMeasurable f volume ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᵐ v, bracket v ^ q * ‖f v‖ ≤ C
variable (m : Maxwell)
def root (v : Velocity) : ℂ := ↑(Real.sqrt (m.value v))
def kernel (A B : ℝ) (v w : Velocity) : ℂ := root m v * Physical.kernel m A B v w * (root m w)⁻¹
def action (A B : ℝ) (f : Velocity → ℂ) (v : Velocity) : ℂ := ∫ w, kernel m A B v w * f w
def damping (k v : Velocity) : ℂ := ↑(collisionRate m.value v) + ↑(inner ℝ k v) * Complex.I
def Eigen (k : Velocity) (A B : ℝ) (z : ℂ) (f : Velocity → ℂ) : Prop :=
  ∀ᵐ v, (z + damping m k v) * f v = action m A B f v
def IsMild (k : Velocity) (A B : ℝ) (u : State) (g : ℝ → State) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ᵐ v : Velocity, IntervalIntegrable (fun s : ℝ =>
      Complex.exp (-damping m k v * (t - s)) * action m A B (g s) v) volume 0 t ∧
    g t v = PolyFlow.duhamel (damping m k v) (u v) (fun s => action m A B (g s) v) t
end ExactFluid.PolyPhysical
namespace ExactFluid.Positive
open Set Metric Filter Topology
open scoped NNReal
abbrev Disk (E : Type*) [NormedAddCommGroup E] (R : ℝ) := ↥(closedBall (0 : E) R)
variable {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
variable {R S T : ℝ}
def Brouwer (E : Type*) [NormedAddCommGroup E] (R : ℝ) : Prop :=
  ∀ f : Disk E R → Disk E R, Continuous f → ∃ x, f x = x
end ExactFluid.Positive
namespace ExactFluid.Manifold
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
variable {S : Type} [NormedAddCommGroup S]
variable {A : Box → E →ₗᵢ[ℝ] E}
def Global (q : ℝ) (M : Gas) (U : Set Gas) : Prop := ∃ ρ > (0:ℝ), ∀ v ∈ U, dist v M < ρ →
    ∃ G : Orbit, solution q G ∧ G 0 = v ∧ onGraph U G ∧ ∀ H : Orbit, solution q H → H 0 = v → H = G
def CharacteristicOn (q T : ℝ) (v : ℝ → Gas) : Prop :=
  ∃ f : ℝ → Phase → ℝ, Measurable (Function.uncurry f) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ z : Phase, f t z = density q (v t) z) ∧ ∀ᵐ z : Phase, ∀ t ∈ Icc 0 T,
      let rhs := fun s : ℝ =>
        let fv := fun w => f s (travel z.1 z.2 s, w)
        collision fv fv z.2
      IntervalIntegrable rhs volume 0 t ∧
      f t (travel z.1 z.2 t, z.2) = f 0 z + ∫ s in (0 : ℝ)..t, rhs s
def FiniteSolution (q T : ℝ) (v : ℝ → Gas) : Prop :=
  CharacteristicOn q T v ∧ (∀ t ∈ Icc 0 T, nonnegative (v t)) ∧ ∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖v t‖ ≤ C
def FiniteUnique (q : ℝ) : Prop :=
  ∀ T > (0:ℝ), ∀ v w, FiniteSolution q T v → FiniteSolution q T w → v 0 = w 0 → v T = w T
end ExactFluid.Manifold
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
abbrev Representative := ℝ → Phase → ℝ
def integrates (f : Representative) (N : Phase → ℝ → ℝ) : Prop :=
  ∀ᵐ z : Phase, ∀ T : ℝ≥0, IntervalIntegrable (N z) volume 0 T ∧
    f T (travel z.1 z.2 T, z.2) = f 0 z + ∫ s in (0:ℝ)..T, N z s
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Tracking
variable {E H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def linearRhs (m : Maxwell) (d : Representative) (z : Phase) (t : ℝ) : ℝ :=
  2 * collision m.value (fun w => d t (travel z.1 z.2 t,w)) z.2
end Tracking
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open ExactFluid.Manifold
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure FluidGraph (q : ℝ) (M : Gas) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
    (δ rate : ℝ) (shiftE : Box → E →ₗᵢ[ℝ] E) (h : E → Gas) : Prop where
  radius : 0 < δ
  rate_pos : 0 < rate
  section_zero : h 0 = 0
  fast : ∀ x, P (h x) = 0
  lipschitz : ∃ L, LipschitzWith L h
  tangent : Asymptotics.IsLittleO (𝓝 (0 : E)) h (fun x => x)
  positive : ∀ g ∈ graphSet M i h δ, nonnegative g
  equilibria : ∃ ε > (0:ℝ), ∀ m v, equilibrium q m v → dist v M < ε → v ∈ graphSet M i h δ
  local_invariance : ∀ G : Orbit, solution q G → G 0 ∈ graphSet M i h δ →
    ∀ T, (∀ t ≤ T, ‖P (G t - M)‖ < δ) → G T ∈ graphSet M i h δ
  global_near : Global q M (graphSet M i h δ)
  unique_partner : ∃ ρ > (0:ℝ), trackingNear q rate ρ M (graphSet M i h δ)
  translates : ∀ a x, h (shiftE a x) = shift a (h x)
  invariant : translationInvariant (graphSet M i h δ)
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Spectrum
open ExactFluid.Semigroup
abbrev Space := Lp ℂ 2 (volume : Measure Phase)
abbrev Flow := ℝ → Module.End ℂ Space
def actual (m : Maxwell) (u : Space) (z : Phase) : ℂ := ↑(Real.sqrt (m.value z.2)) * u z
def linearFlow (m : Maxwell) (T : Flow) : Prop := IsContinuousSemigroup T ∧
  ∀ u : Space, ∀ π : ℂ →L[ℝ] ℝ, ∃ f : Representative, Measurable (Function.uncurry f) ∧
    (∀ t ≥ (0:ℝ), ∀ᵐ z, f t z = π (actual m (T t u) z)) ∧ integrates f (Tracking.linearRhs m f)
def eigen (T : Flow) (z : ℂ) : Prop :=
  ∃ x : (generator T).domain, (x : Space) ≠ 0 ∧ generator T x = z • (x : Space)
def root (T : Flow) (z : ℂ) : ℕ → Space → Prop
  | 0, x => x = 0
  | n+1, x => ∃ hx : x ∈ (generator T).domain, root T z n (generator T ⟨x,hx⟩ - z • x)
def slowGenerators (m : Maxwell) (T : Flow) (γ : ℝ) : Set State :=
  {f | ∃ z : ℂ, -γ < z.re ∧ ∃ n : ℕ, ∃ x : Space, root T z n x ∧
    ∃ π : ℂ →L[ℝ] ℝ, f = fun s => π (actual m x s)}
def representsSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Maxwell) (T : Flow) (q γ : ℝ) (i : E →L[ℝ] Gas) : Prop :=
  (∀ x, ∃ f ∈ Submodule.span ℝ (slowGenerators m T γ), density q (i x) =ᵐ[volume] f) ∧
  ∀ f ∈ Submodule.span ℝ (slowGenerators m T γ), ∃ x, density q (i x) =ᵐ[volume] f
def cut (T : Flow) (bar γ : ℝ) : Prop := 0 < γ ∧ γ < bar ∧ ∀ z, eigen T z → z.re ≠ -γ
end Spectrum
end ExactFluid
namespace ExactFluid.SpectralSplit
open MeasureTheory Set Filter Topology Real
open scoped Pointwise
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [CompleteSpace Y]
variable [NormedSpace ℂ Y]
open ExactFluid.Spectrum
def slowSpace (T : Flow) (γ : ℝ) : Submodule ℂ Space :=
  Submodule.span ℂ {x | ∃ z : ℂ, -γ < z.re ∧ ∃ n, root T z n x}
abbrev CFlow := ℝ → Space →L[ℂ] Space
def flow (S : CFlow) : Flow := fun t => (S t).toLinearMap
structure Splitting (S : CFlow) (γ : ℝ) where
  proj : Space →L[ℂ] Space
  J : Space →L[ℂ] Space
  finite : FiniteDimensional ℂ (slowSpace (flow S) γ)
  mem : ∀ x, proj x ∈ slowSpace (flow S) γ
  fix : ∀ x ∈ slowSpace (flow S) γ, proj x = x
  comm : ∀ t ≥ 0, ∀ x, proj (S t x) = S t (proj x)
  inv_mem : ∀ x, J x ∈ slowSpace (flow S) γ
  left : ∀ x, J (S 1 x) = proj x
  right : ∀ x, S 1 (J x) = proj x
end ExactFluid.SpectralSplit
namespace ExactFluid.SpectralSplit
open MeasureTheory Set Filter Topology Real
open scoped Pointwise
open ExactFluid.Spectrum
open scoped InnerProductSpace ComplexConjugate
def weight (z : Phase) := 1 / (1 + ‖z.2‖^2)
end ExactFluid.SpectralSplit
namespace ExactFluid.SpectralSplit
open MeasureTheory Set Filter Topology Real ExactFluid.Spectrum
open scoped ENNReal
namespace Flights
structure Grad (k : Velocity → Velocity → ℂ) (C : ℝ) : Prop where
  positive : 0 < C
  measurable : Measurable (Function.uncurry k)
  symmetric : ∀ v w, ‖k v w‖ = ‖k w v‖
  rows : ∀ v, Integrable (fun w => ‖k v w‖) ∧ (∫ w, ‖k v w‖) ≤ C
  approximants : ∀ ε > (0:ℝ), ∃ (l : Velocity → Velocity → ℂ) (R A : ℝ),
    0 ≤ R ∧ 0 ≤ A ∧ Measurable (Function.uncurry l) ∧
    (∀ v w, ‖l v w‖ ≤ A) ∧ (∀ v w, R < ‖v‖ ∨ R < ‖w‖ → l v w = 0) ∧ (∀ v w, ‖l v w‖ ≤ ‖k v w‖) ∧
    (∀ v, (∫ w, ‖k v w - l v w‖) ≤ ε) ∧ (∀ v, (∫ w, ‖k v w - l v w‖ * weight (0,w)) ≤ ε*weight (0,v))
end Flights
end ExactFluid.SpectralSplit
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Fluid
theorem measurable_test (j : Fin 5) : Measurable (fun v => invariantTest v j) := by
  fin_cases j <;> simp [invariantTest] <;> fun_prop
theorem bound_test (v : Velocity) (j : Fin 5) : |invariantTest v j| ≤ 1 + ‖v‖^2 := by
  have hv (i : Fin 3) : |v i| ≤ 1 + ‖v‖^2 := by
    have hm : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    nlinarith [sq_nonneg (‖v‖ - 1/2)]
  fin_cases j <;> simp [invariantTest, abs_of_nonneg (sq_nonneg ‖v‖), hv]
end Fluid
end ExactFluid
namespace ExactFluid.ModeEnergy
open MeasureTheory MeasureTheory.Measure Set Filter Topology Fluid
open scoped ENNReal NNReal RealInnerProductSpace ComplexConjugate
variable {q ρ γ : ℝ} {g : Gas} {k : Wave}
abbrev H := Lp ℂ 2 (volume : Measure Velocity)
theorem integrable_gaussian (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Velocity => ‖v‖ ^ n * Real.exp (-b * ‖v‖ ^ 2)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Velocity)
    (f := fun t => t ^ n * Real.exp (-b * t ^ 2))]
  simp only [Velocity, finrank_euclideanSpace_fin, show (3:ℕ) - 1 = 2 by decide, smul_eq_mul]
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq hb
    (show (-1 : ℝ) < ((2+n : ℕ) : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (2+n)])
  apply Integrable.congr hi
  filter_upwards with t
  rw [Real.rpow_natCast, pow_add, mul_assoc]
theorem measurable_maxwell (m : Maxwell) : Measurable m.value := by
  unfold Maxwell.value
  fun_prop
theorem integrable_maxwell (m : Maxwell) (n : ℕ) :
    Integrable (fun v : Velocity => ‖v‖ ^ n * m.value v) := by
  have ht := m.temp_pos
  have hm := m.mass_pos
  let b := 1 / (4 * m.temperature)
  let A := m.mass / (2 * Real.pi * m.temperature) ^ (3 / 2 : ℝ)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < b := by unfold b; positivity
  have hi := (integrable_gaussian n hb).const_mul
    (A * Real.exp (‖m.mean‖ ^ 2 / (2 * m.temperature)))
  refine hi.mono' ((Measurable.mul (by fun_prop) (measurable_maxwell m)).aestronglyMeasurable) ?_
  filter_upwards with v
  have htri : ‖v‖ ≤ ‖v - m.mean‖ + ‖m.mean‖ := by
    simpa using norm_add_le (v - m.mean) m.mean
  have hs : ‖v‖ ^ 2 ≤ 2 * (‖v - m.mean‖ ^ 2 + ‖m.mean‖ ^ 2) := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) htri 2, sq_nonneg (‖v - m.mean‖ - ‖m.mean‖)]
  have he : -‖v - m.mean‖ ^ 2 / (2 * m.temperature) ≤
      ‖m.mean‖ ^ 2 / (2 * m.temperature) + -b * ‖v‖ ^ 2 := by
    unfold b
    field_simp
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (m.value_pos v).le)]
  change ‖v‖ ^ n * (A * Real.exp _) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr he) ha.le) (pow_nonneg (norm_nonneg v) n)).trans_eq ?_
  rw [Real.exp_add]
  ring
def rowFun (m : Maxwell) (j : Fin 5) (v : Velocity) : ℂ :=
  ↑(Real.sqrt (m.value v) * invariantTest v j)
theorem row_memLp (m : Maxwell) (j : Fin 5) (n : ℕ) :
    MemLp (fun v : Velocity => (‖v‖ : ℂ) ^ n * rowFun m j v) 2 := by
  have hm := measurable_maxwell m
  have hj := Fluid.measurable_test j
  rw [memLp_two_iff_integrable_sq_norm (by unfold rowFun; fun_prop)]
  have hi := ((integrable_maxwell m (n*2)).add
    ((integrable_maxwell m (n*2+2)).const_mul 2)).add (integrable_maxwell m (n*2+4))
  refine hi.mono' (by unfold rowFun; fun_prop) ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), rowFun, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_pow, Real.sq_sqrt (m.value_pos v).le]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (Fluid.bound_test v j) 2
  rw [sq_abs] at hh
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (m.value_pos v).le)
    (sq_nonneg (‖v‖ ^ n))).trans_eq ?_
  simp only [Pi.add_apply, pow_add, pow_mul]
  ring
theorem row_L2 (m : Maxwell) (j : Fin 5) : MemLp (rowFun m j) 2 := by
  simpa using row_memLp m j 0
def row (m : Maxwell) (j : Fin 5) : H := (row_L2 m j).toLp _
def macroSpace (m : Maxwell) : Submodule ℂ H := Submodule.span ℂ (range (row m))
instance (m : Maxwell) : FiniteDimensional ℂ (macroSpace m) :=
  FiniteDimensional.span_of_finite ℂ (finite_range (row m))
def project (m : Maxwell) : H →L[ℂ] H := (macroSpace m).starProjection
variable {m : Maxwell} {u : H}
variable {ℓ : Velocity} {x y : H}
def Relative (m : Maxwell) (x : H) (φ : Velocity → ℂ) : Prop :=
  Measurable φ ∧ ∀ᵐ v, x v = ↑(Real.sqrt (m.value v)) * φ v
variable {c cutoff : ℝ} {U : ℝ → H}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E →L[ℝ] Gas}
def perturbation (m : Maxwell) (φ : Velocity → ℂ) (R : ℂ →L[ℝ] ℝ) (w : Velocity) :=
  m.value w * R (φ w)
def KineticEquation (m : Maxwell) (x y : H) : Prop := ∃ φ, Relative m x φ ∧ ∀ᵐ v,
    Real.sqrt (m.value v) * (y v).re = 2 * collision m.value (perturbation m φ Complex.reCLM) v ∧
    Real.sqrt (m.value v) * (y v).im = 2 * collision m.value (perturbation m φ Complex.imCLM) v
def minRate (m : Maxwell) : ℝ := collisionRate m.value m.mean
def energyDensity (m : Maxwell) (u : H) (v : Velocity) := collisionRate m.value v * ‖u v‖ ^ 2
def Grad (m : Maxwell) (c : ℝ) : Prop := ∀ x y : H, KineticEquation m x y →
    Integrable (energyDensity m (x - project m x)) ∧
      c * (∫ v, energyDensity m (x - project m x) v) ≤ -inner ℝ x y
end ExactFluid.ModeEnergy
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace PlanarData
def planarDatum (u : Gas) : Prop := ∀ a : Box, a 0 = 0 → shift a u = u
def totalMass (q : ℝ) (u : Gas) : ℝ := ∫ z : Phase, density q u z
def sameMoments (q : ℝ) (u : Gas) (m : Maxwell) : Prop := totalMass q u = m.mass ∧
  (∀ j, (∫ z : Phase, z.2 j * density q u z) = m.mass * m.mean j) ∧
  (∫ z : Phase, ‖z.2‖ ^ 2 * density q u z) = m.mass * (‖m.mean‖ ^ 2 + 3 * m.temperature)
def companion (q : ℝ) : Prop := ∀ u : Gas, nonnegative u → planarDatum u → 0 < totalMass q u →
    ∃ (F : Orbit) (m : Maxwell) (M : Gas), solution q F ∧ F 0 = u ∧ sameMoments q u m ∧
      equilibrium q m M ∧ relaxes F M ∧ (∀ G : Orbit, solution q G → G 0 = u → G = F)
end PlanarData
end ExactFluid
namespace ExactFluid.MatchedMaxwell
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal
variable {q : ℝ} {m : Maxwell} {M : Gas}
def Proposition14 (q : ℝ) (M : Gas) : Prop := ∃ r C l : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < l ∧
    ∀ u : Gas, nonnegative u → dist u M ≤ r →
      ∃ (F : Orbit) (m : Maxwell) (N : Gas), solution q F ∧ F 0 = u ∧
        PlanarData.sameMoments q u m ∧ equilibrium q m N ∧
        (∀ t : ℝ≥0, dist (F t) N ≤ C * Real.exp (-l * t) * dist u N) ∧
        ∀ G : Orbit, solution q G → G 0 = u → G = F
end ExactFluid.MatchedMaxwell
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace MemoryPDE
variable {I J : Set ℝ} {q ε C l : ℝ} {m : Maxwell}
def offset (a : Velocity) (z : Point) := (a + z.1, z.2)
theorem offset_mp (a : Velocity) : MeasurePreserving (offset a) volume volume :=
  (measurePreserving_add_left (volume : Measure Velocity) a).prod
    (MeasurePreserving.id (volume : Measure Velocity))
def shift (a : Velocity) : Field →+ Field := Lp.compMeasurePreserving _ (offset_mp a)
def periodicField (Λ : AddSubgroup Velocity) (x : Field) : Prop := ∀ a ∈ Λ, shift a x = x
def periodicHistory (Λ : AddSubgroup Velocity) (g : Path I) : Prop :=
  ∀ t : I, periodicField Λ (ev t g)
def restrictHistory (incl : I ⊆ J) (g : Path J) : Path I :=
  pathOf (fun t => ev ⟨t.val,incl t.property⟩ g) (by
      obtain ⟨f,hf,he⟩ := joint_ev g
      exact ⟨f,hf,fun t => he ⟨t.val,incl t.property⟩⟩) (fun _ => ev_le _ g)
end MemoryPDE
end ExactFluid
namespace ExactFluid.SplitProjection
open MeasureTheory Set Filter Topology MemoryPDE
open scoped ENNReal RealInnerProductSpace
open Real (exp)
abbrev Y := Lp ℝ 2 (volume : Measure Phase)
variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def rootM (m : Maxwell) (z : Phase) := Real.sqrt (m.value z.2)
variable {w : Phase → ℝ}
variable {ι : Type*} [FiniteDimensional ℝ E]
variable {P : Y →L[ℝ] E} {C : ℝ}
def stateInY (q : ℝ) (m : Maxwell) (u : Gas) (x : Y) : Prop :=
  ∀ᵐ z, u z = x z * rootM m z * poly q z.2
end ExactFluid.SplitProjection
namespace ExactFluid.SplitBridge
open MeasureTheory Set Filter Topology MemoryPDE SplitProjection
open scoped ENNReal RealInnerProductSpace
open Real (exp)
variable {q : ℝ} {m : Maxwell} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open SpectralSplit
open Spectrum (Space)
def up : Y →L[ℝ] Space := Complex.ofRealCLM.compLpL 2 volume
end ExactFluid.SplitBridge
namespace ExactFluid.Centered
open MeasureTheory Set Filter Fluid Topology
open scoped ENNReal RealInnerProductSpace
variable {q ρ γ : ℝ} {m : Maxwell} {g : Gas} {k : Wave}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {i : E →L[ℝ] Gas} {j : F →L[ℝ] Gas}
  {a : Velocity} {K : Finset Wave}
open ModeEnergy
def rest (m : Maxwell) : Maxwell := {m with mean := 0}
def unit (m : Maxwell) : Maxwell := {rest m with mass := 1, mass_pos := one_pos}
end ExactFluid.Centered
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Branches
open ModeEnergy
structure Pencil (L : H → H → Prop) (b : Velocity → ℝ) (P : Submodule ℂ H) [FiniteDimensional ℂ P] : Prop where
  adjoint : ∀ u w : H, (∀ x y : H, L x y → inner ℂ y u = inner ℂ x w) ↔ L u w
  unique : ∀ x y z, L x y → L x z → y = z
  kernel : ∀ u, L u 0 ↔ u ∈ P
  gap : ∃ c > (0:ℝ), ∀ x y, L x y → c * ‖x - P.starProjection x‖^2 ≤ -inner ℝ x y
  measurable : Measurable b
  relative : ∃ a d : ℝ, ∀ x y, L x y → ∃ w : H,
    (∀ᵐ v, w v = (b v : ℂ) * x v) ∧ ‖w‖ ≤ a * ‖x‖ + d * ‖y‖
def atParameter (L : H → H → Prop) (b : Velocity → ℝ) (z w₀ : ℂ) : Prop :=
  ∃ x y w : H, x ≠ 0 ∧ L x y ∧ (∀ᵐ v, w v = (b v : ℂ) * x v) ∧ y + z • w = w₀ • x
def Kato : Prop := ∀ (L : H → H → Prop) (b : Velocity → ℝ) (P : Submodule ℂ H)
    [FiniteDimensional ℂ P] (n : ℕ), 0 < n → Module.finrank ℂ P = n →
    Pencil L b P → ∃ δ > (0:ℝ), ∃ f : Fin n → ℂ → ℂ, (∀ j, f j 0 = 0) ∧ (∀ j, AnalyticAt ℂ (f j) 0) ∧
      (∀ j z, ‖z‖ ≤ δ → atParameter L b z (f j z)) ∧
      ∀ z w₀, ‖w₀‖ + ‖z‖ ≤ δ → atParameter L b z w₀ → ∃ j, w₀ = f j z
end Branches
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace SplitBridge
open SpectralSplit Spectrum ModeEnergy MemoryPDE
variable {m : Maxwell} {T : Spectrum.Flow} {A B C q γ : ℝ}
def margin (g : GainLarge q m) := min (1/4 : ℝ) g.η / 2
def ceilingRate (g : GainLarge q m) := margin g * minRate m
end SplitBridge
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open SpectralSplit SplitProjection SplitBridge
open MemoryPDE (R1 GainLarge)
def BrouwerFixedPoint : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Positive.Brouwer E 1
end ExactFluid
namespace ExactFluid.SpectralSplit.RieszReduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
structure Decomposition (A : E →L[ℂ] E) (r : ℝ) where
  V : Submodule ℂ E
  finite : FiniteDimensional ℂ V
  P : E →L[ℂ] E
  mem : ∀ x, P x ∈ V
  fix : ∀ x ∈ V, P x = x
  comm : ∀ x, P (A x) = A (P x)
  outer : ∀ z : ℂ, ∀ x ∈ V, x ≠ 0 → A x = z • x → r ≤ ‖z‖
  inner : ∀ z : ℂ, r ≤ ‖z‖ → ∀ x, P x = 0 → A x = z • x → x = 0
  solve : ∀ z : ℂ, r ≤ ‖z‖ → ∀ x, P x = 0 → ∃ y, P y = 0 ∧ A y - z • y = x
def SingleOperatorRiesz (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ (A : E →L[ℂ] E) (r : ℝ), (∃ K : E →L[ℂ] E, IsCompactOperator K ∧ ‖A - K‖ < r) →
    Nonempty (Decomposition A r)
end ExactFluid.SpectralSplit.RieszReduction
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Results
open SpectralSplit SplitProjection SplitBridge MemoryPDE SlowGas SlowGas.Modes
def Coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ) (m : Maxwell) (T : Spectrum.Flow) (γ : ℝ) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) : Prop :=
  (∀ x, P (i x) = x) ∧ Spectrum.representsSpace m T q γ i ∧
  ∃ (S : CFlow) (Q : Splitting S γ), (∀ t ≥ 0, ∀ x, S t x = T t x) ∧
    ∀ (f : Gas) (y : Y), stateInY q m f y →
      ∀ᵐ z, (density q (i (P f)) z : ℂ) = Spectrum.actual m (Q.proj (up y)) z
end Results
end ExactFluid

namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open HighFrequency ExactFluid.Semigroup

/-- Theorem 4.1 and Remark 4.2. Use the Grad identity at every Maxwellian
with A = (2π)^(−3/2) and B > 0, almost-everywhere weighted unit row bounds,
and signed and unit large-velocity estimates for all q > 6. At or above
the threshold Gaussian eigenvectors are zero, and polynomial
candidates vanish almost everywhere.
The invariant-space clauses concern strongly continuous Gaussian semigroups
with the given generator relation and linear polynomial mild evolutions
satisfying the semigroup law for nonnegative times. -/
theorem theorem_4_1_of_gradFormula (A B : ℝ) (hA : A = (2 * Real.pi) ^ (-(3 / 2 : ℝ))) (hB : 0 < B)
    (hGrad : ∀ m, Physical.GradFormula m A B) (R : ∀ q > (6 : ℝ), MemoryPDE.R1 q)
    (rows : gradRows (gradKernel A B))
    (gain : ∀ q > (6:ℝ), MemoryPDE.GainLarge q Frequency.unitMaxwell) :
    ∃ k₀ > (0:ℝ), ∀ (m : Maxwell) (k : Velocity), k₀ * m.mass ≤ ‖k‖ →
      (∀ z : ℂ, ∀ u : Y₀, Physical.boltzmannGraph m k u (z • u) → u = 0) ∧
      (∀ T : ℝ → Module.End ℂ Y₀, IsContinuousSemigroup T ∧
        (∀ x : (generator T).domain, Physical.boltzmannGraph m k x (generator T x)) →
        (∀ V : Submodule ℂ Y₀, FiniteDimensional ℂ V →
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) → V = ⊥) ∧
        ¬ ∃ V : Submodule ℂ Y₀, Module.finrank ℂ V = 5 ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ V, T t x ∈ V) ∧
      (∀ q > (6 : ℝ), (∀ z : ℂ, ∀ f : Velocity → ℂ, PolyPhysical.Decay q f →
          PolyPhysical.Eigen m k A B z f → ∀ᵐ v, f v = 0) ∧
        ∀ E : Submodule ℂ PolyFlow.State, FiniteDimensional ℂ E → (∀ x ∈ E, PolyPhysical.Decay q x) →
          ∀ S : ℝ → Module.End ℂ E, (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, S (s + t) x = S s (S t x)) →
            (∀ x : E, PolyPhysical.IsMild m k A B x (fun t => S t x)) → E = ⊥) := by sorry
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open MemoryPDE

/-- Proposition 3.1. Given the signed and large-velocity estimates at
q > 6, Grad formula and row estimates, and positive microscopic gap,
take jointly measurable histories and initial data of norm at most ε.
The solution is unique within the Cε bound and preserves common spatial
periods. Earlier changes decay in effect when forcing agrees on (s,t].
Reconstruction holds under the ε/C and ε bounds in the statement. -/
theorem Results.memory {q A B C d : ℝ} {m : Maxwell}
    (R : R1 q) (H : GainLarge q m) (hg : Physical.GradFormula m A B)
    (G : SpectralSplit.Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad m d) : ∃ ε C l : ℝ, 0 < ε ∧ 1 ≤ C ∧ 0 < l ∧
      ∀ {I : Set ℝ} (W : Window I), ∃ fn : Functional I ε, FadingMemory q m I W ε C l fn ∧
        (∀ Λ : AddSubgroup Velocity, ∀ p x, ∀ (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
          periodicHistory Λ p → periodicField Λ x → periodicHistory Λ (fn p x hp hx)) ∧
        (∀ {J : Set ℝ} (W' : Window J) (f : Functional J ε), FadingMemory q m J W' ε C l f →
          ∀ incl : I ⊆ J, ∀ p x, ∀ (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε),
            ∃ hb : ‖restrictHistory incl p‖ ≤ ε,
              restrictHistory incl (f p x hp hx) = fn (restrictHistory incl p) x hb hx) := by sorry
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Results
open SpectralSplit SplitProjection SplitBridge MemoryPDE SlowGas SlowGas.Modes

/-- Theorem 2.1. At an equilibrium take the signed collision estimate with
q > 6, the large-velocity bound, finite uniqueness, stability, the Grad
formula with positive constants and row bounds, Riesz and Brouwer.
For each positive slope bound and admissible cut the construction gives
a graph on every sufficiently small positive disk. The cut is the
tracking rate for solutions starting sufficiently near equilibrium. -/
theorem manifold {q A B C : ℝ} {m : Maxwell} {M : Gas}
    (R : R1 q) (g : GainLarge q m) (hm : equilibrium q m M)
    (uniq : Manifold.FiniteUnique q) (near : MatchedMaxwell.Proposition14 q M)
    (hA : 0 < A) (hB : 0 < B) (hg : Physical.GradFormula m A B)
    (G : Flights.Grad (Physical.kernel m A B) C)
    (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space) (brouwer : BrouwerFixedPoint) :
    0 < ceilingRate g ∧ (∃ T, Spectrum.linearFlow m T) ∧ ∀ T, Spectrum.linearFlow m T →
      (∀ ε > (0:ℝ), ∃ γ, γ < ε ∧ Spectrum.cut T (ceilingRate g) γ) ∧
      ∀ γ, Spectrum.cut T (ceilingRate g) γ → (∀ z : ℂ, Spectrum.eigen T z → -γ < z.re → -z.re < γ) ∧
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
          (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
          (U : Box → E →ₗᵢ[ℝ] E), Coordinates q m T γ i P ∧
          (∀ a x, shift a (i x) = i (U a x)) ∧ (∀ a f, P (shift a f) = U a (P f)) ∧
          ∀ η > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
            ∃ h : E → Gas, FluidGraph q M i P δ γ U h ∧ ∀ x y, ‖h x - h y‖ ≤ η * ‖x - y‖ := by sorry

/-- Proposition 2.7. Use positive Grad constants, the formula and row
estimates at every Maxwellian, the positive normalized microscopic gap,
Riesz and Brouwer. At fixed temperature use the linear flow, signed and
large-velocity bounds, equilibrium, finite uniqueness and stability for
q > 6. Admissible cuts at most cStar times the positive mass give exact
flux coordinates on sufficiently small constructed graphs. -/
theorem fluid (n : Maxwell) {A B c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit n) c)
    (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space) (brouwer : BrouwerFixedPoint) :
    ∃ cStar > (0:ℝ), ∀ ρ > (0:ℝ), ∃ K : Finset Wave,
      ∀ (m : Maxwell), m.temperature = n.temperature → m.mass = ρ →
      ∀ (T : Spectrum.Flow), Spectrum.linearFlow m T →
      ∀ {q : ℝ} {M : Gas} (_ : R1 q) (g : GainLarge q m) (_ : equilibrium q m M),
        Manifold.FiniteUnique q → MatchedMaxwell.Proposition14 q M →
      ∀ γ, Spectrum.cut T (ceilingRate g) γ → γ ≤ cStar * ρ →
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
        (U : Box → E →ₗᵢ[ℝ] E) (J : Fields K →L[ℝ] E),
        Coordinates q m T γ i P ∧ (∀ x k, Fluid.active q (i x) k → k ∈ K) ∧
        Function.Injective (fun x => moments q K (i x)) ∧ (∀ x, J (moments q K (i x)) = x) ∧
        ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ →
          ∃ h : E → Gas, FluidGraph q M i P δ γ U h ∧ closedLaw q (graphSet M i h δ) K J := by sorry

/-- Proposition 2.9. Take the Grad formula with positive constants and
rows at every Maxwellian, the positive centered unit-mass gap, the collision and
large-velocity bounds for q > 6, finite uniqueness, stability at every
equilibrium at q, Kato, Riesz and Brouwer. For fixed mean and temperature,
large enough mass and admissible cuts in the stated interval, small planar
orbits attain the slowest nonzero linear rate. -/
theorem slow {n : Maxwell} {A B d q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ m, Physical.GradFormula m A B)
    (rows : ∀ m, ∃ C, Flights.Grad (Physical.kernel m A B) C)
    (hd : 0 < d) (gap : ModeEnergy.Grad (centered n) d) (R : R1 q) (g : GainLarge q n)
    (uniq : Manifold.FiniteUnique q)
    (near : ∀ m M, equilibrium q m M → MatchedMaxwell.Proposition14 q M)
    (kato : Branches.Kato) (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space)
    (brouwer : BrouwerFixedPoint) : ∃ ρ₀ c₀ Cstar β : ℝ, 0 < ρ₀ ∧ 0 < c₀ ∧ 0 < Cstar ∧ 0 < β ∧
    ∀ m : Maxwell, m.mean = n.mean → m.temperature = n.temperature → ρ₀ ≤ m.mass →
      (∃ T, Spectrum.linearFlow m T) ∧ ∀ T, Spectrum.linearFlow m T →
      (∃ γ, Cstar/m.mass ≤ γ ∧ Spectrum.cut T (β*m.mass) γ) ∧
      ∃ σ, c₀/m.mass ≤ σ ∧ σ < Cstar/m.mass ∧ Slowest m σ Cstar ∧
        (∃ z, Spectrum.eigen T z ∧ z ≠ 0 ∧ z.re = -σ ∧
          ∀ w, Spectrum.eigen T w → w ≠ 0 → w.re ≤ z.re) ∧
        ∀ γ, Cstar/m.mass ≤ γ → Spectrum.cut T (β*m.mass) γ → ∀ M, equilibrium q m M →
          ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
            (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
            (U : Box → E →ₗᵢ[ℝ] E) (S : ℝ → E →L[ℝ] E),
            Coordinates q m T γ i P ∧ HasSlowPlane q m σ i S ∧
            ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ h : E → Gas, FluidGraph q M i P δ γ U h ∧
              ∀ ε > (0:ℝ), ∃ f : Orbit, Decays q σ M (graphSet M i h δ) f ∧
                (∀ t, ‖f t - M‖ < ε) ∧ (∀ t, shift (quarter+quarter) (f t) ≠ f t) := by sorry
end Results
end ExactFluid
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
open PlanarData
open SpectralSplit SplitBridge MemoryPDE

/-- Corollary 2.10. Use the graph and fluid inputs of Proposition 2.7
and the companion planar theorem at q > 6. For a solution with data of
any size depending spatially only on x₁ and with matching totals,
the graph rate fixes a unique partner from an entry time on each graph.
A nonempty interval of cutoffs gives graphs with the exact flux law. -/
theorem Results.planar {q A B c : ℝ} {m : Maxwell} {M : Gas}
    (R : R1 q) (g : GainLarge q m) (he : equilibrium q m M)
    (hu : Manifold.FiniteUnique q) (hn : MatchedMaxwell.Proposition14 q M)
    (hA : 0 < A) (hB : 0 < B) (hg : ∀ n, Physical.GradFormula n A B)
    (rows : ∀ n, ∃ C, Flights.Grad (Physical.kernel n A B) C)
    (hc : 0 < c) (gap : ModeEnergy.Grad (Centered.unit m) c)
    (riesz : RieszReduction.SingleOperatorRiesz Spectrum.Space) (brouwer : BrouwerFixedPoint)
    (hp : companion q) (f : Orbit) (hf : solution q f) (hplan : planarDatum (f 0))
    (hm : sameMoments q (f 0) m) : (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (δ γ : ℝ) (U : Box → E →ₗᵢ[ℝ] E)
      (h : E → Gas), FluidGraph q M i P δ γ U h →
      ∃ s G, partner q γ (graphSet M i h δ) (tailOrbit f s) G ∧
        (∀ W, partner q γ (graphSet M i h δ) (tailOrbit f s) W → W = G) ∧ planar G) ∧
    ∃ (K : Finset Wave) (b : ℝ), 0 < b ∧ (∃ T, Spectrum.linearFlow m T) ∧
      ∀ T, Spectrum.linearFlow m T → ∀ γ > (0:ℝ), γ < b → Spectrum.cut T (ceilingRate g) γ ∧
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
        (_ : FiniteDimensional ℝ E) (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E)
        (U : Box → E →ₗᵢ[ℝ] E) (J : Fields K →L[ℝ] E), Results.Coordinates q m T γ i P ∧
        ∃ δ₀ > (0:ℝ), ∀ δ > (0:ℝ), δ ≤ δ₀ → ∃ h s G, FluidGraph q M i P δ γ U h ∧
          closedLaw q (graphSet M i h δ) K J ∧ partner q γ (graphSet M i h δ) (tailOrbit f s) G ∧
          (∀ W, partner q γ (graphSet M i h δ) (tailOrbit f s) W → W = G) ∧ planar G ∧
          ∃ V : E → E, fluidODE q K J V G ∧
            ∀ u ∈ graphSet M i h δ, V (J (moments q K u)) = J (flux q K u) := by sorry
end ExactFluid

end
