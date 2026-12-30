-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Definitions
public import ExactFluid.MemoryPDE

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MemoryPDE
variable {I J : Set ℝ} {q ε C l : ℝ} {m : Maxwell}

theorem shift_norm (a : Velocity) (x : Field) : ‖shift a x‖ = ‖x‖ :=
  Lp.norm_compMeasurePreserving _ _

def shiftRep (a : Velocity) (f : ℝ × Point → ℝ) : ℝ × Point → ℝ :=
  fun z => f (z.1,offset a z.2)

theorem shift_measurable (a : Velocity) {f : ℝ × Point → ℝ} (hf : Measurable f) :
    Measurable (shiftRep a f) :=
  hf.comp (measurable_fst.prodMk ((offset_mp a).measurable.comp measurable_snd))

theorem joint_shift (a : Velocity) (g : Path I) :
    Joint (fun t => shift a (ev t g)) := by
  obtain ⟨f,hm,h⟩ := joint_ev g
  refine ⟨shiftRep a f,shift_measurable a hm,fun t => ?_⟩
  filter_upwards [(offset_mp a).quasiMeasurePreserving.ae (h t),
    Lp.coeFn_compMeasurePreserving (ev t g) (offset_mp a)] with z hz he
  exact hz.trans he.symm

def shiftHistory (a : Velocity) (g : Path I) : Path I :=
  pathOf _ (joint_shift a g) (fun t => (shift_norm a _).trans_le (ev_le t g))

theorem ev_shift (a : Velocity) (g : Path I) (t : I) :
    ev t (shiftHistory a g) = shift a (ev t g) := rfl

theorem shifted_state (a : Velocity) {g : Path I} {f : ℝ × Point → ℝ}
    (hf : StateRep q (fun t => ev t g) f) :
    StateRep q (fun t => ev t (shiftHistory a g)) (shiftRep a f) := by
  refine ⟨shift_measurable a hf.1,fun t => ?_⟩
  filter_upwards [(offset_mp a).quasiMeasurePreserving.ae (hf.2 t),
    Lp.coeFn_compMeasurePreserving (ev t g) (offset_mp a)] with z hz he
  apply hz.trans
  rw [ev_shift,physical,physical,shift,he]
  rfl

theorem shifted_along (a : Velocity) {x : Field} {f r : ℝ × Point → ℝ}
    (h : Along I q x f r) : Along I q (shift a x) (shiftRep a f) (shiftRep a r) := by
  filter_upwards [(offset_mp a).quasiMeasurePreserving.ae h,
    Lp.coeFn_compMeasurePreserving x (offset_mp a)] with z hz he
  have eq (f : ℝ × Point → ℝ) : traceAt (shiftRep a f) z = traceAt f (offset a z) := by
    funext t
    simp [traceAt,shiftRep,flow,offset,add_assoc]
  intro t
  rw [eq,eq]
  rw [show physical q (shift a x) z = physical q x (offset a z) by
    rw [physical,physical,shift,he]; rfl]
  exact hz t

theorem Forced.shifted (a : Velocity) {p g : Path I} {x : Field}
    (h : Forced q m p x g) :
    Forced q m (shiftHistory a p) (shift a x) (shiftHistory a g) := by
  obtain ⟨f,b,hf,hb,he⟩ := h
  exact ⟨_,_,shifted_state a hf,shifted_state a hb,shifted_along a he⟩

/-- Arbitrary period lattices are allowed. The constants are the same for
every lattice, with a.e. equality at each time. -/
theorem FadingMemory.periodic {W : Window I} {fn : Functional I ε}
    (law : FadingMemory q m I W ε C l fn)
    (Λ : AddSubgroup Velocity) {p : Path I} {x : Field}
    (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε) (hp' : periodicHistory Λ p)
    (hx' : periodicField Λ x) : periodicHistory Λ (fn p x hp hx) := by
  intro t a ha
  obtain ⟨he,_,hb⟩ := law.existence hp hx
  have heq : shiftHistory a p = p := by
    apply Subtype.ext
    apply lp.ext
    funext r
    exact hp' r a ha
  have hs := he.shifted a
  rw [heq,hx' a ha] at hs
  have hu := law.unique hp hx hs (fun r => (shift_norm a _).trans_le (hb r))
  exact congrArg (ev t) hu

theorem Forced.restrict {p g : Path J} {x : Field}
    (h : Forced q m p x g) (incl : I ⊆ J) :
    Forced q m (restrictHistory incl p) x (restrictHistory incl g) := by
  obtain ⟨f,b,hf,hb,he⟩ := h
  refine ⟨f,b,⟨hf.1,fun t => hf.2 ⟨t.val,incl t.property⟩⟩,
    ⟨hb.1,fun t => hb.2 ⟨t.val,incl t.property⟩⟩,?_⟩
  filter_upwards [he] with z hz
  exact fun t => hz ⟨t.val,incl t.property⟩

/-- A single physical history gives consistent distributions on shorter windows. -/
theorem FadingMemory.restrict {W : Window I} {W' : Window J}
    {fn : Functional I ε} {fn' : Functional J ε}
    (law : FadingMemory q m I W ε C l fn) (law' : FadingMemory q m J W' ε C l fn')
    (incl : I ⊆ J) {p : Path J} {x : Field} (hp : ‖p‖ ≤ ε) (hx : ‖x‖ ≤ ε) :
    ∃ hb : ‖restrictHistory incl p‖ ≤ ε,
      restrictHistory incl (fn' p x hp hx) = fn (restrictHistory incl p) x hb hx := by
  have hb : ‖restrictHistory incl p‖ ≤ ε :=
    path_le W _ ε fun t => (ev_le ⟨t.val,incl t.property⟩ p).trans hp
  obtain ⟨he,_,h⟩ := law'.existence hp hx
  exact ⟨hb,law.unique hb hx (he.restrict incl) (fun t => h ⟨t.val,incl t.property⟩)⟩

end MemoryPDE

end ExactFluid
end
