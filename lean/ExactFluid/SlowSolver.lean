-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.SlowSolverExistence
public import ExactFluid.SlowSolverPositive

@[expose] public section

noncomputable section
namespace ExactFluid.OuterCutoff

/-! # Backward slow dynamics in the manifold construction

Use `GraphBounds.withSlow` with `p := transition` or another monotone
profile. The only forced equation still to supply is the fast one.
`Prepared.finiteSlow` obtains the size inequality from the outer ball.
`GraphBounds.withSlow_autonomous` and `GraphBounds.withSlow_joins` take
the fast restriction and splice laws respectively. For the starred Gas
space, `GraphBounds.withSlow_spectral` inserts the proved time reversal
into the existing PositiveFlow splitting record.
-/

open ExactFluid.Graph ExactFluid.Manifold SlowSolver Set Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
variable {M : Gas} {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E}
variable {Q : Gas →L[ℝ] Gas →L[ℝ] S} {J : Gas →L[ℝ] S}
variable {r : Rates} {A : E →L[ℝ] E} {πₛ : S →L[ℝ] E} {p : Profile}

variable (g : GraphBounds r M i P Q J (p.scaled (r.γ + 2) r.δ))
variable (ha : Adapted r A) (hp : ‖πₛ‖ ≤ r.C)
variable (hd : Damping (E := E) (p.scaled (r.γ + 2) r.δ) r.δ (r.γ + 2) r.K)
variable (fast : ℝ → (ℝ → ℝ) → (ℝ → S) → (ℝ → Fast P) → Prop)
variable (fastZero : ∀ {T a n z}, fast T a n z → (∀ t ∈ Icc 0 T, 0 ≤ a t) → fast T a 0 0)
variable (fastEstimate : ∀ {T a a' n n' z w}, fast T a n z → fast T a' n' w →
      ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 ≤ b →
      (∀ s ∈ Icc t T, exp (-r.ν * (s - t)) *
        (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) →
      dist (z t) (w t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (w T) + b))

/-- Specialize the original system constructor to the integral equation
in backward time with the scaled damping of (slowfast). -/
def GraphBounds.withSlow : Dynamics r P S :=
  let _ := FiniteDimensional.completeSpace ℝ E
  g.toSystem (Equation r A πₛ (p.scaled (r.γ + 2) r.δ)) fast
    (fun hx hy => SlowSolver.slowEstimate ha hp hd hx hy) fastZero fastEstimate

/-- All three finite-solver fields from the small projected source bound. -/
theorem GraphBounds.withSlow_finiteSlow (hsmall : ‖πₛ‖ * (r.ε * r.δ) ≤ 2 * r.δ) :
    (g.withSlow ha hp hd fast fastZero fastEstimate).FiniteSlow where
  solve := by
    let _ := FiniteDimensional.completeSpace ℝ E
    exact SlowSolver.solve ha hd hsmall
  restrict := fun _ htr hx => Equation.restrict hx htr
  congr := fun _ hx he => Equation.congr hx he (fun _ _ => rfl)

/-- The preparation in OuterCutoff already proves the required size bound. -/
theorem Prepared.finiteSlow {c : ℝ} (h : Prepared r M i P Q J πₛ (p.scaled (r.γ + 2) r.δ) c) :
    (h.graph.withSlow ha hp h.damping fast fastZero fastEstimate).FiniteSlow :=
  h.graph.withSlow_finiteSlow ha hp h.damping fast fastZero fastEstimate h.outer.choose_spec.small

/-- A shift of the projected forcing depends only on the restricted interval. -/
theorem GraphBounds.withSlow_autonomous
    (fastRestrict : ∀ {T u a n m z}, 0 ≤ T → 0 ≤ u →
      fast (T + u) a n z → (∀ t ∈ Icc 0 T, m t = n (t + u)) →
      fast T (fun t => a (t + u)) m (fun t => z (t + u))) :
    (g.withSlow ha hp hd fast fastZero fastEstimate).Autonomous where
  slowRestrict := fun _ hu hx he => Equation.shift hx hu he
  fastRestrict := fastRestrict

/-- Two segments glue when the independent fast equation also glues. -/
theorem GraphBounds.withSlow_joins
    (fastSplice : ∀ {T U a a' n n' z w}, 0 ≤ T → 0 ≤ U → fast T a n z → fast U a' n' w →
      z T = w 0 → n T = n' 0 → a T = a' 0 →
      fast (T + U) (splice T a a') (splice T n n') (splice T z w)) :
    (g.withSlow ha hp hd fast fastZero fastEstimate).Joins :=
  Graph.System.joins_of_forced (L := g.withSlow ha hp hd fast fastZero fastEstimate)
    (fun hT _ hx hy he _ => Equation.splice hx hy hT he) fastSplice

open ExactFluid.PositiveFlow.Model

/-- The slow identification in PositiveFlow.Model.Spectral, with the
same source bound as that field. Specialize to S = Gas. -/
theorem GraphBounds.withSlow_slow_eq {T : ℝ} {x : ℝ → Disk E r} {n : ℝ → S}
    (_hT : 0 ≤ T) (_hn : ∀ t ∈ Icc 0 T, ‖n t‖ ≤ r.ε * r.δ) :
    let L := g.withSlow ha hp hd fast fastZero fastEstimate
    let y := fun t => (x (T - t)).val
    L.Slow T x (reverse T n) ↔
      IntegralCurve T y (fun t => A (y t) + L.θ (x (T - t)) • y t + πₛ (n t)) :=
  Equation.reverse_iff (θ := p.scaled (r.γ + 2) r.δ) (x := x) (n := n)

section Spectral
open ExactFluid.PositiveFlow

/-- Fill the slow fields of the splitting lemma when the flow uses the
same profile, generator, projection and collision maps as the graph. -/
def GraphBounds.withSlow_spectral {q : ℝ} {m : Maxwell} {πs : Gas →L[ℝ] E}
    (H : Model q m M i P r)
    (g : GraphBounds r M i P H.Q H.J (p.scaled (r.γ + 2) r.δ))
    (hp : ‖πs‖ ≤ r.C) (hk : H.κ = r.γ + 2) (hθ : H.θ = p.scaled (r.γ + 2) r.δ)
    (fast : ℝ → (ℝ → ℝ) → (ℝ → Gas) → (ℝ → Fast P) → Prop)
    (fastZero : ∀ {T a n z}, fast T a n z → (∀ t ∈ Icc 0 T, 0 ≤ a t) → fast T a 0 0)
    (fastEstimate : ∀ {T a a' n n' z w}, fast T a n z → fast T a' n' w →
      ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 ≤ b →
      (∀ s ∈ Icc t T, exp (-r.ν * (s - t)) *
        (dist (n s) (n' s) + dist (a s) (a' s) * ‖w s‖) ≤ b) →
      dist (z t) (w t) ≤ r.C * (exp (-r.ν * (T - t)) * dist (z T) (w T) + b))
    (hmeas : H.Projectable πs)
    (compatible : ∀ f, πs (H.J f) = P f)
    (project : ∀ {T : ℝ} {u n : ℝ → Gas}, 0 ≤ T → BoundedPair M T u n →
      Transport q m 0 T u (fun t => H.linear (u t - M) + n t) →
        IntegralCurve T (slow M P u) (fun t => A (slow M P u t) + πs (n t)))
    (lift : ∀ {T : ℝ} {x w : ℝ → E}, 0 ≤ T →
      IntegralCurve T x (fun t => A (x t) + w t) →
      MeasureTheory.StronglyMeasurable ((Icc 0 T).indicator w) →
        Transport q m 0 T (fun t => i (x t)) (fun t => H.linear (i (x t)) + H.J (i (w t))))
    (fast_eq : ∀ {T : ℝ} {z : ℝ → Fast P} {n : ℝ → Gas} {a k : ℝ → ℝ}, 0 ≤ T →
      (∀ t ∈ Icc 0 T, k t ∈ Icc 0 H.κ) → ContinuousOn k (Icc 0 T) →
      (∀ t ∈ Icc 0 T, a (T-t) = k t) →
      (∃ C : ℝ, ∀ t ∈ Icc 0 T, ‖(z (T-t)).val‖ ≤ C ∧ ‖n t‖ ≤ C) →
      (fast T a (reverse T n) z ↔
        Transport q m 0 T (fun t => M + (z (T-t)).val)
          (fun t => H.fastForce πs (z (T-t)).val (n t) (k t)))) :
    Spectral H (g.withSlow ha hp hd fast fastZero fastEstimate) where
  B := A
  πs := πs
  measurable := hmeas
  compatible := compatible
  adapted := by rw [hk, add_sub_cancel_right]; exact ha
  θ_eq x := by rw [hθ]; rfl
  N_eq x z _ := by
    change N M i H.Q H.J (p.scaled (r.γ + 2) r.δ) x.val z.val =
      H.Q _ _ + H.θ _ • H.J (PositiveFlow.rho M i (P (i x.val + z.val)))
    rw [hθ]
    exact (source_add H.retract (x := x.val) (z := z)).symm
  project := project
  lift := lift
  slow_eq := g.withSlow_slow_eq ha hp hd fast fastZero fastEstimate
  fast_eq := fast_eq

end Spectral

end ExactFluid.OuterCutoff
