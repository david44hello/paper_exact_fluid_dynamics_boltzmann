-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.Spectrum

@[expose] public section

noncomputable section
namespace ExactFluid
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

open ExactFluid.Manifold ExactFluid.Graph

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S H Y : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The maximal acceptable graph slope is chosen using only the linear
bounds and stability constants, before constructing a graph. -/
theorem assemble_graph [FiniteDimensional ℝ E]
    (m : Maxwell) (q : ℝ) (M : Gas) (hm : equilibrium q m M)
    (u : FiniteUnique q) (comp : Companion q M) (brouwer : Positive.Brouwer E 1)
    (i : E →L[ℝ] Gas) (P : Gas →L[ℝ] E) (hi : ∀ x, P (i x) = x)
    (A : Box → E →ₗᵢ[ℝ] E) (rate C₀ τ₀ : ℝ) (hC₀ : 0 < C₀) (hτ₀ : 0 < τ₀)
    (linear : ∀ F, solution q F → dist (F 0) M < τ₀ →
      Tracking.boundedResponse m q rate i P F H Y C₀ (dist (F 0) M)) :
    ∃ η > (0:ℝ), ∀ (r : Rates) (L : Dynamics r P S), r.ν = rate →
      (r.factor : ℝ) ≤ η → r.Small → r.μ < r.ν → L.Autonomous →
      L.FiniteSlow → L.ForcedFast → L.Joins → Reduction q M hi L →
      Quadratic L → Translations i L A → ∀ d, r.radius ≤ d →
      Tail M i P r d → Lifespans L M hi d →
      ∃ h : E → Gas, FluidGraph q M i P r.δ rate A h ∧ LipschitzWith r.factor h ∧
      ∃ g : Disk E r → Fast P, L.Properties g ∧ h = extend g := by
  have st := comp.stable u
  obtain ⟨ρ,K,hρ,hK,hst⟩ := st
  let C := max C₀ K
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  let τ := min τ₀ ρ
  have hτ : 0 < τ := lt_min hτ₀ hρ
  refine ⟨1/(4*C*C),by positivity,?_⟩
  intro r L hrate hfac hs hgap aut slow fast join red quad sym d hd tail life
  have hsmall : C * (r.factor:ℝ) * C < 1/2 := by
    calc
      _ ≤ C * (1/(4*C*C)) * C := by gcongr
      _ = 1/4 := by field_simp
      _ < _ := by norm_num
  rw [← hrate]
  apply invariant_manifold (H:=H) (Y:=Y) m q M hm r i P hi A L hs hgap aut slow fast
    join red.splits (life.short hs hd red u)
    (life.shooting (equilibrium_nonneg hm) brouwer tail) quad sym (comp.stable u)
    (fun _ _ hG hH he => solution_unique u hG hH he) C τ hC hτ hsmall
  · intro F hF hn t
    obtain ⟨G, _, _, hb, hu⟩ := hst (F 0) (hF.1 0) (hn.trans_le (min_le_right _ _))
    rw [← dist_eq_norm]
    have he := hb t
    rw [← hu F hF rfl] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro F hF hn
    rw [hrate]
    obtain ⟨D,hS,hT,hP,hA,hB⟩ := linear F hF (hn.trans_le (min_le_left _ _))
    have hC' : C₀ ≤ C := le_max_left _ _
    exact ⟨D,hS.trans hC',hT.trans hC',hP.trans hC',
      hA.trans (mul_le_mul_of_nonneg_right hC' dist_nonneg),hB.trans hC'⟩

/-- The printed exclusion of the cutoff spectrum suffices to select strict
decay rates on either side, once there are finitely many eigenvalues. -/
theorem cutoff_rates {T : Spectrum.Flow} {bar γ : ℝ}
    (hf : (Spectrum.upperSpectrum T bar).Finite) (hc : Spectrum.cut T bar γ) :
    ∃ a b μ : ℝ, 0 < a ∧ a < μ ∧ μ < γ ∧ γ < b ∧ b < bar ∧
      (∀ z, Spectrum.eigen T z → -γ < z.re → -z.re < a) ∧
      (∀ z, Spectrum.eigen T z → z.re ≤ -γ → b < -z.re) := by
  obtain ⟨a,b,ha,hag,hgb,hb,h₁,h₂⟩ := Spectrum.gap hf hc
  obtain ⟨μ,hμ,hμ'⟩ := exists_between hag
  exact ⟨a,b,μ,ha,hμ,hμ',hgb,hb,h₁,h₂⟩

end ExactFluid
end
