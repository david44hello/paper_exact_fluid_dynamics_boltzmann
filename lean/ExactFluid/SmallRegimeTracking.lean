-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.00. Identification of the tracking partner on a Maxwellian disk.
module
public import ExactFluid.SmallRegimeDisk
public import ExactFluid.FluidManifold

@[expose] public section
noncomputable section
namespace ExactFluid.SmallRegime
open MeasureTheory Set Filter Topology MatchedMaxwell MaxwellResidual
open scoped NNReal ENNReal RealInnerProductSpace

variable {q γ δ C : ℝ} {G F : Orbit} {M : Gas}

/-- The zero Fourier flux gives conservation of the same five totals
used in the matching map, for every solution of the nonlinear equation. -/
theorem solution_totals (R : MemoryPDE.R1 q) (hF : solution q F) (t : ℝ≥0) :
    totals q (F t) = totals q (F 0) := by
  classical
  obtain ⟨f,hf⟩ := Conservation.exists_mild hF
  let K : Finset Wave := {0}
  let k : ↥K := ⟨0,by simp [K]⟩
  funext j
  have hz (u : Gas) : flux q K u k j = 0 := by
    have hv : frequencyVector k.val = 0 := by ext; simp [frequencyVector,k]
    simp [flux,hv]
  have h := hf.balance hF R.exponent (StarChart.Scattering.invariants R.exponent)
    (companion_bound R).diagonal k j t t.coe_nonneg
  simp only [hz,intervalIntegral.integral_zero,sub_eq_zero,Real.toNNReal_zero,
    Real.toNNReal_coe] at h
  change Fluid.momentAt q (F t) 0 j = Fluid.momentAt q (F 0) 0 j at h
  rw [ModeEnergy.zero_moment,ModeEnergy.zero_moment] at h
  exact Complex.ofReal_injective h

theorem totals_of_relaxes (R : MemoryPDE.R1 q) (hF : solution q F) (h : relaxes F M) :
    totals q (F 0) = totals q M := by
  by_contra hn
  obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.mp
    ((totals_smooth R.exponent).continuous.continuousAt (x:=M)) _ (dist_pos.mpr hn)
  obtain ⟨t,ht⟩ := h.entry hd
  have hh := hnear ht
  rw [solution_totals R hF] at hh
  exact lt_irrefl _ hh

private theorem same_moments {v : Gas} {n : Maxwell}
    (h : totals q v = totals q M) (hn : equilibrium q n M) :
    PlanarData.sameMoments q v n := by
  have hp := equilibrium_moments hn
  refine ⟨?_,fun j => ?_,?_⟩
  · simpa [PlanarData.totalMass,totals,invariantTest] using
      (congrFun h 0).trans (mass_eq hp)
  · have he (u : Gas) : totals q u j.succ.castSucc =
        ∫ z : Phase, z.2 j * density q u z := by fin_cases j <;> rfl
    rw [← he v,h,he M]
    exact hp.2.1 j
  · exact (congrFun h 4).trans hp.2.2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {i : E →L[ℝ] Gas} {P : Gas →L[ℝ] E} {h : E → Gas} {J : Gas → Gas}
    {U : Box → E →ₗᵢ[ℝ] E}

/-- No smallness premise on F is needed to identify an existing partner.
It is the stationary Maxwellian matching the initial data of F. -/
theorem WholeDisk.partner_match (H : WholeDisk q M i P h δ J C)
    (R : MemoryPDE.R1 q) (hu : Manifold.FiniteUnique q) (hγ : 0 < γ)
    (hF : solution q F) (hp : partner q γ (graphSet M i h δ) F G) :
    G = (fun _ => G 0) ∧ Matches q (F 0) (G 0) ∧ totals q (F 0) = totals q (G 0) := by
  obtain ⟨hg,hs,A,hA,ht⟩ := hp
  have he := H.constant hu hg (hs 0)
  have hr : relaxes F (G 0) := by
    refine ⟨γ,hγ,A,hA,fun t => ?_⟩
    have hh := ht t
    rw [congrFun he t,mul_comm] at hh
    rwa [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  have ht' := totals_of_relaxes R hF hr
  obtain ⟨n,hn⟩ := H.equilibria _ (hs 0)
  exact ⟨he,⟨n,same_moments ht' hn,hn⟩,ht'⟩

/-- The tracking assertion of the constructed graph now identifies the
unique partner, at the original tracking rate γ. -/
theorem WholeDisk.tracking (H : WholeDisk q M i P h δ J C)
    (R : MemoryPDE.R1 q) (hu : Manifold.FiniteUnique q)
    (hg : FluidGraph q M i P δ γ U h) :
    ∃ r > (0:ℝ), ∀ F : Orbit, solution q F → dist (F 0) M < r →
      ∃ v ∈ graphSet M i h δ, Matches q (F 0) v ∧
        tracks γ F (fun _ => v) ∧
        ∀ G, partner q γ (graphSet M i h δ) F G ↔ G = fun _ => v := by
  obtain ⟨r,hr,hp⟩ := hg.unique_partner
  refine ⟨r,hr,?_⟩
  intro F hF hnear
  obtain ⟨G,hG,huniq⟩ := hp F hF hnear
  obtain ⟨he,hm,_⟩ := H.partner_match R hu hg.rate_pos hF hG
  have hc : partner q γ (graphSet M i h δ) F (fun _ => G 0) :=
    Eq.mp (congrArg (partner q γ (graphSet M i h δ) F) he) hG
  exact ⟨G 0,hG.2.1 0,hm,hc.2.2,fun G' =>
    ⟨fun h' => (huniq G' h').trans he,fun h' => h'.symm ▸ hc⟩⟩

end ExactFluid.SmallRegime
end
