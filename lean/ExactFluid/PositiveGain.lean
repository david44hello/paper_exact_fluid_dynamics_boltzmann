-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.PositivePicard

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


/-! ## Velocity estimates and the forward theorem
Lift the two velocity-only companion estimates to
the linearized collision kernel on the periodic box. -/

open MemoryPDE (R1 GainLarge Weighted nu frequency poly poly_pos)

theorem slices (q : ℝ) (f : Gas) :
    ∀ᵐ x : Box, Weighted q ‖f‖ (fun v => density q f (x,v)) := by
  have h : ∀ᵐ z : Phase, |density q f z| * poly q z.2 ≤ ‖f‖ := by
    filter_upwards [gas_le f] with z hz
    change |f z / poly q z.2| * poly q z.2 ≤ _
    rw [abs_div, abs_of_pos (poly_pos _ _), div_mul_cancel₀ _ (poly_pos _ _).ne']
    exact hz
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact ⟨(SlowGas.measurable_density q f).comp (measurable_const.prodMk measurable_id),hx⟩

theorem gain_high (B : R1 q) (G : GainLarge q m) {f : Velocity → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : Weighted q a f) :
    ∀ᵐ v, G.V < ‖v‖ →
    |2 * collision m.value f v + nu m v * f v| * poly q v ≤ (1-2*G.η) * nu m v * a := by
  obtain ⟨b,hm⟩ := MemoryPDE.maxwell_weighted m (q := q) (by linarith [B.exponent])
  have habs : Weighted q a (fun w => |f w|) := ⟨hf.1.abs,by simpa only [abs_abs] using hf.2⟩
  filter_upwards [G.high ha habs (fun _ => abs_nonneg _),B.bound hm habs] with v hv hb hV
  have hg := MemoryPDE.gain_abs hb.1
  have hl := MemoryPDE.loss_abs (habs.loss B.exponent v)
  have he : 2 * collision m.value f v + nu m v * f v =
      2 * gain m.value f v - m.value v * collisionRate f v := by
    unfold collision nu
    ring
  rw [he]
  refine le_trans ?_ (hv hV)
  apply mul_le_mul_of_nonneg_right _ (poly_pos _ _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (m.value_pos _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num))
    (mul_le_mul_of_nonneg_left hl (m.value_pos _).le)

variable (A)
theorem kernel_high (B : R1 q) (G : GainLarge q m) (f : Gas) :
    ∀ᵐ z : Phase, G.V < ‖z.2‖ → |(A.linear f + f) z| ≤ (1-2*G.η) * ‖f‖ := by
  let g := density q f
  let h := fun z : Phase => m.value z.2 + g z
  have hg := SlowGas.measurable_density q f
  have hh : Measurable h := ((SlowGas.maxwell_measurable m).comp measurable_snd).add hg
  have hm : ∀ᵐ z, h z = density q (M+f) z := by
    filter_upwards [A.eq,SlowGas.density_add q M f] with z hz hw
    exact (congrArg (· + g z) hz.symm).trans hw.symm
  have hs : A.Q (M+f) (M+f) = A.linear f + A.Q f f := by
    unfold linear
    rw [map_add A.Q]
    change A.Q M (M+f) + A.Q f (M+f) = _
    rw [map_add,map_add,A.equilibrium_zero,zero_add,add_assoc]
  have hh' := A.collisionLaw _ h hh hm
  rw [hs] at hh'
  have hm' : MeasurableSet {z : Phase | G.V < ‖z.2‖ → |(A.linear f + f) z| ≤ (1-2*G.η)*‖f‖} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_lt (measurable_const (a := G.V))
      (show Measurable (fun z : Phase => ‖z.2‖) by fun_prop)).compl.union
      (measurableSet_le (Lp.stronglyMeasurable (A.linear f + f)).measurable.abs
        (measurable_const (a := (1-2*G.η)*‖f‖)))
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : Phase =>
    G.V < ‖z.2‖ → |(A.linear f + f) z| ≤ (1-2*G.η) * ‖f‖) hm').mpr
  filter_upwards [slices q f,Measure.ae_ae_of_ae_prod hh',
    Measure.ae_ae_of_ae_prod (A.collisionLaw f g hg (Eventually.of_forall fun _ => rfl)),
    Measure.ae_ae_of_ae_prod (SlowGas.density_add q (A.linear f) (A.Q f f)),
    Measure.ae_ae_of_ae_prod (SlowGas.density_add q (A.linear f) f)]
    with x hx hx₁ hx₂ hx₃ hx₄
  filter_upwards [hx₁,hx₂,hx₃,hx₄,MemoryPDE.collision_expand B hx m,
    gain_high B G (norm_nonneg _) hx] with v hv₁ hv₂ hv₃ hv₄ hex hbound hV
  let l := fun w => g (x,w)
  change nu m v * density q (A.linear f + A.Q f f) (x,v) =
    collision (m.value+l) (m.value+l) v at hv₁
  change nu m v * density q (A.Q f f) (x,v) = collision l l v at hv₂
  change collision (m.value+l) (m.value+l) v = 2 * collision m.value l v + collision l l v at hex
  have he : nu m v * density q (A.linear f + f) (x,v) =
      2 * collision m.value l v + nu m v * l v := by
    rw [hv₃,mul_add,hv₂,hex] at hv₁
    rw [hv₄,mul_add,add_right_cancel hv₁]
  have hd := hbound hV
  change |2 * collision m.value l v + nu m v * l v| * poly q v ≤ _ at hd
  rw [← he,abs_mul,abs_of_pos ((frequency m).nu_pos _)] at hd
  change nu m v * |(A.linear f + f) (x,v) / poly q v| * poly q v ≤ _ at hd
  rw [abs_div,abs_of_pos (poly_pos _ _),mul_assoc,div_mul_cancel₀ _ (poly_pos _ _).ne',
    mul_comm (1-2*G.η),mul_assoc] at hd
  exact le_of_mul_le_mul_left hd ((frequency m).nu_pos _)


theorem kernel_norm (f : Gas) :
    ‖A.linear f + f‖ ≤ (2*‖A.Q‖*‖M‖ + 1)*‖f‖ := by
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (A.Q.le_opNorm₂ M f)
      (A.Q.le_opNorm₂ f M))) le_rfl).trans ?_)
  exact le_of_eq (by ring)

theorem kernel_at (B : R1 q) (G : GainLarge q m) {C : ℝ}
    (hC : 0 ≤ C) (hν : ∀ v, ‖v‖ ≤ G.V → nu m v ≤ C) :
    ∃ W : A.Kernel, W.tail = 1 - 2*G.η ∧ W.core = C*(2*‖A.Q‖*‖M‖+1) := by
  have ht : 0 ≤ 1 - 2 * G.η := by linarith [G.le_half]
  refine ⟨⟨1 - 2*G.η,C*(2*‖A.Q‖*‖M‖+1),ht,by linarith [G.pos],by positivity,?_⟩,rfl,rfl⟩
  intro f
  let y := A.linear f + f
  let g := fun z : Phase => if ‖z.2‖ ≤ G.V then nu m z.2 * y z else 0
  have hg : Measurable g := Measurable.ite (measurableSet_le measurable_snd.norm measurable_const)
    (((MemoryPDE.measurable_nu m).comp measurable_snd).mul (Lp.stronglyMeasurable y).measurable)
    measurable_const
  have hb : ∀ᵐ z : Phase, ‖g z‖ ≤ C * ‖y‖ := by
    filter_upwards [gas_le y] with z hz
    unfold g
    split
    · rename_i h
      rw [norm_mul,Real.norm_of_nonneg ((frequency m).nu_pos _).le]
      exact mul_le_mul (hν _ h) hz (norm_nonneg _) hC
    · rw [norm_zero]
      positivity
  have hm := memLp_top_of_bound hg.aestronglyMeasurable _ hb
  let u : Gas := hm.toLp g
  have hu : ∀ᵐ z, u z = g z := hm.coeFn_toLp
  refine ⟨u,?_,?_⟩
  · rw [mul_assoc C]
    refine le_trans (b := C * ‖y‖) ?_ (mul_le_mul_of_nonneg_left (A.kernel_norm f) hC)
    apply Lp.norm_le_of_ae_bound_top (by positivity)
    filter_upwards [hb,hu] with z hz hw using hw.symm ▸ hz
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [hu,A.incl u,Lp.coeFn_sub y (A.J u),A.kernel_high B G f] with z hz hj he hk
  have eq : nu m z.2 * (A.J u) z = g z := by
    unfold rhs density at hj
    rw [← mul_div_assoc,hz] at hj
    exact (div_left_inj₀ (Real.rpow_pos_of_pos (bracket_pos z.2) q).ne').mp hj
  have hn := ((frequency m).nu_pos z.2).ne'
  change ‖(y - A.J u) z‖ ≤ _
  rw [he,Pi.sub_apply,Real.norm_eq_abs]
  unfold g at eq
  split at eq
  · rw [mul_left_cancel₀ hn eq,sub_self,abs_zero]
    positivity
  · rename_i h
    rw [(mul_eq_zero.mp eq).resolve_left hn,sub_zero]
    exact hk (lt_of_not_ge h)


theorem kernel_of_gain (B : R1 q) (G : GainLarge q m) :
    ∃ W : A.Kernel, W.tail = 1 - 2*G.η := by
  obtain ⟨C,hC,hν⟩ := MemoryPDE.nu_compact m G.V
  obtain ⟨W,hW,_⟩ := A.kernel_at B G hC hν
  exact ⟨W,hW⟩

end Model

/-- Version with the large-velocity gain inequality in place of an
operator decomposition. The collision part of the time-step criterion
is independent of the horizon. -/
theorem of_gain [CompleteSpace E] {A : Model q m M i P r} (D : A.Split L)
    (B : MemoryPDE.R1 q) (G : MemoryPDE.GainLarge q m) (h : A.Sizes D.πs R d)
    (hs : A.high R < 2*G.η) :
    Reduction q M A.retract L ∧ Lifespans L M A.retract d ∧
      ∃ τ > 0, ∀ {S : Set Gas} (z : Positive.Data M i P S (3*r.δ) d), ∀ T ≥ (0:ℝ), ∃ t u,
        A.Piece R 0 (t+τ) u ∧ u 0 = z.val ∧ Positive.IsStop (3*r.δ) T (slow M P u) t ∧
        ∀ s ∈ Icc 0 (t+τ), ‖fast M i P (u s)‖ ≤ r.δ := by
  obtain ⟨W,hw⟩ := A.kernel_of_gain B G
  obtain ⟨red,life,τ,hτ,_,_,sol⟩ := lemma_2_4_i D W h (by unfold Model.Kernel.big; linarith)
  exact ⟨red,life,τ,hτ,sol⟩

end ExactFluid.PositiveFlow
end
