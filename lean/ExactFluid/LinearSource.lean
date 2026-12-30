-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExactFluid.LinearEvolution

@[expose] public section
noncomputable section
namespace ExactFluid.LinearSource
open MeasureTheory Set Filter Topology Memory MemoryPDE
open SlowGas (flow flow_preserves travel_time travel_zero)
open scoped ENNReal NNReal RealInnerProductSpace

variable {q V a b T β η : ℝ} {m : Maxwell}


/-! # Linear transport with source
Version 1.00. The initial time is the origin, so T denotes elapsed time.

* Setup.lemma22, Setup.core_X, Setup.convergence give the polynomial
  conclusions for measurable representatives in the physical variables.
* Setup.Z_formula and Setup.Y_convergence give the Hilbert-space assertions.
* Setup.transport packages existence and uniqueness for Gas paths.
  Setup.decomposition and Setup.W_decomposition separate the two terms.
  Setup.W_series gives the geometric estimates at every terminal time.
  Setup.bounded_convergence handles arbitrary choices of representatives.
* Equation.sub and Equation.difference_estimate include a change of damping.

Use setup with MemoryPDE.R1 q, MemoryPDE.GainLarge q m and any larger
cutoff. Only the identification with a prescribed Hilbert evolution and
its X estimates require Spectrum.linearFlow and LocalX. The entire
polynomial-space construction is independent of the spectral split.
-/

variable {θ φ : ℝ → ℝ} {f g n p : Rep} {x y : Gas} {S : Set Velocity}
  {F G N P : ℝ → Gas} {d B : ℝ}

/-- Weighted inclusion from the state space into the starred source space. -/
theorem inclusion_mem (m : Maxwell) (g : Gas) :
    MemLp (fun z : Phase => g z / nu m z.2) ∞ volume := by
  refine memLp_top_of_bound (((Lp.stronglyMeasurable g).measurable.div
    ((measurable_nu m).comp measurable_snd)).aestronglyMeasurable)
    (‖g‖ / (frequency m).c) ?_
  filter_upwards [gas_le g] with z hz
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ((frequency m).nu_pos _)]
  exact div_le_div₀ (norm_nonneg _) hz (frequency m).pos ((frequency m).min_rate _)

def inclusion (m : Maxwell) (g : Gas) : Gas := (inclusion_mem m g).toLp _

theorem inclusion_bound (m : Maxwell) (g : Gas) : ‖inclusion m g‖ ≤ ‖g‖ / (frequency m).c := by
  apply Lp.norm_le_of_ae_bound_top (div_nonneg (norm_nonneg _) (frequency m).pos.le)
  filter_upwards [gas_le g, (inclusion_mem m g).coeFn_toLp] with z hz he
  change ‖(inclusion_mem m g).toLp _ z‖ ≤ _
  rw [he, Real.norm_eq_abs, abs_div, abs_of_pos ((frequency m).nu_pos _)]
  exact div_le_div₀ (norm_nonneg _) hz (frequency m).pos ((frequency m).min_rate _)

def diff (θ φ : ℝ → ℝ) (n p g : Rep) : Rep :=
  fun u => n u - p u - (θ u.1 - φ u.1) * g u

def forcingDiff (m : Maxwell) (θ φ : ℝ → ℝ) (N P G : ℝ → Gas) (s : ℝ) :=
  N s - P s - (θ s - φ s) • inclusion m (G s)

theorem forcingDiff_bound (m : Maxwell) (θ φ : ℝ → ℝ) (N P G : ℝ → Gas) (s : ℝ) :
    ‖forcingDiff m θ φ N P G s‖ ≤ dist (N s) (P s) +
      dist (θ s) (φ s) * (‖G s‖ / (frequency m).c) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, dist_eq_norm, dist_eq_norm]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (inclusion_bound _ _) (norm_nonneg _))

theorem Source.difference (hn : Source q m T N n a) (hp : Source q m T P p b)
    (hθ : Damping T θ) (hφ : Damping T φ) (hG : Represents q T G g) (hg : Bound q 0 T g d) :
    ∃ B, Source q m T (forcingDiff m θ φ N P G) (diff θ φ n p g) B := by
  obtain ⟨u,hu⟩ := hθ.bounded
  obtain ⟨v,hv⟩ := hφ.bounded
  have hc := (frequency m).pos
  have ha := hn.nn
  have hb := hp.nn
  have hd := hg.nn
  refine ⟨a+b+(|u|+|v|)*(d/(frequency m).c),
    (hn.meas.sub hp.meas).sub (((hθ.meas.comp measurable_fst).sub
      (hφ.meas.comp measurable_fst)).mul hg.meas), by positivity, fun t ht => ?_, fun t ht => ?_⟩
  · apply (forcingDiff_bound m θ φ N P G t).trans
    have hgt : ‖G t‖ ≤ d := hG.bound ht hd (by simpa [weight] using hg.le t ht)
    rw [dist_eq_norm, dist_eq_norm]
    apply add_le_add ((norm_sub_le _ _).trans (add_le_add (hn.bd t ht) (hp.bd t ht)))
    apply mul_le_mul _ (div_le_div_of_nonneg_right hgt hc.le)
      (div_nonneg (norm_nonneg _) hc.le) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hθ.nn t ht), abs_of_nonneg (hφ.nn t ht)]
    exact add_le_add ((hu t ht).trans (le_abs_self _)) ((hv t ht).trans (le_abs_self _))
  · filter_upwards [hn.rep t ht, hp.rep t ht, hG t ht, Lp.coeFn_sub (N t) (P t),
      Lp.coeFn_sub (N t - P t) ((θ t - φ t) • inclusion m (G t)),
      Lp.coeFn_smul (θ t - φ t) (inclusion m (G t)),
      (inclusion_mem m (G t)).coeFn_toLp] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change inclusion m (G t) z = G t z / nu m z.2 at h₇
    simp only [diff, forcingDiff, h₁, h₂, h₃, density, h₅, Pi.sub_apply, h₄, h₆,
      Pi.smul_apply, smul_eq_mul, h₇]
    have hv' := (frequency m).nu_pos z.2
    have hw := Real.rpow_pos_of_pos (bracket_pos z.2) q
    field_simp

theorem Along.sub (H : Control q m S β η) (hf : Bound q 0 T f a) (hg : Bound q 0 T g b)
    (ef : Along q m T θ S x n f) (eg : Along q m T φ S y p g) :
    Along q m T θ S (x-y) (diff θ φ n p g) (f-g) := by
  have he := H.sub (hf.reweight β) (hg.reweight β)
  have hl := on_lines (P := fun r z => applyK m S (f-g) (r,z) =
      (applyK m S f - applyK m S g) (r,z))
    (measurableSet_eq_fun (applyK_meas m H.set (hf.sub hg).meas)
      ((applyK_meas m H.set hf.meas).sub (applyK_meas m H.set hg.meas))) (t := T)
    (fun r hr => he r ⟨hr.1.le, hr.2.le⟩)
  filter_upwards [ef, eg, hl, Lp.coeFn_sub x y] with z hz hw hk hxy t ht
  have eq : (rhs m θ S f n z - rhs m φ S g p z) =ᵐ[volume.restrict (uIoc 0 t)]
      rhs m θ S (f-g) (diff θ φ n p g) z := by
    rw [uIoc_of_le ht.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hk] with s hs
    simp only [rhs, line, diff, Pi.sub_apply, Pi.add_apply, hs]
    ring
  refine ⟨((hz t ht).1.sub (hw t ht).1).congr_ae eq, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict eq]
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hz t ht).1 (hw t ht).1]
  change line f z t - line g z t = _
  rw [(hz t ht).2, (hw t ht).2]
  simp only [density,hxy,Pi.sub_apply,sub_div]
  ring


/-- Bounded solution in the Kinetic.Gas space. Representatives of both the
source and the solution are existential, and the integrated equation holds
for every terminal time on a common set of characteristics of full measure. -/
def Equation (q : ℝ) (m : Maxwell) (S : Set Velocity) (T : ℝ) (θ : ℝ → ℝ)
    (x : Gas) (N F : ℝ → Gas) : Prop :=
  Damping T θ ∧ ∃ n f a b, Source q m T N n a ∧ Bound q 0 T f b ∧ Represents q T F f ∧
    Along q m T θ S x n f

theorem Control.exists_solution (H : Control q m S β η) (hT : 0 ≤ T)
    (h : Damping T θ) (x : Gas) (hn : Source q m T N n a) :
    ∃ F, Equation q m S T θ x N F ∧ Represents q T F (solve q m θ S x n) := by
  obtain ⟨g,eg,⟨b,hg⟩,he⟩ := (solve_mild H h x hn.star).along H h hn.star hT
  obtain ⟨F,hF,_⟩ := hg.pack
  refine ⟨F,⟨h,n,g,a,b,hn,hg,hF,he⟩,fun t ht => ?_⟩
  filter_upwards [hF t ht, eg t ht] with z hz hw
  exact hw.symm.trans hz

theorem Equation.rep (e : Equation q m S T θ x N F) (H : Control q m S β η)
    (hn : Source q m T N n a) : Represents q T F (solve q m θ S x n) := by
  obtain ⟨h,p,f,b,d,hp,hf,hF,he⟩ := e
  have hm := he.mild H h hp.star hf
  have heq : EqAt T p n := by
    intro t ht
    filter_upwards [hp.rep t ht,hn.rep t ht] with z hz hw
    exact hz.trans hw.symm
  have hm' : Mild q m T θ S x n f := by
    refine ⟨hm.1, fun t ht => ?_⟩
    filter_upwards [hm.2 t ht, D_congr (m := m) (θ := θ) heq hp.meas hn.meas t ht] with z hz hw
    simp only [hz, free, Pi.add_apply, hw]
  intro t ht
  filter_upwards [(solve_mild H h x hn.star).unique hm' H h t ht, hF t ht] with z hz hw
  exact hz.trans hw

theorem Equation.unique (e : Equation q m S T θ x N F) (e' : Equation q m S T θ x N G)
    (H : Control q m S β η) : EqOn F G (Icc 0 T) := by
  obtain ⟨n,_,_,_,hn,_⟩ := e.2
  exact fun _ ht => (e.rep H hn).unique (e'.rep H hn) (fun _ _ => ae_of_all _ fun _ => rfl) ht

theorem Equation.initial (e : Equation q m S T θ x N F) (hT : 0 ≤ T) : F 0 = x := by
  obtain ⟨_,n,f,a,b,hn,hf,hF,he⟩ := e
  apply Lp.ext
  filter_upwards [he, hF 0 ⟨le_rfl,hT⟩] with z hz hw
  have he' := (hz 0 ⟨le_rfl,hT⟩).2
  simp only [line, SlowGas.flow, travel_zero, intervalIntegral.integral_same, add_zero] at he'
  exact (div_left_inj₀ (poly_pos q z.2).ne').mp (hw.symm.trans he')

theorem Equation.bounded (e : Equation q m S T θ x N F) :
    ∃ D, ∀ t ∈ Icc 0 T, ‖F t‖ ≤ D := by
  obtain ⟨_,_,_,_,b,_,hf,hF,_⟩ := e
  exact ⟨b,fun _ ht => hF.bound ht hf.nn (by simpa [weight] using hf.le _ ht)⟩

/-- Existence and uniqueness are on the closed interval, so no conditions
on the arbitrary extension of a path beyond the terminal time are needed. -/
theorem Setup.transport (A : Setup q m V η) (hT : 0 ≤ T) (h : Damping T θ)
    (x : Gas) (hn : Source q m T N n a) :
    ∃ F, Equation q m univ T θ x N F ∧ F 0 = x ∧
      (∃ M, ∀ t ∈ Icc 0 T, ‖F t‖ ≤ M) ∧
      ∀ G, Equation q m univ T θ x N G → EqOn G F (Icc 0 T) := by
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  obtain ⟨F,hF,_⟩ := H.exists_solution hT h x hn
  exact ⟨F,hF,hF.initial hT,hF.bounded,fun _ hG => hG.unique hF H⟩

theorem Equation.sub (e : Equation q m S T θ x N F)
    (e' : Equation q m S T φ y P G) (H : Control q m S β η) :
    Equation q m S T θ (x-y) (forcingDiff m θ φ N P G) (F-G) := by
  obtain ⟨h,n,f,a,b,hn,hf,hF,he⟩ := e
  obtain ⟨h',p,g,c,d,hp,hg,hG,he'⟩ := e'
  obtain ⟨B,hB⟩ := hn.difference hp h h' hG hg
  refine ⟨h,_,_,B,b+d,hB,hf.sub hg,?_,Along.sub H hf hg he he'⟩
  intro t ht
  filter_upwards [hF t ht, hG t ht, Lp.coeFn_sub (F t) (G t)] with z hz hw hd
  simp only [Pi.sub_apply, hz, hw, density, hd, sub_div]


/-- A comparison estimate in elapsed time. For S = tailSet V this has the
decay rate of W. For the unrestricted kernel we use a finite-window growth
rate. Decay on the projected fast space belongs to spectral splitting. -/
theorem Equation.estimate (e : Equation q m S T θ x N F) (H : Control q m S β η)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hB : 0 ≤ B)
    (hs : ∀ s ∈ Ioo 0 t, weight β t s * ‖N s‖ ≤ B) :
    ‖F t‖ ≤ (weight β t 0 * ‖x‖ + B) / η := by
  obtain ⟨n,_,_,_,hn,_⟩ := e.2
  have hb : Budget q m β t n B := by
    refine ⟨hn.meas,hB,fun s h => ?_⟩
    filter_upwards [hn.le (show s ∈ Icc 0 T from ⟨h.1.le,h.2.le.trans ht.2⟩)] with z hz
    refine (mul_le_mul_of_nonneg_left hz (weight_pos _ _ _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hs s h) ((frequency m).nu_pos _).le
  exact (e.rep H hn).bound ht (div_nonneg
    (add_nonneg (mul_nonneg (weight_pos _ _ _).le (norm_nonneg x)) hB) H.pos.le)
    (solve_at H (e.1.restrict ht.2) ht.1 x hb)

theorem Equation.difference_estimate (e : Equation q m S T θ x N F)
    (e' : Equation q m S T φ y P G) (H : Control q m S β η)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hB : 0 ≤ B)
    (hs : ∀ s ∈ Ioo 0 t, weight β t s *
      (dist (N s) (P s) + dist (θ s) (φ s) * (‖G s‖ / (frequency m).c)) ≤ B) :
    dist (F t) (G t) ≤ (weight β t 0 * dist x y + B) / η := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (e.sub e' H).estimate H ht hB (fun s h =>
    (mul_le_mul_of_nonneg_left (forcingDiff_bound m θ φ N P G s)
      (weight_pos _ _ _).le).trans (hs s h))

/-- Independent bounds on the terms at every terminal time, in the notation
of Lemma 2.2. This also gives the absolute convergence on each slice. -/
theorem Setup.W_series (A : Setup q m V η) (h : Damping T θ) (x : Gas)
    (hn : Source q m T N n a) (hβ : 0 ≤ β) (hr : ∀ v, β ≤ η * nu m v)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let W := term m θ (tailSet V) (free q m θ x n)
    ∀ᵐ z : Phase, Summable (fun j => |W j (t,z)|) ∧
      ∀ j, |W j (t,z)| * poly q z.2 ≤
        ratio η ^ j * ((weight β t 0 * ‖x‖ + past β t N) / (1-η)) := by
  let H := A.tail hr
  have hb := hn.budget hβ ht.2
  have h' := h.restrict ht.2
  have hf := free_bound H h' (le_refl ‖x‖) hb
  have h0 := add_nonneg (mul_nonneg (weight_pos β t 0).le (norm_nonneg x)) hb.nn
  have ht' : t ∈ Icc 0 t := ⟨ht.1,le_rfl⟩
  filter_upwards [H.summable h' h0 hf ht',
    ae_all_iff.mpr fun j => (H.term_bound h' hf j).le t ht'] with z hz hw
  exact ⟨hz, by simpa only [weight_self, one_mul, envelope] using hw⟩

/-- A.e. convergence of physical densities, with a uniform bound in Gas,
independent of representatives chosen for the input or output paths. -/
theorem Equation.convergence (H : Control q m S β η)
    {X : ℕ → Gas} {p : ℕ → Rep} {P U : ℕ → ℝ → Gas}
    (e : Equation q m S T θ x N F) (eu : ∀ j, Equation q m S T θ (X j) (P j) (U j))
    (hx : ‖x‖ ≤ a) (hX : ∀ j, ‖X j‖ ≤ a)
    (hn : Source q m T N n b) (hp : ∀ j, Source q m T (P j) (p j) b)
    (ex : ∀ᵐ z, Tendsto (fun j => density q (X j) z) atTop (𝓝 (density q x z)))
    (en : Lim T p n) :
    (∃ D : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ‖U j t‖ ≤ D) ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ z, Tendsto (fun j => density q (U j t) z) atTop
        (𝓝 (density q (F t) z)) := by
  have he := solve_limit H e.1 hX hx (fun j => (hp j).star) hn.star ex en
  have hb (j) := (solve_bound H e.1 (hX j) ((hp j).star.budget β)).reweight 0
  refine ⟨⟨_,fun j t ht => ((eu j).rep H (hp j)).bound ht (hb j).nn ?_⟩, ?_⟩
  · simpa [weight] using (hb j).le t ht
  · intro t ht
    filter_upwards [he t ht,e.rep H hn t ht,
      ae_all_iff.mpr fun j => (eu j).rep H (hp j) t ht] with z hz hw hv
    simpa only [hw,hv] using hz


/-- The decomposition for *any* bounded characteristic solution. The W
path is an actual Gas path, the correction represents F-W, and the kernel
in the convolution represents S(t-s) applied to the lifted compact source.
All eligible rates β hold for the very same W. -/
theorem Setup.decomposition (A : Setup q m V η) (hT : 0 ≤ T)
    {L : Spectrum.Flow} {C : ℝ} (hL : Spectrum.linearFlow m L) (hX : LocalX m L T C)
    (hn : Source q m T N n a) (e : Equation q m univ T θ x N F) :
    let w := solve q m θ (tailSet V) x n
    let z := solve q m θ univ 0 (core m V w)
    ∃ (W : ℝ → Gas) (U : ℝ → Spectrum.Space) (p : ℝ × ℝ × Phase → ℝ),
      Equation q m (tailSet V) T θ x N W ∧ Represents q T W w ∧
      Represents q T (F - W) z ∧ Convolution m L T θ (core m V w) z U p ∧
      (∀ β, 0 ≤ β → (∀ v, β ≤ η * nu m v) → ∀ t ∈ Icc 0 T,
        ‖W t‖ ≤ (weight β t 0 * ‖x‖ + past β t N) / η) ∧
      (∃ D : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ y : Phase, |z (t,y)| * Xweight m y.2 ≤ D) := by
  intro w z
  obtain ⟨_,_,⟨H⟩,⟨K'⟩⟩ := A.both
  obtain ⟨W,hW,ew⟩ := K'.exists_solution hT e.1 x hn
  obtain ⟨_,_,hw,hz,he,_⟩ := A.lemma22 e.1 x hn
  obtain ⟨_,hb⟩ := hw.1
  obtain ⟨U,p,hp,d,hd,hu⟩ := A.Z_formula e.1 hL hX hb hz
  refine ⟨W,U,p,hW,ew,?_,hp,fun _ hβ hr _ ht => W_estimate (A.tail hr) hβ e.1 hn ew ht,
    T * (C*d),fun _ ht => hp.X e.1 hX hd hu ht⟩
  intro t ht
  filter_upwards [he t ht, e.rep H hn t ht, ew t ht, Lp.coeFn_sub (F t) (W t)] with y hy hf hwy hs
  have h' : density q (F t) y = w (t,y) + z (t,y) := hf.symm.trans hy
  change z (t,y) = density q (F t - W t) y
  rw [show density q (F t - W t) y = density q (F t) y - density q (W t) y by
    simp only [density,hs,Pi.sub_apply,sub_div], h', ← hwy, add_sub_cancel_left]

/-- A uniform bound on the data also bounds the a.e. limit. -/
theorem gas_limit_bound {X : ℕ → Gas} (hX : ∀ j, ‖X j‖ ≤ a)
    (ex : ∀ᵐ z, Tendsto (fun j => density q (X j) z) atTop (𝓝 (density q x z))) :
    ‖x‖ ≤ a := by
  apply Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (hX 0))
  filter_upwards [ex,ae_all_iff.mpr fun j => gas_le (X j)] with z hz hw
  have ht : Tendsto (fun j => X j z) atTop (𝓝 (x z)) := by
    have hp := Real.rpow_pos_of_pos (bracket_pos z.2) q
    simpa only [density, div_mul_cancel₀ _ hp.ne'] using hz.mul_const (bracket z.2 ^ q)
  exact le_of_tendsto' ht.norm fun j => (hw j).trans (hX j)

/-- Raw starred Gas values converge a.e. on each slice. This version needs
no separate source or norm bound on the limiting data beyond measurability. -/
theorem Setup.bounded_convergence (A : Setup q m V η)
    {X : ℕ → Gas} {p : ℕ → Rep} {P U : ℕ → ℝ → Gas}
    (e : Equation q m univ T θ x N F)
    (eu : ∀ j, Equation q m univ T θ (X j) (P j) (U j))
    (hX : ∀ j, ‖X j‖ ≤ a) (hp : ∀ j, Source q m T (P j) (p j) b)
    (ex : ∀ᵐ z, Tendsto (fun j => density q (X j) z) atTop (𝓝 (density q x z)))
    (en : ∀ t ∈ Icc 0 T, ∀ᵐ z, Tendsto (fun j => P j t z) atTop (𝓝 (N t z))) :
    (∃ D : ℝ, ∀ j, ∀ t ∈ Icc 0 T, ‖U j t‖ ≤ D) ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ z, Tendsto (fun j => density q (U j t) z) atTop
        (𝓝 (density q (F t) z)) := by
  obtain ⟨n,_,_,_,hn,_⟩ := e.2
  obtain ⟨_,_,⟨H⟩,_⟩ := A.both
  have hb : Source q m T N n b := by
    refine ⟨hn.meas, (hp 0).nn, fun t ht => ?_, hn.rep⟩
    apply Lp.norm_le_of_ae_bound_top (hp 0).nn
    filter_upwards [en t ht, ae_all_iff.mpr fun j => gas_le (P j t)] with z hz hw
    exact le_of_tendsto' hz.norm fun j => (hw j).trans ((hp j).bd t ht)
  refine Equation.convergence H e eu (gas_limit_bound hX ex) hX hb hp ex ?_
  intro t ht
  filter_upwards [en t ht, hn.rep t ht, ae_all_iff.mpr fun j => (hp j).rep t ht] with z hz hw hv
  simp only [hv, hw, density]
  exact (hz.div_const _).mul_const _


/-! ## Separation of the homogeneous term in W -/

def dampPath (θ : ℝ → ℝ) (f : Rep) : Rep := fun u => damp θ u.1 0 * f u

theorem Bound.dampPath (hf : Bound q 0 T f a) (h : Damping T θ) :
    Bound q 0 T (LinearSource.dampPath θ f) a := by
  refine ⟨((damp_meas h.meas).comp (measurable_fst.prodMk measurable_const)).mul hf.meas,
    hf.nn, fun t ht => ?_⟩
  filter_upwards [hf.le t ht] with z hz
  simp only [weight, neg_zero, zero_mul, Real.exp_zero, one_mul] at hz ⊢
  rw [LinearSource.dampPath, abs_mul, abs_of_pos (show 0 < damp θ t 0 from Real.exp_pos _),
    mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (poly_pos _ _).le)
    (h.le_one le_rfl ht.2)).trans hz

theorem step_dampPath (m : Maxwell) (S : Set Velocity) (h : Damping T θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (f : Rep) (z : Phase) :
    step m θ S (dampPath θ f) (t,z) = damp θ t 0 * step m 0 S f (t,z) := by
  unfold step D
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hk (w : Phase) : applyK m S (dampPath θ f) (s,w) =
      damp θ s 0 * applyK m S f (s,w) := by
    by_cases hw : w.2 ∈ S
    · simp only [applyK, indicator_of_mem hw, dampPath, K_mul]
    · simp [applyK,hw]
  simp only [kernelTime, line, hk, show damp 0 t s = 1 by simp [damp], one_mul]
  rw [← damp_chain h le_rfl hs.1.le hs.2.le ht.2]
  ring

theorem Mild.dampPath (e : Mild q m T 0 S x 0 f) (h : Damping T θ) :
    Mild q m T θ S x 0 (LinearSource.dampPath θ f) := by
  obtain ⟨⟨d,hd⟩,he⟩ := e
  refine ⟨⟨_,hd.dampPath h⟩, fun t ht => ?_⟩
  have zero (φ : ℝ → ℝ) (z : Phase) : D m φ 0 (t,z) = 0 := by
    simp [D, kernelTime, line]
  filter_upwards [he t ht] with z hz
  rw [Pi.add_apply, step_dampPath m S h ht, LinearSource.dampPath, hz]
  simp only [Pi.add_apply,free,initial,zero 0 z, zero θ z, show damp 0 t 0 = 1 by simp [damp]]
  ring

/-- Both series in the W formula use the actual cutoff collision operator.
The second is directly defined for starred data, with no truncation in v. -/
theorem Control.separate (H : Control q m S β η) (h : Damping T θ)
    (x : Gas) (hn : Star q m T n a) :
    EqAt T (solve q m θ S x n)
      (dampPath θ (solve q m 0 S x 0) + solve q m θ S 0 n) := by
  let u := solve q m θ S x n
  let v := dampPath θ (solve q m 0 S x 0)
  have eu : Mild q m T θ S x n u := solve_mild H h x hn
  have ev : Mild q m T θ S x 0 v :=
    (solve_mild H (zero_damping T) x (zero_star q m T)).dampPath h
  obtain ⟨_,hu⟩ := eu.1
  obtain ⟨_,hv⟩ := ev.1
  have ew : Mild q m T θ S 0 n (u-v) := by
    refine ⟨⟨_,hu.sub hv⟩,fun t ht => ?_⟩
    filter_upwards [eu.2 t ht,ev.2 t ht,H.step_sub h (hu.reweight β) (hv.reweight β) t ht,
      (flow_preserves (-t)).quasiMeasurePreserving.ae
        (Lp.coeFn_zero (E := ℝ) (p := ∞) (μ := (volume : Measure Phase)))] with z hz hw he h0
    have hi : initial q m θ 0 (t,z) = 0 := by
      simp only [initial,density,h0,Pi.zero_apply,zero_div,mul_zero]
    have hd : D m θ 0 (t,z) = 0 := by simp [D,kernelTime,line]
    simp only [Pi.sub_apply, hz, hw, he, free, Pi.add_apply, hi, hd]
    ring
  intro t ht
  filter_upwards [ew.unique (solve_mild H h 0 hn) H h t ht] with z hz
  exact sub_eq_iff_eq_add'.mp hz

theorem Setup.W_decomposition (A : Setup q m V η) (h : Damping T θ)
    (x : Gas) (hn : Star q m T n a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ z, solve q m θ (tailSet V) x n (t,z) =
      damp θ t 0 * solve q m 0 (tailSet V) x 0 (t,z) +
        solve q m θ (tailSet V) 0 n (t,z) := by
  obtain ⟨_,_,_,⟨L⟩⟩ := A.both
  exact L.separate h x hn t ht

end ExactFluid.LinearSource
end
