import RitzMain.Realization.LipschitzMollification
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Filter
open scoped NNReal ENNReal Convolution Topology

variable {d : ℕ}

/-- Global scalar Lipschitz continuity makes the actual derivative norm
integrable on every compact reference body. -/
theorem lipschitz_derivative_integrableOn_compact
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {S : Set (E d)} (hS : IsCompact S) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖) S volume := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  apply (integrable_const (L : ℝ)).mono'
    (measurable_fderiv ℝ f).norm.aestronglyMeasurable.restrict
  exact Eventually.of_forall (fun x => by
    simpa only [norm_norm] using norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x))

theorem lipschitz_derivative_sq_integrableOn_compact
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {S : Set (E d)} (hS : IsCompact S) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) S volume := by
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  apply (integrable_const ((L : ℝ)^2)).mono'
    (((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable.restrict)
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)) 2)

/-- The literal normalized bump approximates a Lipschitz function with
the usual radius error.  No compact support of the input is required. -/
theorem lipschitz_normed_convolution_error
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (φ : ContDiffBump (0 : E d)) (x : E d) :
    dist ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume) x)
      (f x) ≤ (L : ℝ)*φ.rOut := by
  rw [LipschitzMollification.scalar_convolution_flip]
  apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)

/-- The derivative of the actual smooth convolution is bounded by
the L1 norm of the actual original derivative on the containing body.
The kernel vanishes pointwise outside that body. -/
theorem normed_convolution_derivative_le_gradient_mass
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    {S : Set (E d)} (hS : IsCompact S)
    (φ : ContDiffBump (0 : E d)) (M : ℝ) (hM : 0 ≤ M)
    (hcap : ∀ z : E d, ‖φ.normed volume z‖ ≤ M)
    (x : E d) (hball : ball x φ.rOut ⊆ S) :
    ‖fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      φ.normed volume) x‖ ≤ M*(∫ z in S, ‖fderiv ℝ f z‖) := by
  have hint := lipschitz_derivative_integrableOn_compact hf hS
  have hmass : 0 ≤ ∫ z in S, ‖fderiv ℝ f z‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM hmass)
  intro v
  rw [LipschitzMollification.fderiv_convolution_eq hf
    φ.contDiff_normed φ.hasCompactSupport_normed]
  let g : E d → ℝ := S.indicator
    (fun z => (M*‖v‖)*‖fderiv ℝ f z‖)
  have hg : Integrable g volume :=
    (integrable_indicator_iff hS.isClosed.measurableSet).mpr (hint.const_mul (M*‖v‖))
  calc
    _ ≤ ∫ z : E d, g z := by
      apply norm_integral_le_of_norm_le hg
      exact Eventually.of_forall (fun z => by
        by_cases hz : z ∈ S
        · unfold g
          rw [indicator_of_mem hz,norm_mul]
          calc
            _ ≤ (‖fderiv ℝ f z‖*‖v‖)*M :=
              mul_le_mul ((fderiv ℝ f z).le_opNorm v) (hcap (x-z))
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = (M*‖v‖)*‖fderiv ℝ f z‖ := by ring
        · have hzero : φ.normed volume (x-z) = 0 := by
            by_contra he
            have hs : x-z ∈ Function.support (φ.normed volume) := he
            rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hs
            apply hz
            apply hball
            simpa only [mem_ball,dist_comm z x,dist_eq_norm] using hs
          simp only [hzero,mul_zero,norm_zero,g,indicator_of_notMem hz,le_refl])
    _ = (M*‖v‖)*(∫ z in S, ‖fderiv ℝ f z‖) := by
      unfold g
      rw [integral_indicator hS.isClosed.measurableSet,integral_const_mul]
    _ = (M*(∫ z in S, ‖fderiv ℝ f z‖))*‖v‖ := by ring

private theorem homothety_displacement (c x : E d) {t : ℝ} (ht : 0 ≤ t) :
    dist x (AffineMap.homothety c (1-t) x) = t*dist x c := by
  rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,dist_eq_norm]
  have he : x-((1-t) • (x-c)+c)=t • (x-c) := by
    simp only [sub_smul,one_smul,smul_sub]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,dist_eq_norm]

/-- One constant precedes every scalar Lipschitz residual.  Full
closed-body point values are controlled modulo a single constant by
the actual derivative mass; in particular this controls every full
degree-k lattice node, including boundary and higher-order nodes. -/
theorem exists_lipschitz_oscillation_control
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hne : (interior S).Nonempty) (L : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E d → ℝ, LipschitzWith L f →
      ∀ x ∈ S, ∀ y ∈ S,
        |f x-f y| ≤ ε+C*(∫ z in S, ‖fderiv ℝ f z‖) := by
  obtain ⟨c,hc⟩ := hne
  let D : ℝ := Metric.diam S
  have hD : 0 ≤ D := Metric.diam_nonneg
  let A : ℝ := 4*((L : ℝ)+1)*(D+1)
  have hA : 0 < A := by dsimp only [A]; positivity
  let t : ℝ := min (1/2) (ε/A)
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε hA)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htA : t*A ≤ ε := (le_div_iff₀ hA).mp (min_le_right _ _)
  have htBudget : 4*(L : ℝ)*t*D ≤ ε := by
    have hbase : 4*(L : ℝ)*D ≤ A := by
      dsimp only [A]
      nlinarith [L.coe_nonneg]
    calc
      4*(L : ℝ)*t*D = (4*(L : ℝ)*D)*t := by ring
      _ ≤ A*t := mul_le_mul_of_nonneg_right hbase ht.le
      _ = t*A := mul_comm _ _
      _ ≤ ε := htA
  let a : E d →ᵃ[ℝ] E d := AffineMap.homothety c (1-t)
  let K : Set (E d) := a '' S
  have hKI : K ⊆ interior S := by
    rintro z ⟨x,hx,rfl⟩
    have h := hconv.combo_interior_self_mem_interior hc hx ht
      (show 0 ≤ 1-t by linarith) (by ring : t+(1-t)=1)
    convert h using 1
    dsimp only [a]
    rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
    simp only [sub_smul,one_smul,smul_sub]
    abel
  have hKS : K ⊆ S := hKI.trans interior_subset
  have hK : IsCompact K := hS.image a.continuous_of_finiteDimensional
  have hKconv : Convex ℝ K := Convex.affine_image a hconv
  obtain ⟨η,hη,hthick⟩ :=
    hK.exists_cthickening_subset_open isOpen_interior hKI
  let ρ : ℝ := min (η/2) (ε/(4*((L : ℝ)+1)))
  have hρ : 0 < ρ := lt_min (half_pos hη) (by positivity)
  have hρη : ρ ≤ η := (min_le_left _ _).trans (by linarith)
  have hρBudget : 4*(L : ℝ)*ρ ≤ ε := by
    have hsmall : ρ*(4*((L : ℝ)+1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [L.coe_nonneg]
  let φ : ContDiffBump (0 : E d) := ⟨ρ/2,ρ,half_pos hρ,half_lt_self hρ⟩
  obtain ⟨B,hB⟩ := (φ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuousOn
    (φ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous.continuousOn
  let M : ℝ := max 1 B
  have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hcap (z : E d) : ‖φ.normed volume z‖ ≤ M := by
    by_cases hz : z ∈ tsupport (φ.normed volume)
    · exact (hB z hz).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact hM
  refine ⟨max 1 (M*D),le_max_left _ _,?_⟩
  intro f hf x hx y hy
  let F : E d → ℝ := f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ.normed volume
  let gradientMass : ℝ := ∫ z in S, ‖fderiv ℝ f z‖
  have hE : 0 ≤ gradientMass := integral_nonneg (fun _ => norm_nonneg _)
  have hF : Differentiable ℝ F :=
    (φ.hasCompactSupport_normed.contDiff_convolution_right _
      (hf.continuous.locallyIntegrable (μ := volume))
      (φ.contDiff_normed (n := (⊤ : ℕ∞)))).differentiable (by simp)
  have hder (z : E d) (hz : z ∈ K) : ‖fderiv ℝ F z‖ ≤ M*gradientMass := by
    apply normed_convolution_derivative_le_gradient_mass hf hS φ M hM hcap z
    intro w hw
    apply interior_subset
    apply hthick
    apply mem_cthickening_of_dist_le w z η K hz
    exact (mem_ball.mp hw).le.trans hρη
  have hax : a x ∈ K := ⟨x,hx,rfl⟩
  have hay : a y ∈ K := ⟨y,hy,rfl⟩
  have hmiddle : dist (F (a x)) (F (a y)) ≤ (M*D)*gradientMass := by
    have hLip := hKconv.lipschitzOnWith_of_nnnorm_fderiv_le
      (C := ⟨M*gradientMass,mul_nonneg hM hE⟩) (fun z _ => hF z)
      (fun z hz => hder z hz)
    calc
      _ ≤ (M*gradientMass)*dist (a x) (a y) := hLip.dist_le_mul _ hax _ hay
      _ ≤ (M*gradientMass)*D := mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hS.isBounded (hKS hax) (hKS hay))
        (mul_nonneg hM hE)
      _ = (M*D)*gradientMass := by ring
  have hmove (z : E d) (hz : z ∈ S) :
      dist (f z) (f (a z)) ≤ (L : ℝ)*t*D := by
    calc
      _ ≤ (L : ℝ)*dist z (a z) := hf.dist_le_mul _ _
      _ = (L : ℝ)*(t*dist z c) := by
        unfold a
        rw [homothety_displacement c z ht.le]
      _ ≤ (L : ℝ)*(t*D) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem hS.isBounded hz (interior_subset hc)) ht.le)
        L.coe_nonneg
      _ = (L : ℝ)*t*D := by ring
  have hsmooth (z : E d) : dist (F z) (f z) ≤ (L : ℝ)*ρ :=
    lipschitz_normed_convolution_error hf φ z
  have hleft : dist (f x) (F (a x)) ≤ (L : ℝ)*t*D+(L : ℝ)*ρ := by
    have htri := dist_triangle (f x) (f (a x)) (F (a x))
    have hs := hsmooth (a x)
    rw [dist_comm (F (a x)) (f (a x))] at hs
    linarith [hmove x hx]
  have hright : dist (F (a y)) (f y) ≤ (L : ℝ)*ρ+(L : ℝ)*t*D := by
    have htri := dist_triangle (F (a y)) (f (a y)) (f y)
    have hm := hmove y hy
    rw [dist_comm (f y) (f (a y))] at hm
    linarith [hsmooth (a y)]
  have htotal : dist (f x) (f y) ≤ ε+(M*D)*gradientMass := by
    have htri := dist_triangle (f x) (F (a x)) (f y)
    have htri' := dist_triangle (F (a x)) (F (a y)) (f y)
    nlinarith
  rw [Real.dist_eq] at htotal
  exact htotal.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 (M*D)) hE) ε)

/-- The same fixed-body estimate in terms of the actual squared
gradient integral.  Young's elementary scalar inequality replaces a
Holder-exponent formula; the freely chosen error remains before f. -/
theorem exists_lipschitz_oscillation_energy_control
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hne : (interior S).Nonempty) (L : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E d → ℝ, LipschitzWith L f →
      ∀ x ∈ S, ∀ y ∈ S,
        |f x-f y| ≤ ε+C*(∫ z in S, ‖fderiv ℝ f z‖^2) := by
  obtain ⟨A,hA,hbound⟩ :=
    exists_lipschitz_oscillation_control S hS hconv hne L (ε/2) (half_pos hε)
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  let m : ℝ := (volume S).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let η : ℝ := ε/(2*A*(m+1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηsmall : A*η*m ≤ ε/2 := by
    calc
      A*η*m ≤ A*η*(m+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hApos.le hη.le)
      _ = ε/2 := by
        have hm1 : m+1 ≠ 0 := ne_of_gt (by positivity : 0 < m+1)
        dsimp only [η]
        field_simp [hApos.ne',hm1]
  refine ⟨max 1 (A*η⁻¹),le_max_left _ _,?_⟩
  intro f hf x hx y hy
  letI : IsFiniteMeasure (volume.restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top⟩
  have hi := lipschitz_derivative_integrableOn_compact hf hS
  have hi2 := lipschitz_derivative_sq_integrableOn_compact hf hS
  have hpoint (z : E d) : ‖fderiv ℝ f z‖ ≤ η+η⁻¹*‖fderiv ℝ f z‖^2 := by
    have hs := sq_nonneg (‖fderiv ℝ f z‖-η)
    have hm : η*(η+η⁻¹*‖fderiv ℝ f z‖^2) = η^2+‖fderiv ℝ f z‖^2 := by
      field_simp [hη.ne']
    nlinarith [norm_nonneg (fderiv ℝ f z)]
  have hmass : (∫ z in S, ‖fderiv ℝ f z‖) ≤
      η*m+η⁻¹*(∫ z in S, ‖fderiv ℝ f z‖^2) := by
    calc
      _ ≤ ∫ z in S, η+η⁻¹*‖fderiv ℝ f z‖^2 :=
        integral_mono_ae hi ((integrable_const η).add (hi2.const_mul η⁻¹))
          (Eventually.of_forall hpoint)
      _ = _ := by
        rw [integral_add (integrable_const η) (hi2.const_mul η⁻¹),integral_const_mul]
        simp only [integral_const,Measure.real,Measure.restrict_apply_univ,
          smul_eq_mul,m,mul_comm]
  have henergy : 0 ≤ ∫ z in S, ‖fderiv ℝ f z‖^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ ε/2+A*(∫ z in S, ‖fderiv ℝ f z‖) := hbound f hf x hx y hy
    _ ≤ ε/2+A*(η*m+η⁻¹*(∫ z in S, ‖fderiv ℝ f z‖^2)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmass hApos.le) _
    _ ≤ ε+(A*η⁻¹)*(∫ z in S, ‖fderiv ℝ f z‖^2) := by nlinarith
    _ ≤ ε+max 1 (A*η⁻¹)*(∫ z in S, ‖fderiv ℝ f z‖^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) henergy)

/-- Equality on a full convex closed body gives equality of the actual
derivatives almost everywhere there.  Only its null frontier is removed;
the extension is never required to agree away from the body. -/
theorem derivative_ae_eq_of_eqOn_convex
    {S : Set (E d)} (hconv : Convex ℝ S) {f g : E d → ℝ}
    (he : EqOn f g S) :
    fderiv ℝ f =ᵐ[volume.restrict S] fderiv ℝ g := by
  have hmeasure : volume.restrict S = volume.restrict (interior S) :=
    Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)).symm
  rw [hmeasure]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  have hnear : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      (fun y hy => he (interior_subset hy))
  exact hnear.fderiv_eq

theorem local_lipschitz_ae_differentiableAt
    {S : Set (E d)} (hconv : Convex ℝ S) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f S) :
    ∀ᵐ x ∂volume.restrict S, DifferentiableAt ℝ f x := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  have hmeasure : volume.restrict S = volume.restrict (interior S) :=
    Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)).symm
  rw [hmeasure]
  filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume)),
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hxin
  have hnear : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hxin)
      (fun y hy => he (interior_subset hy))
  exact (hx.hasFDerivAt.congr_of_eventuallyEq hnear).differentiableAt

theorem local_lipschitz_derivative_norm_bound
    {S : Set (E d)} (hconv : Convex ℝ S) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f S) :
    ∀ᵐ x ∂volume.restrict S, ‖fderiv ℝ f x‖ ≤ (L : ℝ) := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  filter_upwards [derivative_ae_eq_of_eqOn_convex hconv he] with x hx
  rw [hx]
  exact norm_fderiv_le_of_lipschitz ℝ hg

theorem local_lipschitz_derivative_sq_integrableOn
    {S : Set (E d)} (hS : IsCompact S) (hconv : Convex ℝ S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) S volume := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  apply (lipschitz_derivative_sq_integrableOn_compact hg hS).congr
  filter_upwards [derivative_ae_eq_of_eqOn_convex hconv he] with x hx
  rw [hx]

/-- The input need only be Lipschitz on the actual reference body.
The scalar extension and its AE derivative identification are derived. -/
theorem exists_local_lipschitz_oscillation_energy_control
    (S : Set (E d)) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hne : (interior S).Nonempty) (L : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : E d → ℝ, LipschitzOnWith L f S →
      ∀ x ∈ S, ∀ y ∈ S,
        |f x-f y| ≤ ε+C*(∫ z in S, ‖fderiv ℝ f z‖^2) := by
  obtain ⟨C,hC,hbound⟩ :=
    exists_lipschitz_oscillation_energy_control S hS hconv hne L ε hε
  refine ⟨C,hC,?_⟩
  intro f hf x hx y hy
  obtain ⟨g,hg,he⟩ := hf.extend_real
  have hder := derivative_ae_eq_of_eqOn_convex hconv he
  have henergy : (∫ z in S, ‖fderiv ℝ f z‖^2) =
      ∫ z in S, ‖fderiv ℝ g z‖^2 := by
    apply integral_congr_ae
    filter_upwards [hder] with z hz
    rw [hz]
  rw [he hx,he hy,henergy]
  exact hbound g hg x hx y hy

end RitzPk.Completion.CoordinateNecessity
