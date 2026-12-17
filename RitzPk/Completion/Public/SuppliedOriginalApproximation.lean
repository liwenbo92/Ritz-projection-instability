import RitzPk.Completion.Core.ControlledC2NodalError
import RitzPk.Completion.Public.WeightedMappedApproximation
import RitzPk.Completion.Geometry.NormalizedReferenceGeometry
import RitzPk.Completion.Public.SuppliedScheduleInterface

/-!
# Approximation of the original domain in the same completed meshes

Only compact supports in O are exhausted. The original globally
normalized C2 meshes supply actual compact P1 interpolants. Their
ambient H01 representatives approximate the inclusion of H01(O); full
Pk inclusion carries each of them into any actual one-host replacement,
including its per-child reference normalization. No density on all of
Omega and no C2 estimate on a newly inserted cell are needed here.

The actual finite-dimensional Ritz best-approximation inequality is
applied only after that same-stage full-space inclusion. All source is
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedOriginalApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open CompatibleNodal WeightedApproximation
open scoped Classical NNReal ENNReal Distributions Topology

variable {d q k : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

/-- Same original mesh, with its already supplied finite chart bounds.
No uniform unscaled chart constant is asserted. -/
def realization (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (m : ℕ) : FixedRealization (B.domain m) where
  mesh := B.mesh m
  faceToFace := B.faceToFace m
  compatible := (P.compatible m).1
  boundaryFitted := (P.compatible m).2
  chartBound i := Classical.choose (B.individuallyBiLipschitz m i)
  chartBiLipschitz i := Classical.choose_spec (B.individuallyBiLipschitz m i)

/-- Integrate the actual cell estimates once on the common support
buffer, without multiplying by the number of cells. -/
theorem energy_le_of_cell_error {D₀ : TopologicalSpace.Opens (E d)}
    (Rz : FixedRealization D₀) {f : E d → ℝ} {B : ℝ≥0}
    (hB : LipschitzWith B f) (K : Set (E d)) (hK : IsCompact K)
    (hKD : K⊆(D₀ : Set (E d))) (hfK : tsupport f⊆K)
    (hstar : ∀ (i : Fin Rz.mesh.n) (a : Fin (d+1)),
      f (physicalVertex Rz.mesh i a)≠0 → (Rz.mesh.T i).cell⊆K)
    {A H : ℝ} (hA : 0≤A) (hH : 0≤H)
    (hdiam : ∀i,diam (Rz.mesh.T i).cell≤H)
    (hcell : ∀i,∀ᵐ x ∂volume.restrict (Rz.mesh.T i).cell,
      ‖gradient (interpolant Rz.mesh f) x-gradient f x‖≤A*diam (Rz.mesh.T i).cell) :
    errorEnergy Rz.mesh f≤
      ENNReal.ofReal ((B : ℝ)^2*H^2)*volume K+
        ENNReal.ofReal ((A*H)^2)*volume K := by
  have hall : ∀i : Fin Rz.mesh.n,∀ᵐ x ∂volume,
      x∈(Rz.mesh.T i).cell →
        ‖gradient (interpolant Rz.mesh f) x-gradient f x‖≤A*diam (Rz.mesh.T i).cell :=
    fun i => (ae_restrict_iff' (Rz.mesh.T i).compactCell.measurableSet).mp (hcell i)
  have hgrad : ∀ᵐ x ∂volume,gradientError Rz.mesh f x≤
      K.indicator (fun _ => ENNReal.ofReal ((A*H)^2)) x := by
    filter_upwards [ae_all_iff.mpr hall] with x hx
    by_cases hxK : x∈K
    · have hxCover := subset_closure (hKD hxK)
      rw [Rz.mesh.cover] at hxCover
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxCover
      have he : ‖gradient (interpolant Rz.mesh f) x-gradient f x‖≤A*H :=
        (hx i hi).trans (mul_le_mul_of_nonneg_left (hdiam i) hA)
      rw [Set.indicator_of_mem hxK]
      exact ENNReal.ofReal_le_ofReal
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA hH)).mpr he)
    · have hs := interpolant_tsupport_subset Rz f K hstar hK.isClosed
      have hI₀ := gradient_zero_off_tsupport (fun h => hxK (hs h))
      have hf₀ := gradient_zero_off_tsupport (fun h => hxK (hfK h))
      simp only [gradientError,hI₀,hf₀,sub_self,norm_zero,
        zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,bot_le,Set.indicator_of_notMem hxK,le_refl]
  have hval := lintegral_mono (μ := volume) (valueError_le Rz hB K hKD hfK hstar hH hdiam)
  have hg := lintegral_mono_ae hgrad
  have hc (a : ℝ≥0∞) : (∫⁻ x,K.indicator (fun _ : E d => a) x)=a*volume K := by
    rw [lintegral_indicator hK.measurableSet,lintegral_const,Measure.restrict_apply_univ]
  rw [hc] at hval hg
  exact add_le_add hval hg

/-- Original shape and normalized metric bounds give one actual
reference radius for all original domains, cells and indices. -/
theorem reference_and_inverse_bounds (hd : 0<d) (B : SuppliedMappedFamily Ω)
    (P : ControlledPolynomialSupply O B q) :
    ∃r : ℝ,0<r ∧ ∀m i,
      r≤physicalInradius ((B.mesh m).T i).refCell ∧
      diam ((B.mesh m).T i).refCell≤P.L ∧
      ∀ᵐ x ∂volume.restrict ((B.mesh m).T i).cell,
        diam ((B.mesh m).T i).cell*‖fderiv ℝ ((B.mesh m).T i).inverse x‖≤P.L := by
  obtain ⟨r,hr,hreference⟩ :=
    Geometry.NormalizedReference.exists_reference_geometry_of_normalized_shape
      hd P.L B.shape P.L_pos B.shape_pos
  refine ⟨r,hr,?_⟩
  intro m i
  have hg := hreference (B.domain m) (B.mesh m) i ((P.normalized m).2 i)
    (B.shapeBound m i).1 (B.shapeBound m i).2
  refine ⟨hg.1,hg.2.1,?_⟩
  exact ae_normalized_inverse_derivative (realization B P m) i P.L_pos
    (Geometry.FixedChart.cell_diameter_pos hd (B.mesh m) i)
    (fun x hx y hy => ((P.normalized m).2 i x hx y hy).1)

/-- The quantified source domain remains O. Every late original mesh
contains an actual full Pk approximant of its ambient zero extension. -/
theorem allLater_test_approximation (hd : 0<d) (B : SuppliedMappedFamily Ω)
    (P : ControlledPolynomialSupply O B q) (k : ℕ) (hk : 1≤k)
    (φ : TestFunction O ℝ ⊤) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ m in atTop,∃v : extendedTrial (B.domain m) Ω (B.inside m) ((B.mesh m).pkStage k).V,
      ‖H01_inclusion P.originalInside (H01_test O φ)-(v : H01 Ω)‖<ε := by
  obtain ⟨r,hr,hbounds⟩ := reference_and_inverse_bounds hd B P
  obtain ⟨δ,hδ,hK,hKO⟩ := compact_test_support_enlargement O φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ)⊆K := self_subset_cthickening _
  obtain ⟨F,hF⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hregD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).fderiv_right (by norm_num)
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hregD one_ne_zero
  let A : ℝ := (((d+1 : ℕ) : ℝ)/r)*
    ((D : ℝ)+(F : ℝ)*P.secondConstant*P.L^2)*P.L
  have hA : 0≤A := by
    have hC := P.secondConstant_nonneg
    have hL := P.L_pos.le
    dsimp only [A]
    positivity
  let H (m : ℕ) : ℝ := max (B.mesh m).maxDiameter 0
  let bound (m : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((F : ℝ)^2*(H m)^2)*volume K+
      ENNReal.ofReal ((A*H m)^2)*volume K
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using B.fine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hbound : Tendsto bound atTop (𝓝 0) := by
    have hv : Tendsto (fun m => ENNReal.ofReal ((F : ℝ)^2*(H m)^2)) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2≠0),mul_zero,ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hH.pow 2).const_mul ((F : ℝ)^2))
    have hg : Tendsto (fun m => ENNReal.ofReal ((A*H m)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hH.const_mul A).pow 2)
    simpa only [bound,zero_mul,zero_add] using
      (ENNReal.Tendsto.mul_const (b:=volume K) hv (Or.inr hK.measure_lt_top.ne)).add
        (ENNReal.Tendsto.mul_const (b:=volume K) hg (Or.inr hK.measure_lt_top.ne))
  have hεsq : (0 : ℝ≥0∞)<ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [P.exhaustive K hK hKO,B.fine.eventually (gt_mem_nhds hδ),
    hbound.eventually (gt_mem_nhds hεsq)] with m hKm hsmall hbudget
  let φm : TestFunction (B.domain m) ℝ ⊤ :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,hφK.trans hKm⟩
  let Rz := realization B P m
  have hstar : ∀ (i : Fin Rz.mesh.n) (a : Fin (d+1)),
      φm (physicalVertex Rz.mesh i a)≠0 → (Rz.mesh.T i).cell⊆K :=
    fun i a ha => active_cell_subset_thickening Rz.mesh φ hsmall.le i a ha
  obtain ⟨u,hu,hDu⟩ := exists_fullMappedPk_interpolant Rz φm K hstar
    1 le_rfl hK hKm
  let w : H01 (B.domain m) := u.val
  have hw : w∈((B.mesh m).pkStage k).V :=
    mappedP1_le_Pk Rz.mesh k hk u.property
  let v : extendedTrial (B.domain m) Ω (B.inside m) ((B.mesh m).pkStage k).V :=
    ⟨H01_inclusion (B.inside m) w,⟨w,hw,rfl⟩⟩
  have htest : H01_inclusion (B.inside m) (H01_test (B.domain m) φm)=
      H01_inclusion P.originalInside (H01_test O φ) := by
    apply H01_value_injective Ω
    apply Lp.ext
    exact (testPairLinear_value_ae (B.domain m) φm).trans
      (testPairLinear_value_ae O φ).symm
  have hdiam : ∀i,diam (Rz.mesh.T i).cell≤H m := fun i =>
    (cell_diameter_le_maximum Rz.mesh i).trans (le_max_left _ _)
  have hcell : ∀i,∀ᵐ x ∂volume.restrict (Rz.mesh.T i).cell,
      ‖gradient (interpolant Rz.mesh φm) x-gradient (φm : E d → ℝ) x‖≤
        A*diam (Rz.mesh.T i).cell := by
    intro i
    exact ControlledC2Nodal.ae_gradient_error_le Rz i (P.regular m i)
      P.secondConstant_nonneg P.L_pos.le hr P.L_pos.le
      (hbounds m i).2.1 (hbounds m i).1 (P.secondDerivative m i)
      (hbounds m i).2.2 hF (φ.contDiff.differentiable (by simp)) hD
  have henergy := energy_le_of_cell_error Rz hF K hK hKm hφK hstar
    hA (le_max_right _ _) hdiam hcell
  have hsquared : ENNReal.ofReal (‖H01_test (B.domain m) φm-(show H01 (B.domain m) from u.val)‖^2)<
      ENNReal.ofReal (ε^2) :=
    (H01_error_le_energy Rz.mesh φm u hu hDu).trans_lt (henergy.trans_lt hbudget)
  have hreal : ‖H01_test (B.domain m) φm-(show H01 (B.domain m) from u.val)‖<ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared)
  refine ⟨v,?_⟩
  change ‖H01_inclusion P.originalInside (H01_test O φ)-H01_inclusion (B.inside m) w‖<ε
  rw [←htest,←map_sub,(H01_inclusion (B.inside m)).norm_map]
  exact hreal

/-- Pass only the actual smooth-test closure of H01(O) through its
isometric inclusion. No closure statement for all H01(Omega) is used. -/
theorem allLater_original_approximation (hd : 0<d) (B : SuppliedMappedFamily Ω)
    (P : ControlledPolynomialSupply O B q) (k : ℕ) (hk : 1≤k)
    (u : H01 O) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ m in atTop,∃v : extendedTrial (B.domain m) Ω (B.inside m) ((B.mesh m).pkStage k).V,
      ‖H01_inclusion P.originalInside u-(v : H01 Ω)‖<ε := by
  obtain ⟨φ,hφ⟩ := (mem_H01_iff_test_sequence O (u : GraphL2 d)).mp u.property
  have ht := H01_test_tendsto_of_pair O φ u hφ
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 ht (ε/2) (half_pos hε)
  have hnear : ‖H01_inclusion P.originalInside u-
      H01_inclusion P.originalInside (H01_test O (φ N))‖<ε/2 := by
    rw [←map_sub,(H01_inclusion P.originalInside).norm_map]
    have hn := hN N le_rfl
    simpa only [dist_eq_norm,norm_sub_rev] using hn
  filter_upwards [allLater_test_approximation hd B P k hk (φ N) (ε/2) (half_pos hε)]
    with m hm
  obtain ⟨v,hv⟩ := hm
  refine ⟨v,?_⟩
  calc
    ‖H01_inclusion P.originalInside u-(v : H01 Ω)‖ =
        ‖(H01_inclusion P.originalInside u-
          H01_inclusion P.originalInside (H01_test O (φ N)))+
          (H01_inclusion P.originalInside (H01_test O (φ N))-(v : H01 Ω))‖ := by
      congr 1
      abel
    _≤‖H01_inclusion P.originalInside u-
        H01_inclusion P.originalInside (H01_test O (φ N))‖+
        ‖H01_inclusion P.originalInside (H01_test O (φ N))-(v : H01 Ω)‖ := norm_add_le _ _
    _<ε := by linarith

/-- The same actual original approximant is contained in the full
space of each completed stage, for any cofinal original index clock. -/
theorem original_approximation_on_replacements (hd : 0<d)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (k : ℕ) (hk : 1≤k) (m : ℕ→ℕ) (hm : Tendsto m atTop atTop)
    (R : ∀J,OneHostReplacement (B.mesh (m J)))
    (u : H01 O) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ J in atTop,∃v : extendedTrial (B.domain (m J)) Ω (B.inside (m J))
        ((R J).mesh.pkStage k).V,
      ‖H01_inclusion P.originalInside u-(v : H01 Ω)‖<ε := by
  filter_upwards [hm.eventually (allLater_original_approximation hd B P k hk u ε hε)]
    with J hJ
  obtain ⟨v,hv⟩ := hJ
  have hv' : (v : H01 Ω)∈extendedTrial (B.domain (m J)) Ω (B.inside (m J))
      ((R J).mesh.pkStage k).V := by
    obtain ⟨w,hw,he⟩ := v.property
    exact ⟨w,(R J).fullSpace_le k hw,he⟩
  exact ⟨⟨v,hv'⟩,hv⟩

/-- Actual ambient Ritz convergence for the original H01 inputs. This
does not assert convergence for ambient inputs supported outside O. -/
theorem gradientConverges_on_original_replacements (hd : 2≤d)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (k : ℕ) (hk : 1≤k) (m : ℕ→ℕ) (hm : Tendsto m atTop atTop)
    (R : ∀J,OneHostReplacement (B.mesh (m J))) :
    ∀u : H01 O,Tendsto (fun J =>
      ‖H01_gradient Ω (H01_inclusion P.originalInside u-
        (PhysicalStage.mapped (B.domain (m J)) (R J).mesh : PhysicalStage d k).ambientOperator
          Ω (B.inside (m J)) hd (H01_inclusion P.originalInside u))‖) atTop (𝓝 0) := by
  intro u
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (original_approximation_on_replacements (by omega) B P k hk m hm R u ε hε)
  refine ⟨N,?_⟩
  intro J hJ
  obtain ⟨v,hv⟩ := hN J hJ
  let T : PhysicalStage d k := .mapped (B.domain (m J)) (R J).mesh
  letI := T.trial.finite
  have hb := innerFiniteTrialRitz_best_approximation T.trial.D Ω (B.inside (m J))
    T.trial.V hd T.trial.bounded (H01_inclusion P.originalInside u) v
  have he := hb.trans_lt
    ((Geometry.gradient_le_graph_norm Ω (H01_inclusion P.originalInside u-(v : H01 Ω))).trans_lt hv)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using! he

end RitzPk.Completion.Public.SuppliedOriginalApproximation
