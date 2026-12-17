import RitzPk.Completion.Public.SuppliedOriginalApproximation
import RitzPk.RawSupply
import RitzPk.Completion.Geometry.SuppliedChildAffineDerivatives

/-! The weaker curvature variant of the approximation argument for varying
domains. Neither polynomial geometry nor a lower bound on the mesh sizes is
needed. The original interpolants remain admissible after host replacement. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.WeakCurvature
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open CompatibleNodal WeightedApproximation RawSupply
open scoped Classical NNReal ENNReal Distributions Topology

variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

/-- The curvature parameter is relative to the first power of each
physical diameter, even on arbitrarily small cells. -/
structure Family (O Ω : TopologicalSpace.Opens (E d)) where
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ m, MappedMesh (domain m)
  inside : ∀ m, domain m ≤ Ω
  exhaustive : ∀ K : Set (E d), IsCompact K → K ⊆ (O : Set (E d)) →
    ∀ᶠ m in atTop, K ⊆ (domain m : Set (E d))
  fine : Tendsto (fun m => (mesh m).maxDiameter) atTop (𝓝 0)
  b : AffineBasis (Fin (d+1)) ℝ (E d)
  κ : ℝ
  pos : 0 < κ
  η : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ η m
  small : Tendsto η atTop (𝓝 0)
  late : ∀ᶠ m in atTop, (mesh m).FaceToFace ∧ (mesh m).CompatibleMaps ∧
    (mesh m).BoundaryFitted ∧ (mesh m).ShapeBound κ ∧
    ∀ i, let T := (mesh m).T i
         T.refCell = affineBasisHull b ∧
         (∀ x ∈ T.refCell, ContDiffAt ℝ 2 T.forward x) ∧
         (∀ x ∈ T.refCell, ‖iteratedFDeriv ℝ 2 T.forward x‖ ≤ η m * diam T.cell)

theorem Family.originalInside (B : Family O Ω) : O ≤ Ω := by
  intro x hx
  obtain ⟨m,hm⟩ := (B.exhaustive {x} isCompact_singleton (singleton_subset_iff.mpr hx)).exists
  exact B.inside m (hm (mem_singleton x))

theorem child {T : MappedCell d} {η L h : ℝ} (hη : 0 ≤ η)
    (hess : ∀ x ∈ T.refCell, ‖iteratedFDeriv ℝ 2 T.forward x‖ ≤ η * diam T.cell)
    (A : E d ≃ᵃ[ℝ] E d) (x : E d) (hx : A x ∈ T.refCell)
    (hc : diam T.cell * ‖A.linear.toContinuousLinearMap‖ ≤ L * h) :
    ‖iteratedFDeriv ℝ 2 (T.forward ∘ A) x‖ ≤
      (η * L * ‖A.linear.toContinuousLinearMap‖) * h := by
  apply (Geometry.ChildAffine.iteratedFDeriv_comp_affine_norm _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_right (hess _ hx) (sq_nonneg _)).trans
  calc
    _ = η * ‖A.linear.toContinuousLinearMap‖ * (diam T.cell * ‖A.linear.toContinuousLinearMap‖) := by ring
    _ ≤ η * ‖A.linear.toContinuousLinearMap‖ * (L*h) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

private theorem energy_le {D₀ : TopologicalSpace.Opens (E d)}
    (Rz : FixedRealization D₀) {f : E d → ℝ} {B : ℝ≥0}
    (hB : LipschitzWith B f) (K : Set (E d)) (hK : IsCompact K)
    (hKD : K⊆(D₀ : Set (E d))) (hfK : tsupport f⊆K)
    (hstar : ∀ (i : Fin Rz.mesh.n) (a : Fin (d+1)),
      f (physicalVertex Rz.mesh i a)≠0 → (Rz.mesh.T i).cell⊆K)
    {A H : ℝ} (hA : 0≤A) (hH : 0≤H)
    (hdiam : ∀i,diam (Rz.mesh.T i).cell≤H)
    (hcell : ∀i,∀ᵐ x ∂volume.restrict (Rz.mesh.T i).cell,
      ‖gradient (interpolant Rz.mesh f) x-gradient f x‖≤A*H) :
    errorEnergy Rz.mesh f≤
      ENNReal.ofReal ((B : ℝ)^2*H^2)*volume K+
        ENNReal.ofReal ((A*H)^2)*volume K := by
  have hall : ∀i : Fin Rz.mesh.n,∀ᵐ x ∂volume,
      x∈(Rz.mesh.T i).cell →
        ‖gradient (interpolant Rz.mesh f) x-gradient f x‖≤A*H :=
    fun i => (ae_restrict_iff' (Rz.mesh.T i).compactCell.measurableSet).mp (hcell i)
  have hgrad : ∀ᵐ x ∂volume,gradientError Rz.mesh f x≤
      K.indicator (fun _ => ENNReal.ofReal ((A*H)^2)) x := by
    filter_upwards [ae_all_iff.mpr hall] with x hx
    by_cases hxK : x∈K
    · have hxCover := subset_closure (hKD hxK)
      rw [Rz.mesh.cover] at hxCover
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxCover
      have he : ‖gradient (interpolant Rz.mesh f) x-gradient f x‖≤A*H :=
        hx i hi
      rw [Set.indicator_of_mem hxK]
      exact ENNReal.ofReal_le_ofReal
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA hH)).mpr he)
    · have hs := interpolant_tsupport_subset Rz f K hstar hK.isClosed
      have hI₀ := gradient_zero_off_tsupport (fun h => hxK (hs h))
      have hf₀ := gradient_zero_off_tsupport (fun h => hxK (hfK h))
      simp only [gradientError,hI₀,hf₀,sub_self,norm_zero,
        zero_pow (by decide : 2≠0),ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]
  have hval := lintegral_mono (μ := volume) (valueError_le Rz hB K hKD hfK hstar hH hdiam)
  have hg := lintegral_mono_ae hgrad
  have hc (a : ℝ≥0∞) : (∫⁻ x,K.indicator (fun _ : E d => a) x)=a*volume K := by
    rw [lintegral_indicator hK.measurableSet,lintegral_const,Measure.restrict_apply_univ]
  rw [hc] at hval hg
  exact add_le_add hval hg


private def regular {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D) (i : Fin M.n)
    (hd : 0 < d) {L : ℝ} (hL : 0 < L) (hb : CellBounds (M.T i) L)
    (hc : ∀ x ∈ (M.T i).refCell, ContDiffAt ℝ 2 (M.T i).forward x) :
    RegularCellExtension (M.T i) 2 where
  neighborhood := {x | ContDiffAt ℝ 2 (M.T i).forward x}
  neighborhood_open := isOpen_iff_mem_nhds.mpr fun _ hx =>
    (show ContDiffAt ℝ 2 _ _ from hx).eventually (by simp)
  contains := fun x hx => hc x hx
  regular := fun _ hx => ContDiffAt.contDiffWithinAt hx
  nonsingular := by
    intro x hx
    let A := fderiv ℝ (M.T i).forward x
    have hi : Function.Injective A.toLinearMap := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      change A v = 0 at hv
      have h : diam (M.T i).cell / L * ‖v‖ ≤ ‖A v‖ := (hb.derivative x hx v).1
      rw [hv, norm_zero] at h
      exact norm_eq_zero.mp (le_antisymm
        (nonpos_of_mul_nonpos_right h (div_pos (Geometry.FixedChart.cell_diameter_pos hd M i) hL))
        (norm_nonneg _))
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap
      ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv,rfl⟩

theorem allLater_test_approximation (hd : 0<d) (B : Family O Ω)
    (k : ℕ) (hk : 1≤k)
    (φ : TestFunction O ℝ ⊤) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ m in atTop,∃v : extendedTrial (B.domain m) Ω (B.inside m) ((B.mesh m).pkStage k).V,
      ‖H01_inclusion B.originalInside (H01_test O φ)-(v : H01 Ω)‖<ε := by
  obtain ⟨a,L,ha,hL,hmetric⟩ := lemmaD hd B.b B.pos
  obtain ⟨r,hr,hreference⟩ :=
    Geometry.NormalizedReference.exists_reference_geometry_of_normalized_shape hd L B.κ hL B.pos
  obtain ⟨δ,hδ,hK,hKO⟩ := compact_test_support_enlargement O φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ)⊆K := self_subset_cthickening _
  obtain ⟨F,hF⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hregD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).fderiv_right (by norm_num)
  obtain ⟨D,hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hregD one_ne_zero
  let A : ℝ := (((d+1 : ℕ) : ℝ)/r)*((D : ℝ)+(F : ℝ)*L^2)*L
  have hA : 0≤A := by unfold A; positivity
  let H (m : ℕ) : ℝ := (B.mesh m).maxDiameter + B.η m
  let bound (m : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((F : ℝ)^2*(H m)^2)*volume K+
      ENNReal.ofReal ((A*H m)^2)*volume K
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,add_zero] using B.fine.add B.small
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
  filter_upwards [B.exhaustive K hK hKO,B.fine.eventually (gt_mem_nhds hδ),
    hbound.eventually (gt_mem_nhds hεsq),B.late,B.small.eventually (ge_mem_nhds ha)]
      with m hKm hsmall hbudget hm hη
  obtain ⟨hf,hc,ht,hs,hT⟩ := hm
  let M := B.mesh m
  have hb (i : Fin M.n) : CellBounds (M.T i) L :=
    hmetric _ (hT i).1 (Geometry.FixedChart.cell_diameter_pos hd M i) (hs i).1 (hs i).2
      (hT i).2.1 (fun x hx => ((hT i).2.2 x hx).trans (mul_le_mul_of_nonneg_right hη diam_nonneg))
  have hmet : M.MetricBounds L := ⟨hL,fun i => (hb i).secants⟩
  let φm : TestFunction (B.domain m) ℝ ⊤ :=
    ⟨φ,φ.contDiff,φ.hasCompactSupport,hφK.trans hKm⟩
  let Rz : FixedRealization (B.domain m) :=
    ⟨M,hf,hc,ht,_,Geometry.SuppliedFamily.closedCell_of_normalized hd M hmet⟩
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
      H01_inclusion B.originalInside (H01_test O φ) := by
    apply H01_value_injective Ω
    apply Lp.ext
    exact (testPairLinear_value_ae (B.domain m) φm).trans
      (testPairLinear_value_ae O φ).symm
  have hmax : 0 ≤ M.maxDiameter := (Geometry.FixedChart.diameters_pos hd M).2.le
  have heta : B.η m ≤ H m := le_add_of_nonneg_left hmax
  have hdiam : ∀ i, diam (Rz.mesh.T i).cell ≤ H m := fun i =>
    (cell_diameter_le_maximum Rz.mesh i).trans (le_add_of_nonneg_right (B.nonneg m))
  have hcell : ∀i,∀ᵐ x ∂volume.restrict (Rz.mesh.T i).cell,
      ‖gradient (interpolant Rz.mesh φm) x-gradient (φm : E d → ℝ) x‖≤ A*H m := by
    intro i
    let h := diam (M.T i).cell
    have hp : 0 < h := Geometry.FixedChart.cell_diameter_pos hd M i
    have hi := ae_normalized_inverse_derivative Rz i hL hp
      (fun x hx y hy => ((hb i).secants x hx y hy).1)
    have hg := hreference _ M i (hmet.2 i) (hs i).1 (hs i).2
    have hc2 : ∀ x ∈ (M.T i).refCell,
        ‖iteratedFDeriv ℝ 2 (M.T i).forward x‖ ≤ (B.η m/h)*h^2 := by
      intro x hx
      rw [show (B.η m/h)*h^2 = B.η m*h by field_simp]
      exact (hT i).2.2 x hx
    have hu := ControlledC2Nodal.ae_gradient_error_le Rz i (regular M i hd hL (hb i) (hT i).2.1)
      (div_nonneg (B.nonneg m) hp.le) hL.le hr hL.le hg.2.1 hg.1 hc2 hi
      hF (φ.contDiff.differentiable (by simp)) hD
    filter_upwards [hu] with x hx
    apply hx.trans
    have e : (D : ℝ)*h+(F : ℝ)*L^2*B.η m ≤ ((D : ℝ)+(F : ℝ)*L^2)*H m := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hdiam i) (by positivity))
        (mul_le_mul_of_nonneg_left heta (by positivity))
    let l : ℝ := ((d+1 : ℕ) : ℝ)/r
    change l*((D : ℝ)+(F : ℝ)*(B.η m/h)*L^2)*L*h ≤ l*((D : ℝ)+(F : ℝ)*L^2)*L*H m
    convert mul_le_mul_of_nonneg_left e (show 0 ≤ l*L by unfold l; positivity) using 1
    · field_simp
    · ring
  have henergy := energy_le Rz hF K hK hKm hφK hstar hA ((B.nonneg m).trans heta) hdiam hcell
  have hsquared : ENNReal.ofReal (‖H01_test (B.domain m) φm-(show H01 (B.domain m) from u.val)‖^2)<
      ENNReal.ofReal (ε^2) :=
    (H01_error_le_energy Rz.mesh φm u hu hDu).trans_lt (henergy.trans_lt hbudget)
  have hreal : ‖H01_test (B.domain m) φm-(show H01 (B.domain m) from u.val)‖<ε :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared)
  refine ⟨v,?_⟩
  change ‖H01_inclusion B.originalInside (H01_test O φ)-H01_inclusion (B.inside m) w‖<ε
  rw [←htest,←map_sub,(H01_inclusion (B.inside m)).norm_map]
  exact hreal

/-- Pass only the actual smooth-test closure of H01(O) through its
isometric inclusion. No closure statement for all H01(Omega) is used. -/
theorem allLater_original_approximation (hd : 0<d) (B : Family O Ω)
    (k : ℕ) (hk : 1≤k)
    (u : H01 O) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ m in atTop,∃v : extendedTrial (B.domain m) Ω (B.inside m) ((B.mesh m).pkStage k).V,
      ‖H01_inclusion B.originalInside u-(v : H01 Ω)‖<ε := by
  obtain ⟨φ,hφ⟩ := (mem_H01_iff_test_sequence O (u : GraphL2 d)).mp u.property
  have ht := H01_test_tendsto_of_pair O φ u hφ
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 ht (ε/2) (half_pos hε)
  have hnear : ‖H01_inclusion B.originalInside u-
      H01_inclusion B.originalInside (H01_test O (φ N))‖<ε/2 := by
    rw [←map_sub,(H01_inclusion B.originalInside).norm_map]
    have hn := hN N le_rfl
    simpa only [dist_eq_norm,norm_sub_rev] using hn
  filter_upwards [allLater_test_approximation hd B k hk (φ N) (ε/2) (half_pos hε)]
    with m hm
  obtain ⟨v,hv⟩ := hm
  refine ⟨v,?_⟩
  calc
    ‖H01_inclusion B.originalInside u-(v : H01 Ω)‖ =
        ‖(H01_inclusion B.originalInside u-
          H01_inclusion B.originalInside (H01_test O (φ N)))+
          (H01_inclusion B.originalInside (H01_test O (φ N))-(v : H01 Ω))‖ := by
      congr 1
      abel
    _≤‖H01_inclusion B.originalInside u-
        H01_inclusion B.originalInside (H01_test O (φ N))‖+
        ‖H01_inclusion B.originalInside (H01_test O (φ N))-(v : H01 Ω)‖ := norm_add_le _ _
    _<ε := by linarith

/-- The same actual original approximant is contained in the full
space of each completed stage, for any cofinal original index clock. -/
theorem original_approximation_on_replacements (hd : 0<d)
    (B : Family O Ω)
    (k : ℕ) (hk : 1≤k) (m : ℕ→ℕ) (hm : Tendsto m atTop atTop)
    (R : ∀J,OneHostReplacement (B.mesh (m J)))
    (u : H01 O) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ J in atTop,∃v : extendedTrial (B.domain (m J)) Ω (B.inside (m J))
        ((R J).mesh.pkStage k).V,
      ‖H01_inclusion B.originalInside u-(v : H01 Ω)‖<ε := by
  filter_upwards [hm.eventually (allLater_original_approximation hd B k hk u ε hε)]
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
    (B : Family O Ω)
    (k : ℕ) (hk : 1≤k) (m : ℕ→ℕ) (hm : Tendsto m atTop atTop)
    (R : ∀J,OneHostReplacement (B.mesh (m J))) :
    ∀u : H01 O,Tendsto (fun J =>
      ‖H01_gradient Ω (H01_inclusion B.originalInside u-
        (PhysicalStage.mapped (B.domain (m J)) (R J).mesh : PhysicalStage d k).ambientOperator
          Ω (B.inside (m J)) hd (H01_inclusion B.originalInside u))‖) atTop (𝓝 0) := by
  intro u
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (original_approximation_on_replacements (by omega) B k hk m hm R u ε hε)
  refine ⟨N,?_⟩
  intro J hJ
  obtain ⟨v,hv⟩ := hN J hJ
  let T : PhysicalStage d k := .mapped (B.domain (m J)) (R J).mesh
  letI := T.trial.finite
  have hb := innerFiniteTrialRitz_best_approximation T.trial.D Ω (B.inside (m J))
    T.trial.V hd T.trial.bounded (H01_inclusion B.originalInside u) v
  have he := hb.trans_lt
    ((Geometry.gradient_le_graph_norm Ω (H01_inclusion B.originalInside u-(v : H01 Ω))).trans_lt hv)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using! he


/-- Full norm convergence on a bounded ambient set. The restricted input
is not required to have zero trace on the computational domain. -/
theorem converges_on_replacements (hd : 2 ≤ d) (B : Family O Ω)
    (hb : Bornology.IsBounded (Ω : Set (E d)))
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (R : ∀ J, OneHostReplacement (B.mesh (m J))) (u : H01 O) :
    Tendsto (fun J => ‖H01_inclusion B.originalInside u -
      (PhysicalStage.mapped (B.domain (m J)) (R J).mesh : PhysicalStage d k).ambientOperator
        Ω (B.inside (m J)) hd (H01_inclusion B.originalInside u)‖) atTop (𝓝 0) := by
  obtain ⟨K,_,he⟩ := exists_H01_gradient_norm_equivalence hd Ω hb
  apply squeeze_zero (fun _ => norm_nonneg _) (fun j => (he _).2)
  simpa only [mul_zero] using
    (gradientConverges_on_original_replacements hd B k hk m hm R u).const_mul K

end RitzPk.Completion.Public.WeakCurvature
end
