import RitzPk.Completion.Public.FlowWithHierarchy
import RitzPk.Completion.Geometry.GaugeRealizationC2
import RitzPk.Completion.Public.TrueHeightAssembly
import RitzPk.Completion.Geometry.CellwiseLiftSecant
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.P18
open scoped NNReal Topology Classical

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

theorem flow_with_volume_charts (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ P : FixedFlowHeight Ω, ∃ Q : SurfaceP1Hierarchy P.proxy,
      CellwiseLift.Volume2 Q.initial ∧ CellwiseLift.ProtectedBall Q.initial := by
  have hp : 0 < d := by omega
  obtain ⟨A⟩ := roughGauge_exists hp hΩ hne hLip
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨P,hP⟩ := fixed_flow_with_proxy hp hΩ hne B
  have hR : ∃ R : BoundaryRegularRealization P.proxy 2,
      CellwiseLift.Volume2 R ∧ CellwiseLift.ProtectedBall R := by
    rw [hP]
    exact B.proxy_realization_C2 hp hΩ hne
  obtain ⟨R,hr⟩ := hR
  obtain ⟨Q,hQ⟩ := SurfaceP1Hierarchy.exists_hierarchy_C2 hd (P.proxySmooth 2) R
  refine ⟨P,Q,?_⟩
  rw [hQ]
  exact hr

/-- A uniform strip budget first, a late level second. Only this single
embedded mesh is used. -/
theorem FixedFlowHeight.realize_true_cap (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (hd : 2 ≤ d) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2)
    (hcore : CellwiseLift.Volume2 Q.initial)
    (hprotected : CellwiseLift.ProtectedBall Q.initial) :
    ∃ R : BoundaryRegularRealization Ω 2, CellwiseLift.Volume2 R ∧ CellwiseLift.HasIdentityHost R := by
  have hp : 0 < d := by omega
  let b := CompatibleNodal.referenceBasis (Q.mesh 0) ⟨0,(Q.mesh 0).nPos⟩
  obtain ⟨B,hB⟩ := FixedFlowHeight.SurfaceFacet.uniform_true_tiles (P := P) Q hp hreg b
  obtain ⟨r,L,hr,hcharts⟩ := P.uniform_subgraph_charts hp P.heightLip
  obtain ⟨C,h,hvol⟩ := SplitPrism.volume_maps (P := P) Q (B.withCore Q) hp r hr L
  obtain ⟨z,ρ,hρ,hball,hfix⟩ := hprotected
  have hlim : Tendsto (fun m => Q.b * heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul Q.b
  have hsmall : ∀ᶠ m in atTop, Q.b * heightScale m < ρ :=
    hlim.eventually (gt_mem_nhds hρ)
  obtain ⟨m,hm,hdiam⟩ := (hvol.and hsmall).exists
  obtain ⟨W,hW⟩ := FixedFlowHeight.SurfaceFacet.assemble_C2 hd Q B m P.actual_short b (hB m)
  obtain ⟨Z,hZ,hparts⟩ := W.split_C2 P.actual_short hp
    (refinement_chart2 (Q.unchanged m) (CellwiseLift.Volume2.charts hcore)) hW
  have hz : z ∈ (P.proxy : Set (E d)) := hball (mem_ball_self hρ)
  have hz' : z ∈ (Z.U : Set (E d)) := by
    rw [Z.subgraph]
    exact P.actual_short.core_subset (subset_closure hz)
  have ha : ∀ i, z ∈ (Z.M.T i).cell → Z.M.WholeMapAffine i := by
    intro i hi
    rcases hparts i with ⟨j,hj⟩ | hs
    · unfold MappedMesh.WholeMapAffine
      rw [hj] at hi ⊢
      let A := Q.unchanged m
      refine ⟨A.reference j,?_⟩
      intro x hx
      have hx' : ((Q.mesh m).T j).forward x ∈ ball z ρ := by
        apply mem_ball.mpr
        exact lt_of_le_of_lt (dist_le_diam_of_mem ((Q.mesh m).T j).compactCell.isBounded
          (((Q.mesh m).T j).mapsForward hx) hi) ((Q.sizes m j).2.trans_lt hdiam)
      have he : ((Q.mesh m).T j).forward x =
          (Q.initial.mesh.T (A.parent j)).forward (A.reference j x) := A.forwardIdentity j hx
      refine he.trans (hfix (A.parent j) _ (A.referenceInto j hx) ?_)
      rwa [← he]
    · obtain ⟨w,hw,he⟩ := hs hi
      have hw' : w ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) P.upper :=
        ⟨hw.1,hw.2.1,hw.2.2.trans (P.heightRange _ hw.1).2⟩
      exfalso
      apply P.strip_outside w hw'
      rwa [he]
  have hc : HasUniformLipschitzBoundary (Z.U : Set (E d)) r L := by
    rw [Z.subgraph]
    exact hcharts P.height P.actual_short
  obtain ⟨X,_⟩ := hm Z hc
  have heq : Z.U = Ω := by
    apply TopologicalSpace.Opens.ext
    exact Z.subgraph.trans P.domain_eq.symm
  have hne' : (Z.U : Set (E d)).Nonempty := by rw [heq]; exact hne
  have hr' : (Z.U : Set (E d)) = interior (closure (Z.U : Set (E d))) := by
    symm
    apply regular_open_of_boundaryGraphs Z.U.isOpen
    intro z hz
    obtain ⟨G,_⟩ := hc.2 z hz
    exact ⟨G⟩
  have hout := CellwiseLift.of_secant Z.M Z.faces Z.compatible Z.boundary hne' hr' hZ ⟨z,hz',ha⟩ X
  rw [heq] at hout
  exact hout

/-- One-sided C² on the specified domain suffices for the construction. -/
theorem intrinsic_C2_identity_host (hd : 2 ≤ d)
    (hD : Bornology.IsBounded (D : Set (E d))) (hne : (D : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (D : Set (E d)) 2) :
    ∃ R : BoundaryRegularRealization D 2, CellwiseLift.Volume2 R ∧ CellwiseLift.HasIdentityHost R := by
  have h₁ : HasOneSidedRegularBoundary (D : Set (E d)) 1 := by
    intro z hz
    obtain ⟨G,hG⟩ := hreg z hz
    exact ⟨G,hG.of_le (by norm_num)⟩
  obtain ⟨P,Q,hcore,hprotected⟩ := flow_with_volume_charts hd hD hne (oneSided_lipschitz_of_C1 h₁)
  exact P.realize_true_cap Q hd hne hreg hcore hprotected

theorem intrinsic_C2_realization (hd : 2 ≤ d)
    (hD : Bornology.IsBounded (D : Set (E d))) (hne : (D : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (D : Set (E d)) 2) :
    ∃ R : BoundaryRegularRealization D 2, ∀ i, CellwiseLift.Chart2 (R.mesh.T i) := by
  obtain ⟨R,hR,_⟩ := intrinsic_C2_identity_host hd hD hne hreg
  exact ⟨R,CellwiseLift.Volume2.charts hR⟩

/-- The extension need not use the gauge level of the original flow.
The new hierarchy lives on exactly the prescribed proxy of that flow. -/
theorem FixedFlowHeight.prescribed_hierarchy (P : FixedFlowHeight Ω) (hd : 2 ≤ d) :
    ∃ Q : SurfaceP1Hierarchy P.proxy, CellwiseLift.Volume2 Q.initial ∧
      CellwiseLift.HasIdentityHost Q.initial := by
  obtain ⟨R,hR⟩ := intrinsic_C2_identity_host hd P.proxyBounded P.proxyNonempty (P.proxySmooth 2)
  obtain ⟨Q,hQ⟩ := SurfaceP1Hierarchy.exists_hierarchy_C2 hd (P.proxySmooth 2) R
  refine ⟨Q,?_⟩
  rw [hQ]
  exact hR

end RitzPk.Completion.Public
