import RitzPk.Completion.Geometry.MatchedFacetIncidence

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open scoped Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Tangency of the actual closed facet gives a zero derivative within
that whole reference face, including its proper faces. -/
theorem piece_reference_scalar_stationary (P : BoundaryPresentation Ω q)
    (N : ClosedOriginalPieceNormals P) (hq : 1 ≤ q) (i : Fin P.count)
    {ξ : E d}
    (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i)) :
    HasFDerivWithinAt
      (fun η => inner ℝ (N.normal i ((P.realization.mesh.T (P.cell i)).forward ξ))
        ((P.extension i).map η)) (0 : E d →L[ℝ] ℝ)
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) ξ := by
  have hF := ((P.extension i).regular.contDiffAt
    ((P.extension i).neighborhood_open.mem_nhds ((P.extension i).contains hξ))).differentiableAt (by exact_mod_cast (show q≠0 by omega))
  let L : E d →L[ℝ] ℝ :=
    innerSL ℝ (N.normal i ((P.realization.mesh.T (P.cell i)).forward ξ))
  apply MixedJoin.hasFDerivWithinAt_zero_of_annihilates_chords
    (L.hasFDerivAt.comp ξ hF.hasFDerivAt)
  intro η hη
  change inner ℝ (N.normal i ((P.realization.mesh.T (P.cell i)).forward ξ))
    ((fderiv ℝ (P.extension i).map ξ) (η-ξ))=0
  exact N.tangent i ξ hξ (η-ξ) (Submodule.subset_span ⟨η,hη,ξ,hξ,rfl⟩)

/-- The original inverse is used only on its literal closed cell.
The fixed bi-Lipschitz estimate transports the zero first-order scalar
to the actual physical facet. -/
theorem piece_physical_scalar_stationary (P : BoundaryPresentation Ω q)
    (N : ClosedOriginalPieceNormals P) (hq : 1 ≤ q) (i : Fin P.count)
    {x : E d}
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i)) :
    HasFDerivWithinAt (fun y => inner ℝ (N.normal i x) y)
      (0 : E d →L[ℝ] ℝ)
      (P.realization.mesh.physicalFace (P.cell i) (P.face i)) x := by
  obtain ⟨ξ,hξ,rfl⟩ := hxi
  let T := P.realization.mesh.T (P.cell i)
  have hξ' : ξ ∈ T.refCell := FixedChart.referenceFace_subset _ _ _ hξ
  have hfaceCell : P.realization.mesh.physicalFace (P.cell i) (P.face i) ⊆ T.cell := by
    rintro _ ⟨η,hη,rfl⟩
    exact T.mapsForward (FixedChart.referenceFace_subset _ _ _ hη)
  have hback (η : E d) (hη : η ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i)) :
      T.inverse ((P.realization.mesh.T (P.cell i)).forward η)=η :=
    T.leftInverse (FixedChart.referenceFace_subset _ _ _ hη)
  apply MixedJoin.hasFDerivWithinAt_zero_of_lipschitz_pullback
    (S := P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (T := P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (y := (P.realization.mesh.T (P.cell i)).forward ξ)
    (f := fun η => inner ℝ (N.normal i (T.forward ξ)) ((P.extension i).map η))
    (φ := T.inverse) (x := ξ)
    (C := P.realization.chartBound (P.cell i)) ⟨ξ,hξ,rfl⟩
    ((T.inverseCont (T.forward ξ) (T.mapsForward hξ')).mono hfaceCell)
    (T.leftInverse hξ')
  · rintro _ ⟨η,hη,rfl⟩
    rw [hback η hη]
    exact hη
  · rintro _ ⟨η,hη,rfl⟩
    rw [hback η hη]
    exact congrArg (fun z => inner ℝ (N.normal i (T.forward ξ)) z)
      ((P.extension i).agrees hη).symm
  · exact piece_reference_scalar_stationary P N hq i hξ
  · exact (P.realization.chartBiLipschitz (P.cell i)).1
  · rintro _ ⟨η,hη,rfl⟩
    have hη' : η ∈ T.refCell := FixedChart.referenceFace_subset _ _ _ hη
    have h := ((P.realization.chartBiLipschitz (P.cell i)).2 η hη' ξ hξ').1
    have hC := (P.realization.chartBiLipschitz (P.cell i)).1
    have hbound := (div_le_iff₀ hC).mp h
    rw [hback η hη]
    simpa only [dist_eq_norm,mul_comm] using! hbound

/-- The given one-sided graph becomes C1 on a neighborhood whose actual
graph lies in the chosen facet. No compatibility of other facets'
normal representatives is required. -/
theorem exists_piece_projected_chart_C1 (P : BoundaryPresentation Ω q)
    (N : ClosedOriginalPieceNormals P) (hq : 1 ≤ q)
    (i : Fin P.count) (x : E d)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hxS : x ∉ P.originalSkeleton) :
    ∃ (G : BoundaryGraph (Ω : Set (E d)) x) (M : ℝ≥0)
      (V : Set (tangentSubspace G.axis)),
      LipschitzWith M G.height ∧ IsOpen V ∧ (0 : tangentSubspace G.axis) ∈ V ∧
      ContDiffOn ℝ 1 (fun u : tangentSubspace G.axis => G.height u) V ∧
      HasFDerivAt (fun u : tangentSubspace G.axis => G.height u)
        (MixedJoin.projectedGraphSlope G.axis (N.normal i x)) 0 ∧
      inner ℝ (N.normal i x) G.axis≠0 := by
  have hxBoundary : x ∈ frontier (Ω : Set (E d)) := by
    rw [← P.cover]
    exact mem_iUnion.mpr ⟨i,hxi⟩
  obtain ⟨W,hW,hxW,hcarrier⟩ := exists_frontier_neighborhood_in_facet P hxS i hxi
  obtain ⟨G,M,hG⟩ := PieceNormal.exists_global_lipschitz_boundaryGraph P.oneSided hxBoundary
  let φ : tangentSubspace G.axis → E d :=
    fun u => chartPoint x G.axis u (G.height u)
  have hheight : LipschitzWith M (fun u : tangentSubspace G.axis => G.height u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [Subtype.dist_eq] using hG.dist_le_mul (u : E d) (v : E d)
  have hφ : LipschitzWith (graphParameterFactor M) φ :=
    chartParameter_lipschitz x G.axis G.axis_unit hheight
  have hφ0 : φ 0=x := by simp [φ,chartPoint,G.height_zero]
  let V : Set (tangentSubspace G.axis) := φ ⁻¹' (Metric.ball x G.radius ∩ W)
  have hV : IsOpen V := (isOpen_ball.inter hW).preimage hφ.continuous
  have h0 : (0 : tangentSubspace G.axis) ∈ V := by
    change φ 0 ∈ Metric.ball x G.radius ∩ W
    rw [hφ0]
    exact ⟨Metric.mem_ball_self G.radius_pos,hxW⟩
  have hmaps : MapsTo φ V
      (P.realization.mesh.physicalFace (P.cell i) (P.face i)) := by
    intro u hu
    change φ u ∈ Metric.ball x G.radius ∩ W at hu
    apply hcarrier
    refine ⟨?_,hu.2⟩
    apply (G.frontier_iff_eq Ω.isOpen hG hu.1).mpr
    change inner ℝ G.axis (chartPoint x G.axis u (G.height u)-x)=
      G.height (tangentPart G.axis (chartPoint x G.axis u (G.height u)-x))
    rw [normalCoord_chartPoint x G.axis G.axis_unit,
      ← tangentProjection_coe G.axis G.axis_unit,tangentProjection_chartPoint]
  have hC : 0<(graphParameterFactor M : ℝ) :=
    zero_lt_one.trans_le (one_le_graphParameterFactor M)
  have hstationary : ∀ u ∈ V, HasFDerivAt
      (fun v => inner ℝ (N.normal i (φ u)) (φ v))
      (0 : tangentSubspace G.axis →L[ℝ] ℝ) u := by
    intro u hu
    have hw : HasFDerivWithinAt
        (fun v => inner ℝ (N.normal i (φ u)) (φ v))
        (0 : tangentSubspace G.axis →L[ℝ] ℝ) V u := by
      apply MixedJoin.hasFDerivWithinAt_zero_of_lipschitz_pullback
        (S := P.realization.mesh.physicalFace (P.cell i) (P.face i))
        (f := fun y => inner ℝ (N.normal i (φ u)) y) (φ := φ) (x := φ u)
        (C := (graphParameterFactor M : ℝ)) hu
        hφ.continuous.continuousWithinAt rfl hmaps (fun _ _ => rfl)
        (piece_physical_scalar_stationary P N hq i (hmaps hu)) hC
      intro v hv
      exact hφ.norm_sub_le v u
    exact hw.hasFDerivAt (hV.mem_nhds hu)
  have hn : ContinuousOn (fun u => N.normal i (φ u)) V :=
    (N.continuous i).comp hφ.continuous.continuousOn hmaps
  have hunit : ∀ u ∈ V, ‖N.normal i (φ u)‖=1 :=
    fun u hu => N.unit i (φ u) (hmaps hu)
  have htrans : inner ℝ (N.normal i x) G.axis≠0 := by
    simpa only [hφ0] using MixedJoin.graph_transverse_of_stationary_normal
      x G.axis (N.normal i (φ 0)) (fun u : tangentSubspace G.axis => G.height u)
      0 (hunit 0 h0) (hstationary 0 h0)
  refine ⟨G,M,V,hG,hV,h0,?_,?_,htrans⟩
  · exact MixedJoin.graph_height_contDiffOn_of_stationary_normal
      x G.axis (fun u : tangentSubspace G.axis => G.height u) V hV
      (fun u => N.normal i (φ u)) hn hunit hstationary
  · apply MixedJoin.graph_height_hasFDerivAt_of_stationary_normal
      x G.axis (N.normal i x) (fun u : tangentSubspace G.axis => G.height u) 0 htrans
    simpa only [hφ0] using hstationary 0 h0

/-- The actual volume-cell ray fixes the outward sign for this one
chosen facet. The ray remains in the closed cell; strict interior entry
at all closed-facet points is neither assumed nor needed. -/
theorem piece_normal_factor_pos_of_actual_side (P : BoundaryPresentation Ω q)
    (N : ClosedOriginalPieceNormals P) (i : Fin P.count)
    (x : E d)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (U : Set (E d)) (hU : IsOpen U) (hxU : x ∈ U)
    (f : E d → ℝ) (a : ℝ) (ha : a≠0)
    (hf : HasFDerivAt f (a • innerSL ℝ (N.normal i x)) x)
    (hcont : ContinuousOn f U) (hfzero : f x=0)
    (hside : ∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y<0) : 0<a := by
  obtain ⟨ξ,hξ,rfl⟩ := hxi
  obtain ⟨j,hj⟩ := PieceNormal.exists_facet_omitted_index P i
  let T := P.realization.mesh.T (P.cell i)
  let v := P.realization.mesh.vertices (P.cell i) j-ξ
  have hξ' : ξ ∈ T.refCell := FixedChart.referenceFace_subset _ _ _ hξ
  have hvertex : P.realization.mesh.vertices (P.cell i) j ∈ T.refCell := by
    rw [P.realization.mesh.refSimplex (P.cell i)]
    exact subset_convexHull ℝ _ (mem_range_self j)
  have hconvex : Convex ℝ T.refCell := by
    rw [P.realization.mesh.refSimplex (P.cell i)]
    exact convex_convexHull ℝ _
  have hT := ((P.realization.regularCell (P.cell i)).regular.contDiffAt
    ((P.realization.regularCell (P.cell i)).neighborhood_open.mem_nhds
      ((P.realization.regularCell (P.cell i)).contains hξ'))).differentiableAt (by norm_num)
  have hcomp := hf.comp ξ hT.hasFDerivAt
  have hray : Tendsto (fun t : ℝ => ξ+t • v) (𝓝[>] 0) (𝓝 ξ) := by
    have hc : ContinuousAt (fun t : ℝ => ξ+t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnonpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, f (T.forward (ξ+t • v))≤0 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ)<1)),
      (hT.continuousAt.tendsto.comp hray).eventually (hU.mem_nhds hxU)]
      with t ht ht1 htU
    have hcell : ξ+t • v ∈ T.refCell := by
      apply hconvex.segment_subset hξ' hvertex
      rw [segment_eq_image']
      exact ⟨t,⟨ht.le,ht1.le⟩,rfl⟩
    have hclosure : T.forward (ξ+t • v) ∈ closure (Ω : Set (E d)) := by
      rw [P.realization.mesh.cover]
      exact mem_iUnion.mpr ⟨P.cell i,T.mapsForward hcell⟩
    exact MixedJoin.local_sublevel_nonpos_on_closure hU hcont hside hclosure htU
  have hproduct : a*inner ℝ (N.normal i (T.forward ξ))
      ((fderiv ℝ T.forward ξ) v)≤0 := by
    apply le_of_tendsto_of_tendsto (directional_slope_tendsto hcomp v) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,hnonpositive] with t ht hnonpos
    simp only [Function.comp_apply,hfzero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hnonpos
  have hnegative : inner ℝ (N.normal i (T.forward ξ))
      ((fderiv ℝ T.forward ξ) v)<0 := N.outward i ξ hξ j hj
  have hanonneg : 0≤a := by
    by_contra h
    exact (not_lt_of_ge hproduct) (mul_pos_of_neg_of_neg (lt_of_not_ge h) hnegative)
  exact lt_of_le_of_ne hanonneg (Ne.symm ha)

theorem piece_definingFunction_off_skeleton (P : BoundaryPresentation Ω q)
    (N : ClosedOriginalPieceNormals P) (hq : 1 ≤ q)
    (i : Fin P.count) (x : E d)
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hxS : x ∉ P.originalSkeleton) :
    ∃ (U : Set (E d)) (f : E d → ℝ) (a : ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f x=0 ∧ 0<a ∧
      (∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y<0) ∧
      gradient f x=a • N.normal i x := by
  obtain ⟨G,M,V,hG,hV,h0,hheight,hheight0,htransverse⟩ :=
    exists_piece_projected_chart_C1 P N hq i x hxi hxS
  let p : E d → tangentSubspace G.axis :=
    fun y => tangentProjection G.axis G.axis_unit (y-x)
  let U : Set (E d) := Metric.ball x G.radius ∩ p ⁻¹' V
  let f : E d → ℝ := MixedJoin.projectedDefiningFunction x G.axis G.axis_unit
    (fun u : tangentSubspace G.axis => G.height u)
  let a : ℝ := (inner ℝ (N.normal i x) G.axis)⁻¹
  have hp : ContDiff ℝ 1 p :=
    (tangentProjection G.axis G.axis_unit).contDiff.comp (contDiff_id.sub contDiff_const)
  have hU : IsOpen U := isOpen_ball.inter (hV.preimage hp.continuous)
  have hxU : x ∈ U := by
    refine ⟨Metric.mem_ball_self G.radius_pos,?_⟩
    simpa only [p,mem_preimage,sub_self,map_zero] using h0
  have hf : ContDiffOn ℝ 1 f U := by
    have hlin : ContDiff ℝ 1 (fun y : E d => inner ℝ G.axis (y-x)) :=
      (innerSL ℝ G.axis).contDiff.comp (contDiff_id.sub contDiff_const)
    exact hlin.contDiffOn.sub (hheight.comp hp.contDiffOn (fun y hy => hy.2))
  have hfzero : f x=0 := by
    simp [f,MixedJoin.projectedDefiningFunction,G.height_zero]
  have hside : ∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y<0 := by
    intro y hy
    change y ∈ (Ω : Set (E d)) ↔ inner ℝ G.axis (y-x)-
      G.height (tangentProjection G.axis G.axis_unit (y-x) : E d)<0
    rw [G.mem_iff y hy.1,tangentProjection_coe]
    exact sub_neg.symm
  have hdf : HasFDerivAt f (a • innerSL ℝ (N.normal i x)) x :=
    MixedJoin.projectedDefiningFunction_hasFDerivAt x G.axis (N.normal i x)
      G.axis_unit (fun u : tangentSubspace G.axis => G.height u) htransverse hheight0
  have ha : 0<a := piece_normal_factor_pos_of_actual_side P N i x hxi U hU hxU f a
    (inv_ne_zero htransverse) hdf hf.continuousOn hfzero hside
  refine ⟨U,f,a,hU,hxU,hf,hfzero,ha,hside,?_⟩
  exact MixedJoin.projectedDefiningFunction_gradient x G.axis (N.normal i x)
    G.axis_unit (fun u : tangentSubspace G.axis => G.height u) htransverse hheight0

/-- Complete actual-target producer. All closed-piece normals are
constructed from the nonsingular original volume derivatives and actual
face extensions. The only excluded set is the literal proper skeleton. -/
theorem outwardNormal_off_originalSkeleton (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (x : E d)
    (hx : x ∈ frontier (Ω : Set (E d))) (hxS : x ∉ P.originalSkeleton) :
    ∃ n : E d, IsOutwardNormal Ω x n := by
  have hcover : x ∈ ⋃ i, P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
    rw [P.cover]
    exact hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hcover
  let N := PieceNormal.actualClosedPieceNormals hd hq P
  exact ⟨N.normal i x,N.unit i x hi,
    piece_definingFunction_off_skeleton P N hq i x hi hxS⟩

end RitzPk.Completion.Geometry.Matched
