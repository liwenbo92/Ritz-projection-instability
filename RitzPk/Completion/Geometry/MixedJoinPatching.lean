import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.MixedJoinSecantPasting
import RitzPk.Completion.Geometry.MixedJoinProjectedGraph
import RitzPk.Completion.Geometry.MixedJoinDefiningFunction
import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths

noncomputable section
set_option autoImplicit false
open scoped NNReal
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The linear tangent space of the ORIGINAL reference facet. Keeping
the whole span makes this condition independent of a chosen face basis. -/
def originalFacetDirections (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    Submodule ℝ (E d) :=
  Submodule.span ℝ {v | ∃ a ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
    ∃ b ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i), v = a-b}

/-- Actual outward normals on closed original facets, including their
one-sided limits at corners. The direction toward the opposite vertex
points strictly into this facet's inward reference half-space; at a
corner it need not point into the full simplex interior. Its image under
the actual volume derivative fixes the OUTWARD sign. This is a tangency and
orientation condition on existing maps, not C1 regularity of the whole
domain at a join. -/
structure ClosedOriginalPieceNormals (P : BoundaryPresentation Ω q) where
  normal : Fin P.count → E d → E d
  continuous : ∀ i, ContinuousOn (normal i)
    (P.realization.mesh.physicalFace (P.cell i) (P.face i))
  unit : ∀ i x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
    ‖normal i x‖ = 1
  tangent : ∀ i ξ, ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i) →
    ∀ v ∈ originalFacetDirections P i,
      inner ℝ (normal i ((P.realization.mesh.T (P.cell i)).forward ξ))
        ((fderiv ℝ (P.extension i).map ξ) v) = 0
  outward : ∀ i ξ, ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i) →
    ∀ j : Fin (d+1), j ∉ P.face i →
      inner ℝ (normal i ((P.realization.mesh.T (P.cell i)).forward ξ))
        ((fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ)
          (P.realization.mesh.vertices (P.cell i) j-ξ)) < 0

/-- The geometric normal data actually needed for C1 patching. These are
the existing literal mixed-join fields before polynomial exactness and
the selected-subcomplex representation are attached. Exposing this
producer separately lets another boundary presentation use the same
proved construction without asserting unsupported polynomial traces. -/
structure MixedJoinNormalData (P : BoundaryPresentation Ω q) where
  selected : Set (E d)
  closed : IsClosed selected
  piece : ClosedOriginalPieceNormals P
  normal : E d → E d
  agrees : ∀ i x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
    x ∉ selected → piece.normal i x=normal x
  normalContinuous : ContinuousOn normal (frontier (Ω : Set (E d)) \ selected)

/-- The source's mixed-join assumptions. Selected seams form a closed
union of original proper faces, with exact parametrized traces. The
actual oriented piece normals agree with one continuous field off that
set. Artificial refinement seams never enter the selected subcomplex. -/
structure LiteralMixedJoins (P : BoundaryPresentation Ω q) (geometryDegree : ℕ) where
  selected : Set (E d)
  closed : IsClosed selected
  original : ∃ A : Finset (Fin P.count × Finset (Fin (d+1))),
    (∀ a ∈ A, a.2 ⊂ P.face a.1) ∧ selected =
      ⋃ a ∈ A, P.realization.mesh.physicalFace (P.cell a.1) a.2
  exact : P.exactOn geometryDegree selected
  piece : ClosedOriginalPieceNormals P
  normal : E d → E d
  agrees : ∀ i x, x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i) →
    x ∉ selected → piece.normal i x = normal x
  normalContinuous : ContinuousOn normal (frontier (Ω : Set (E d)) \ selected)

namespace MixedJoinNormalData
variable {P : BoundaryPresentation Ω q} (D : MixedJoinNormalData P)

theorem normal_unit (x : E d)
    (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) : ‖D.normal x‖ = 1 := by
  have hcover : x ∈ ⋃ i, P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
    rw [P.cover]
    exact hx.1
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hcover
  rw [← D.agrees i x hi hx.2]
  exact D.piece.unit i x hi

/-- Compactness concerns the actual closed original face image. It uses
the original forward map only on the original reference cell. -/
theorem originalFace_isCompact (i : Fin P.count) :
    IsCompact (P.realization.mesh.physicalFace (P.cell i) (P.face i)) := by
  have href : IsCompact
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
    unfold MappedMesh.referenceFace
    exact ((P.face i).finite_toSet.image
      (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ
  exact href.image_of_continuousOn
    ((P.realization.mesh.T (P.cell i)).forwardCont.mono
      (FixedChart.referenceFace_subset _ _ _))

/-- The literal tangency field makes the normal scalar of the supplied
face extension stationary on the complete reference facet, including
corners. Ambient stationarity of that extension is not asserted. -/
theorem normal_reference_hasFDerivWithinAt_zero (hq : 1 ≤ q)
    (i : Fin P.count) {ξ : E d}
    (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (hxS : (P.realization.mesh.T (P.cell i)).forward ξ ∉ D.selected) :
    HasFDerivWithinAt
      (fun η => inner ℝ (D.normal ((P.realization.mesh.T (P.cell i)).forward ξ))
        ((P.extension i).map η))
      (0 : E d →L[ℝ] ℝ)
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) ξ := by
  have hF := ((P.extension i).regular.contDiffAt
    ((P.extension i).neighborhood_open.mem_nhds ((P.extension i).contains hξ))).differentiableAt (by exact_mod_cast (show q≠0 by omega))
  let N : E d →L[ℝ] ℝ :=
    innerSL ℝ (D.normal ((P.realization.mesh.T (P.cell i)).forward ξ))
  apply MixedJoin.hasFDerivWithinAt_zero_of_annihilates_chords
    (N.hasFDerivAt.comp ξ hF.hasFDerivAt)
  intro η hη
  change inner ℝ (D.normal ((P.realization.mesh.T (P.cell i)).forward ξ))
    ((fderiv ℝ (P.extension i).map ξ) (η-ξ))=0
  rw [← D.agrees i _ ⟨ξ,hξ,rfl⟩ hxS]
  apply D.piece.tangent i ξ hξ
  exact Submodule.subset_span ⟨η,hη,ξ,hξ,rfl⟩

/-- Transport the stationary scalar through the *original* inverse and
its original closed-cell Lipschitz bound. This proves first-order
normal secant control on an actual physical facet, without a local
ambient inverse, an implicit graph, or a domain normal witness. -/
theorem normal_originalFace_hasFDerivWithinAt_zero (hq : 1 ≤ q)
    (i : Fin P.count) {x : E d}
    (hxi : x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (hxS : x ∉ D.selected) :
    HasFDerivWithinAt (fun y => inner ℝ (D.normal x) y)
      (0 : E d →L[ℝ] ℝ)
      (P.realization.mesh.physicalFace (P.cell i) (P.face i)) x := by
  obtain ⟨ξ,hξ,rfl⟩ := hxi
  let T := P.realization.mesh.T (P.cell i)
  have hξ' : ξ ∈ T.refCell :=
    FixedChart.referenceFace_subset _ _ _ hξ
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
    (f := fun η => inner ℝ (D.normal (T.forward ξ)) ((P.extension i).map η))
    (φ := T.inverse) (x := ξ)
    (C := P.realization.chartBound (P.cell i)) ⟨ξ,hξ,rfl⟩
    ((T.inverseCont (T.forward ξ) (T.mapsForward hξ')).mono hfaceCell)
    (T.leftInverse hξ')
  · rintro _ ⟨η,hη,rfl⟩
    rw [hback η hη]
    exact hη
  · rintro _ ⟨η,hη,rfl⟩
    rw [hback η hη]
    exact congrArg (fun z => inner ℝ (D.normal (T.forward ξ)) z)
      ((P.extension i).agrees hη).symm
  · exact D.normal_reference_hasFDerivWithinAt_zero hq i hξ hxS
  · exact (P.realization.chartBiLipschitz (P.cell i)).1
  · rintro _ ⟨η,hη,rfl⟩
    have hη' : η ∈ T.refCell := FixedChart.referenceFace_subset _ _ _ hη
    have h := ((P.realization.chartBiLipschitz (P.cell i)).2 η hη' ξ hξ').1
    have hC := (P.realization.chartBiLipschitz (P.cell i)).1
    have hbound := (div_le_iff₀ hC).mp h
    rw [hback η hη]
    simpa only [dist_eq_norm,mul_comm] using! hbound

/-- The first-order tangent hyperplane is now proved for the actual
whole frontier. The already written finite closed-cover pasting theorem
is applied to the original physical facets, with no finite-crossing
assumption and no replacement of the actual open set. -/
theorem normal_frontier_hasFDerivWithinAt_zero (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) :
    HasFDerivWithinAt (fun y => inner ℝ (D.normal x) y)
      (0 : E d →L[ℝ] ℝ) (frontier (Ω : Set (E d))) x := by
  apply MixedJoin.hasFDerivWithinAt_of_finite_closed_cover
    (frontier (Ω : Set (E d)))
    (fun i : Fin P.count => P.realization.mesh.physicalFace (P.cell i) (P.face i))
    (fun y => inner ℝ (D.normal x) y) (0 : E d →L[ℝ] ℝ)
    (fun i => (originalFace_isCompact (P := P) i).isClosed)
    (by intro y hy; rw [P.cover]; exact hy) x
  intro i hxi
  exact (D.normal_originalFace_hasFDerivWithinAt_zero hq i hxi hx.2).mono
    inter_subset_right

theorem normal_secant_estimate (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ y in 𝓝[frontier (Ω : Set (E d))] x,
      |inner ℝ (D.normal x) (y-x)|≤ε*‖y-x‖ := by
  have h := (D.normal_frontier_hasFDerivWithinAt_zero hq x hx).isLittleO.def hε
  simpa only [ContinuousLinearMap.zero_apply,sub_zero,← inner_sub_right,
    Real.norm_eq_abs] using h

/-- The actual supplied one-sided Lipschitz chart becomes C1 on an open
projected neighborhood. Its graph is kept inside the chart ball and off
the selected closed set. The derivative is computed from the literal
normal, and transversality is proved from the physical secant theorem.

The open projected domain is the preimage of the actual admissible
physical neighborhood, so no quantitative radius or positive distance
to a possibly empty selected set has to be postulated. -/
theorem exists_projected_chart_C1 (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) :
    ∃ (G : BoundaryGraph (Ω : Set (E d)) x) (M : ℝ≥0)
      (V : Set (tangentSubspace G.axis)),
      LipschitzWith M G.height ∧ IsOpen V ∧ (0 : tangentSubspace G.axis) ∈ V ∧
      ContDiffOn ℝ 1 (fun u : tangentSubspace G.axis => G.height u) V ∧
      HasFDerivAt (fun u : tangentSubspace G.axis => G.height u)
        (MixedJoin.projectedGraphSlope G.axis (D.normal x)) 0 ∧
      inner ℝ (D.normal x) G.axis≠0 := by
  obtain ⟨G,M,hG⟩ := PieceNormal.exists_global_lipschitz_boundaryGraph P.oneSided hx.1
  let φ : tangentSubspace G.axis → E d :=
    fun u => chartPoint x G.axis u (G.height u)
  have hheight : LipschitzWith M (fun u : tangentSubspace G.axis => G.height u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simpa only [Subtype.dist_eq] using hG.dist_le_mul (u : E d) (v : E d)
  have hφ : LipschitzWith (graphParameterFactor M) φ :=
    chartParameter_lipschitz x G.axis G.axis_unit hheight
  have hφ0 : φ 0=x := by simp [φ,chartPoint,G.height_zero]
  let V : Set (tangentSubspace G.axis) :=
    φ ⁻¹' (Metric.ball x G.radius \ D.selected)
  have hV : IsOpen V :=
    (isOpen_ball.sdiff D.closed).preimage hφ.continuous
  have h0 : (0 : tangentSubspace G.axis) ∈ V := by
    change φ 0 ∈ Metric.ball x G.radius \ D.selected
    rw [hφ0]
    exact ⟨Metric.mem_ball_self G.radius_pos,hx.2⟩
  have hmaps : MapsTo φ V (frontier (Ω : Set (E d)) \ D.selected) := by
    intro u hu
    change φ u ∈ Metric.ball x G.radius \ D.selected at hu
    refine ⟨?_,hu.2⟩
    apply (G.frontier_iff_eq Ω.isOpen hG hu.1).mpr
    change inner ℝ G.axis (chartPoint x G.axis u (G.height u)-x)=
      G.height (tangentPart G.axis (chartPoint x G.axis u (G.height u)-x))
    rw [normalCoord_chartPoint x G.axis G.axis_unit,
      ← tangentProjection_coe G.axis G.axis_unit,tangentProjection_chartPoint]
  have hC : 0<(graphParameterFactor M : ℝ) :=
    zero_lt_one.trans_le (one_le_graphParameterFactor M)
  have hstationary : ∀ u ∈ V, HasFDerivAt
      (fun v => inner ℝ (D.normal (φ u)) (φ v))
      (0 : tangentSubspace G.axis →L[ℝ] ℝ) u := by
    intro u hu
    have hw : HasFDerivWithinAt
        (fun v => inner ℝ (D.normal (φ u)) (φ v))
        (0 : tangentSubspace G.axis →L[ℝ] ℝ) V u := by
      apply MixedJoin.hasFDerivWithinAt_zero_of_lipschitz_pullback
        (S := frontier (Ω : Set (E d)))
        (f := fun y => inner ℝ (D.normal (φ u)) y) (φ := φ) (x := φ u)
        (C := (graphParameterFactor M : ℝ)) hu
        hφ.continuous.continuousWithinAt rfl
        (fun v hv => (hmaps hv).1) (fun _ _ => rfl)
        (D.normal_frontier_hasFDerivWithinAt_zero hq (φ u) (hmaps hu)) hC
      intro v hv
      exact hφ.norm_sub_le v u
    exact hw.hasFDerivAt (hV.mem_nhds hu)
  have hn : ContinuousOn (fun u => D.normal (φ u)) V :=
    D.normalContinuous.comp hφ.continuous.continuousOn hmaps
  have hunit : ∀ u ∈ V, ‖D.normal (φ u)‖=1 :=
    fun u hu => D.normal_unit (φ u) (hmaps hu)
  have htrans : inner ℝ (D.normal x) G.axis≠0 := by
    simpa only [hφ0] using MixedJoin.graph_transverse_of_stationary_normal
      x G.axis (D.normal (φ 0)) (fun u : tangentSubspace G.axis => G.height u)
      0 (hunit 0 h0) (hstationary 0 h0)
  refine ⟨G,M,V,hG,hV,h0,?_,?_,htrans⟩
  · exact MixedJoin.graph_height_contDiffOn_of_stationary_normal
      x G.axis (fun u : tangentSubspace G.axis => G.height u) V hV
      (fun u => D.normal (φ u)) hn hunit hstationary
  · apply MixedJoin.graph_height_hasFDerivAt_of_stationary_normal
      x G.axis (D.normal x) (fun u : tangentSubspace G.axis => G.height u) 0 htrans
    simpa only [hφ0] using hstationary 0 h0

/-- The sign of the derived scalar is fixed by the original volume
chart and the supplied outward inequality. The ray toward an omitted
vertex lies in the *closed* original cell even at a facet corner; the
local sublevel function is therefore nonpositive on its physical image.
No claim that this ray enters the full cell interior is used. -/
theorem normal_factor_pos_of_actual_side
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected)
    (U : Set (E d)) (hU : IsOpen U) (hxU : x ∈ U)
    (f : E d → ℝ) (a : ℝ) (ha : a≠0)
    (hf : HasFDerivAt f (a • innerSL ℝ (D.normal x)) x)
    (hcont : ContinuousOn f U) (hfzero : f x=0)
    (hside : ∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y<0) : 0<a := by
  classical
  have hcover : x ∈ ⋃ i, P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
    rw [P.cover]
    exact hx.1
  obtain ⟨i,hi⟩ := mem_iUnion.mp hcover
  obtain ⟨ξ,hξ,rfl⟩ := hi
  have hjexists : ∃ j : Fin (d+1), j ∉ P.face i := by
    by_contra h
    push_neg at h
    have he : P.face i=Finset.univ := Finset.eq_univ_of_forall h
    have hc := P.facet i
    rw [he,Finset.card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨j,hj⟩ := hjexists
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
  have hproduct : a*inner ℝ (D.normal (T.forward ξ))
      ((fderiv ℝ T.forward ξ) v)≤0 := by
    apply le_of_tendsto_of_tendsto (directional_slope_tendsto hcomp v) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,hnonpositive] with t ht hnonpos
    simp only [Function.comp_apply,hfzero,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hnonpos
  have hnegative : inner ℝ (D.normal (T.forward ξ))
      ((fderiv ℝ T.forward ξ) v)<0 := by
    rw [← D.agrees i _ ⟨ξ,hξ,rfl⟩ hx.2]
    exact D.piece.outward i ξ hξ j hj
  have hanonneg : 0≤a := by
    by_contra h
    have hpos := mul_pos_of_neg_of_neg (lt_of_not_ge h) hnegative
    exact (not_lt_of_ge hproduct) hpos
  exact lt_of_le_of_ne hanonneg (Ne.symm ha)

/-- C1 regularity across a smooth original join is a CONCLUSION. The
scalar defining function also retains the correct side of the actual
domain and the prescribed outward normal. -/
theorem definingFunction (hd : 2 ≤ d) (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) :
    ∃ (U : Set (E d)) (f : E d → ℝ) (a : ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f x = 0 ∧ 0 < a ∧
      (∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y < 0) ∧
      gradient f x = a • D.normal x := by
  obtain ⟨G,M,V,hG,hV,h0,hheight,hheight0,htransverse⟩ :=
    D.exists_projected_chart_C1 hq x hx
  let p : E d → tangentSubspace G.axis :=
    fun y => tangentProjection G.axis G.axis_unit (y-x)
  let U : Set (E d) := Metric.ball x G.radius ∩ p ⁻¹' V
  let f : E d → ℝ := MixedJoin.projectedDefiningFunction x G.axis G.axis_unit
    (fun u : tangentSubspace G.axis => G.height u)
  let a : ℝ := (inner ℝ (D.normal x) G.axis)⁻¹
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
  have hdf : HasFDerivAt f (a • innerSL ℝ (D.normal x)) x :=
    MixedJoin.projectedDefiningFunction_hasFDerivAt x G.axis (D.normal x)
      G.axis_unit (fun u : tangentSubspace G.axis => G.height u) htransverse hheight0
  have ha : 0<a := D.normal_factor_pos_of_actual_side x hx U hU hxU f a
    (inv_ne_zero htransverse) hdf hf.continuousOn hfzero hside
  refine ⟨U,f,a,hU,hxU,hf,hfzero,ha,hside,?_⟩
  exact MixedJoin.projectedDefiningFunction_gradient x G.axis (D.normal x)
    G.axis_unit (fun u : tangentSubspace G.axis => G.height u) htransverse hheight0

/-- Actual outward normal from the geometric data alone. Exact trace
metadata is retained by the separate literal mixed-join adapter. -/
theorem normalValid (hd : 2 ≤ d) (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) :
    IsOutwardNormal Ω x (D.normal x) :=
  ⟨D.normal_unit x hx,D.definingFunction hd hq x hx⟩

end MixedJoinNormalData

namespace LiteralMixedJoins
variable {P : BoundaryPresentation Ω q} {geometryDegree : ℕ}
  (D : LiteralMixedJoins P geometryDegree)

/-- Forget only the trace and subcomplex metadata that the geometric
patching proof does not use. All normals, maps, and selected points are
literal unchanged data. -/
def toNormalData : MixedJoinNormalData P where
  selected := D.selected
  closed := D.closed
  piece := D.piece
  normal := D.normal
  agrees := D.agrees
  normalContinuous := D.normalContinuous

theorem normal_unit (x : E d)
    (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) : ‖D.normal x‖ = 1 := by
  exact D.toNormalData.normal_unit x hx

theorem definingFunction (hd : 2 ≤ d) (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) :
    ∃ (U : Set (E d)) (f : E d → ℝ) (a : ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f x = 0 ∧ 0 < a ∧
      (∀ y ∈ U, y ∈ (Ω : Set (E d)) ↔ f y < 0) ∧
      gradient f x = a • D.normal x := by
  exact D.toNormalData.definingFunction hd hq x hx

theorem normalValid (hd : 2 ≤ d) (hq : 1 ≤ q)
    (x : E d) (hx : x ∈ frontier (Ω : Set (E d)) \ D.selected) :
    IsOutwardNormal Ω x (D.normal x) :=
  ⟨D.normal_unit x hx,D.definingFunction hd hq x hx⟩

/-- Written assembly preserves the actual seam set, exact traces and
normal field. It uses the full written C1 patching producer above; local
elaboration and selected-declaration axiom acceptance remain required. -/
def toMixedJoins (hd : 2 ≤ d) (hq : 1 ≤ q) : P.MixedJoins geometryDegree where
  selected := D.selected
  closed := D.closed
  original := D.original
  exact := D.exact
  normal := D.normal
  normalValid := D.normalValid hd hq
  normalContinuous := D.normalContinuous

@[simp] theorem toMixedJoins_selected (hd : 2 ≤ d) (hq : 1 ≤ q) :
    (D.toMixedJoins hd hq).selected = D.selected := rfl

@[simp] theorem toMixedJoins_normal (hd : 2 ≤ d) (hq : 1 ≤ q) :
    (D.toMixedJoins hd hq).normal = D.normal := rfl

end LiteralMixedJoins

/-- The literal mixed class is assembled through the written geometric
patching producer, with no added domain-regularity hypothesis. This is
source implementation, not a kernel-acceptance receipt. -/
theorem rateClassM_of_literal (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne)
    (D : LiteralMixedJoins P q) : P.RateClassM :=
  ⟨hP,⟨D.toMixedJoins hd hq⟩⟩

theorem rateClassR_of_literal (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne)
    (D : LiteralMixedJoins P q) (hS : D.selected = ∅) : P.RateClassR :=
  ⟨hP,D.toMixedJoins hd hq,hS⟩

theorem rateClassE_of_literal (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne)
    (D : LiteralMixedJoins P q) (hS : D.selected = P.originalSkeleton) : P.RateClassE :=
  ⟨hP,D.toMixedJoins hd hq,hS⟩

end RitzPk.Completion.Geometry
