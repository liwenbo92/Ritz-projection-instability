import RitzPk.Completion.Geometry.SurfaceLipCharts
import RitzPk.Completion.Geometry.SuppliedFamilyPreparation
import RitzPk.Completion.Geometry.HeightErrorBounds
import RitzPk.Completion.Core.CompatibleNodalAssembly

/-!
# A literal surface P1 hierarchy on a given regular realization

Use the existing normalized dyadic meshes and their whole mapped
subdivisions. Restrict the compatible volume nodal interpolant to the
frontier. Reproduction of a boundary trace makes the entire previous
volume interpolant available on the boundary. Its restriction supplies
consecutive nesting without differentiating any transition map.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.SurfaceGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter CompatibleNodal
open scoped NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Cellwise continuity pastes on the closed union. No claim about
the arbitrary values outside the domain closure is needed. -/
theorem nodal_trace (R : FixedRealization D) (f : E d → ℝ) :
    BoundaryP1On R.mesh (interpolant R.mesh f) := by
  constructor
  · have hc : ContinuousOn (interpolant R.mesh f) (closure (D : Set (E d))) := by
      rw [R.mesh.cover]
      apply (locallyFinite_of_finite (fun i : Fin R.mesh.n => (R.mesh.T i).cell)).continuousOn_iUnion
        (fun i => (R.mesh.T i).compactCell.isClosed)
      intro i
      exact ((referencePiece R.mesh f i).continuous_of_finiteDimensional.comp_continuousOn
        (R.mesh.T i).inverseCont).congr (interpolant_on_cell R f i)
    exact hc.mono frontier_subset_closure
  · intro i s _hs _hf
    refine ⟨referencePiece R.mesh f i,?_⟩
    intro x hx
    have hx' := referenceFace_subset R.mesh i s hx
    rw [interpolant_on_cell R f i ((R.mesh.T i).mapsForward hx')]
    change referencePiece R.mesh f i ((R.mesh.T i).inverse ((R.mesh.T i).forward x)) = _
    rw [(R.mesh.T i).leftInverse hx']

theorem nodal_value (R : FixedRealization D) (f : E d → ℝ) (i : Fin R.mesh.n)
    (a : Fin (d+1)) :
    interpolant R.mesh f ((R.mesh.T i).forward (R.mesh.vertices i a)) =
      f ((R.mesh.T i).forward (R.mesh.vertices i a)) := by
  have hx : (R.mesh.T i).forward (R.mesh.vertices i a) ∈ (R.mesh.T i).cell :=
    physicalVertex_mem R.mesh i a
  rw [interpolant_on_cell R f i hx]
  change referencePiece R.mesh f i
    ((R.mesh.T i).inverse ((R.mesh.T i).forward (R.mesh.vertices i a))) = _
  rw [(R.mesh.T i).leftInverse (reference_vertex_mem R.mesh i a)]
  exact referencePiece_vertex R.mesh f i a

theorem facet (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : FixedRealization D) (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    ∃ (i : Fin R.mesh.n) (s : Finset (Fin (d+1))), s.card = d ∧
      R.mesh.physicalFace i s ⊆ frontier (D : Set (E d)) ∧ x ∈ R.mesh.physicalFace i s := by
  refine SurfaceChart.actual_boundary_facet hd hD R.mesh R.boundaryFitted ?_ x hx
  intro i
  refine ⟨⟨R.chartBound i,(R.chartBiLipschitz i).1.le⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  exact ((R.chartBiLipschitz i).2 u hu v hv).2

/-- A nodal difference estimate only needs the actual boundary
vertices of one incident facet. The comparator may be any trace. -/
theorem nodal_difference (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : FixedRealization D) (f g : E d → ℝ) (hg : BoundaryP1On R.mesh g)
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) (e : ℝ)
    (h : ∀ (i : Fin R.mesh.n) (v : Fin (d+1)),
      physicalVertex R.mesh i v ∈ frontier (D : Set (E d)) →
      dist x (physicalVertex R.mesh i v) ≤ R.mesh.maxDiameter →
      |f (physicalVertex R.mesh i v)-g (physicalVertex R.mesh i v)| ≤ e) :
    |interpolant R.mesh f x-g x| ≤ e := by
  obtain ⟨i,s,hs,hF,hxF⟩ := facet hd hD R x hx
  obtain ⟨u,hu,rfl⟩ := hxF
  obtain ⟨a,ha⟩ := (nodal_trace R f).2 i s hs hF
  obtain ⟨b,hb⟩ := hg.2 i s hs hF
  have huC := (R.mesh.T i).mapsForward (referenceFace_subset R.mesh i s hu)
  have hI : (a-b) '' R.mesh.referenceFace i s ⊆ Icc (-e) e := by
    rw [MappedMesh.referenceFace,(a-b).image_convexHull]
    apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    have hvR : R.mesh.vertices i v ∈ R.mesh.referenceFace i s :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hv)
    have hvF := hF (show (R.mesh.T i).forward (R.mesh.vertices i v) ∈
        R.mesh.physicalFace i s from ⟨_,hvR,rfl⟩)
    have hdist := (dist_le_diam_of_mem (R.mesh.T i).compactCell.isBounded
      huC (physicalVertex_mem R.mesh i v)).trans (cell_diameter_le_maximum R.mesh i)
    change a (R.mesh.vertices i v)-b (R.mesh.vertices i v) ∈ Icc (-e) e
    rw [← ha _ hvR,← hb _ hvR,nodal_value]
    exact abs_le.mp (h i v hvF hdist)
  rw [ha u hu,hb u hu]
  exact abs_le.mpr (hI (mem_image_of_mem _ hu))

theorem reproduce (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : FixedRealization D) (f : E d → ℝ) (hf : BoundaryP1On R.mesh f) :
    EqOn (interpolant R.mesh f) f (frontier (D : Set (E d))) := by
  intro x hx
  have h := nodal_difference hd hD R f f hf x hx 0 (by intros; simp)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem contraction (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : FixedRealization D) (f g : E d → ℝ) (e : ℝ)
    (hfg : HeightError (frontier (D : Set (E d))) f g e) :
    HeightError (frontier (D : Set (E d))) (interpolant R.mesh f)
      (interpolant R.mesh g) e := by
  intro x hx
  apply nodal_difference hd hD R f _ (nodal_trace R g) x hx
  intro i v hv _hdist
  change |f (physicalVertex R.mesh i v) -
    interpolant R.mesh g ((R.mesh.T i).forward (R.mesh.vertices i v))| ≤ e
  rw [nodal_value]
  exact hfg _ hv

/-- Use the previous *volume* nodal polynomial only on the boundary,
where its equality to the old trace has been proved. -/
theorem nested (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : FixedRealization D) (N : MappedMesh D)
    (S : MappedSubdivision (fun _ => 1) R.mesh.T (fun _ => 1) N.T)
    (f : E d → ℝ) (hf : BoundaryP1On R.mesh f) : BoundaryP1On N f := by
  refine ⟨hf.1,?_⟩
  intro i s _hs hF
  refine ⟨(referencePiece R.mesh f (S.parent i)).comp (S.reference i),?_⟩
  intro x hx
  have hxR := referenceFace_subset N i s hx
  have hxC := (N.T i).mapsForward hxR
  have hfront := hF (show (N.T i).forward x ∈ N.physicalFace i s from ⟨x,hx,rfl⟩)
  have he := reproduce hd hD R f hf hfront
  rw [← he,interpolant_on_cell R f (S.parent i) (S.subset i hxC)]
  change referencePiece R.mesh f (S.parent i)
    ((R.mesh.T (S.parent i)).inverse ((N.T i).forward x)) =
    referencePiece R.mesh f (S.parent i) (S.reference i x)
  rw [S.coordinate i _ hxC,(N.T i).leftInverse hxR]

theorem converges (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : ℕ → FixedRealization D)
    (hmesh : Tendsto (fun m => (R m).mesh.maxDiameter) atTop (𝓝 0))
    (f : E d → ℝ) (hf : ContinuousOn f (frontier (D : Set (E d)))) :
    Tendsto (fun m => heightDistance (frontier (D : Set (E d))) f
      (interpolant (R m).mesh f)) atTop (𝓝 0) := by
  have hc := SurfaceP1Hierarchy.frontier_isCompact (R 0).mesh.bounded
  have hu := hc.uniformContinuousOn_of_continuous hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ)] with m hm
  change dist (heightDistance (frontier (D : Set (E d))) f (interpolant (R m).mesh f)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (heightDistance_nonneg _ _ _)]
  refine lt_of_le_of_lt (heightDistance_le_of_error (half_pos hε).le ?_) (half_lt_self hε)
  intro x hx
  have hconst : BoundaryP1On (R m).mesh (fun _ => f x) := by
    refine ⟨continuousOn_const,?_⟩
    intro i s _hs _hF
    exact ⟨AffineMap.const ℝ (E d) (f x),fun _ _ => rfl⟩
  rw [abs_sub_comm]
  apply nodal_difference hd hD (R m) f (fun _ => f x) hconst x hx
  intro i v hy hxy
  rw [← Real.dist_eq,dist_comm]
  exact (hmod x hx _ hy (hxy.trans_lt hm)).le

end RitzPk.Completion.Geometry.SurfaceGrid

namespace RitzPk.Completion.Geometry.SurfaceP1Hierarchy
open RitzMain.Analysis.Sobolev Set CompatibleNodal FixedGrid
open scoped Topology
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- A supplied regular realization and the one-sided graph property
suffice. The fixed hierarchy is chosen before the height. -/
theorem exists_normalized_hierarchy (hd : 2 ≤ d)
    (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : BoundaryRegularRealization D 2) :
    ∃ Q : SurfaceP1Hierarchy D, Q.initial = R ∧
      ∃ L : ℝ, 0 < L ∧ ∀ m, (Q.mesh m).MetricBounds L := by
  have hd' : 0 < d := by omega
  let F := R.toFixedRealization
  let M := dyadicMesh F
  let T := SuppliedFamily.dyadicRealization hd' F
  obtain ⟨a,b,κ,L,ha,hb,hκ,_hL,hbounds⟩ := dyadic_uniform_bounds hd' F
  refine ⟨{
    initial := R
    mesh := M
    unchanged := dyadicFixedRefinement F
    consecutive := fun m => dyadicSubdivision F m 1
    boundary := fun m => (dyadicFixedRefinement F m).boundaryFitted
    a := a
    b := b
    shape := κ
    a_pos := ha
    b_pos := hb
    shape_pos := hκ
    sizes := ?_
    shapes := fun m => (hbounds m).1
    nodal := fun m => interpolant (M m)
    nodalValues := fun m f i v _ => SurfaceGrid.nodal_value (T m) f i v
    affine := fun m => SurfaceGrid.nodal_trace (T m)
    reproduce := fun m => SurfaceGrid.reproduce hd hD (T m)
    contraction := fun m f g e _ => SurfaceGrid.contraction hd hD (T m) f g e
    nested := fun m => SurfaceGrid.nested hd hD (T m) (M (m+1)) (dyadicSubdivision F m 1)
    converges := SurfaceGrid.converges hd hD T (dyadic_maxDiameter_tendsto hd' F)
    },rfl,L,_hL,fun m => (hbounds m).2.1⟩
  intro m i
  have hdiam := FixedChart.cell_diameter_bounds (M m) i
  have he : heightScale m = (2 : ℝ)⁻¹^m := by simp only [heightScale,one_div]
  rw [he]
  exact ⟨(hbounds m).2.2.1.trans hdiam.1,hdiam.2.trans (hbounds m).2.2.2⟩

theorem exists_hierarchy (hd : 2 ≤ d)
    (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (R : BoundaryRegularRealization D 2) :
    ∃ Q : SurfaceP1Hierarchy D, Q.initial = R := by
  obtain ⟨Q,hQ,_⟩ := exists_normalized_hierarchy hd hD R
  exact ⟨Q,hQ⟩

theorem exists_hierarchy_C2 (hd : 2 ≤ d)
    (hD : HasOneSidedRegularBoundary (D : Set (E d)) 2)
    (R : BoundaryRegularRealization D 2) :
    ∃ Q : SurfaceP1Hierarchy D, Q.initial = R := by
  refine exists_hierarchy hd ?_ R
  have hC2 : RitzMain.Geometry.HasOneSidedC2Boundary (D : Set (E d)) := by
    intro z hz
    obtain ⟨G,hG⟩ := hD z hz
    exact ⟨G,by simpa using hG⟩
  intro z hz
  obtain ⟨G,M,hG⟩ := hC2.exists_lipschitz_boundaryGraph hz
  exact ⟨G,M,hG.lipschitzOnWith⟩

end RitzPk.Completion.Geometry.SurfaceP1Hierarchy
