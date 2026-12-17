import RitzPk.Completion.Public.TwinSmoothPlan
import RitzPk.Completion.Public.TwinAffineJoins
import RitzPk.Completion.Geometry.CellwiseLift
import RitzPk.Completion.Geometry.SurfaceLipCharts
import RitzPk.Polynomial.AffineSubstitution

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentReference Set
open scoped Classical Topology NNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

private theorem identity_boundary_realization (M : BoundaryFittedMesh D)
    (hne : (D : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (D : Set (E d))) :
    ∃ U : BoundaryRegularRealization D 1, ∀ i, (U.mesh.T i).forward = id := by
  have hr : interior (closure (D : Set (E d))) = (D : Set (E d)) := by
    apply regular_open_of_boundaryGraphs D.isOpen
    intro z hz
    obtain ⟨G,_⟩ := hLip z hz
    exact ⟨G⟩
  let f := Homeomorph.refl (E d)
  have hf : f '' (D : Set (E d)) = (D : Set (E d)) := by
    change id '' (D : Set (E d)) = _
    simp
  have hK : LipschitzWith 1 f := LipschitzWith.id
  have hJ : LipschitzWith 1 f.symm := LipschitzWith.id
  let A : ∀ s : simplicialTopCells M.complex,
      CellwiseLift.Chart 1 f (simplicialTopCellHull M.complex s) :=
    fun _ => ⟨id,univ,isOpen_univ,subset_univ _,contDiff_id.contDiffOn,fun _ _ => rfl⟩
  exact ⟨CellwiseLift.build M hne f hf hK hJ A le_rfl hr.symm,fun _ => rfl⟩

/-- Enumerate all actual boundary facets. Even if a witness of fittedness
was a lower dimensional face, the one-sided charts give facet coverage. -/
private theorem identity_presentation (hd : 2 ≤ d) {q : ℕ} (hq : 1 ≤ q)
    (U : BoundaryRegularRealization D 1) (hid : ∀ i, (U.mesh.T i).forward = id)
    (hne : (D : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (D : Set (E d))) :
    ∃ P : BoundaryPresentation D q, P.realization = U ∧ P.exactOn q P.originalSkeleton := by
  let N := U.mesh
  have hl : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (N.T i).forward (N.T i).refCell := by
    intro i
    obtain ⟨hp,hh⟩ := U.chartBiLipschitz i
    exact ⟨⟨_,hp.le⟩,LipschitzOnWith.of_dist_le_mul (fun x hx y hy => (hh x hx y hy).2)⟩
  let A := {a : Fin N.n × Finset (Fin (d+1)) //
    a.2.card = d ∧ N.physicalFace a.1 a.2 ⊆ frontier (D : Set (E d))}
  have cover : ∀ x ∈ frontier (D : Set (E d)), ∃ a : A, x ∈ N.physicalFace a.val.1 a.val.2 := by
    intro x hx
    obtain ⟨i,s,hs,ht,hx'⟩ := SurfaceChart.actual_boundary_facet hd hLip N U.boundaryFitted hl x hx
    exact ⟨⟨(i,s),hs,ht⟩,hx'⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty (by omega) D N.bounded hne
  obtain ⟨a,_⟩ := cover z hz
  letI : Fintype A := Fintype.ofFinite A
  let e := (Fintype.equivFin A).symm
  let P : BoundaryPresentation D q :=
    { realization := U
      oneSided := hLip
      count := Fintype.card A
      count_pos := Fintype.card_pos_iff.mpr ⟨a⟩
      cell := fun i => (e i).val.1
      face := fun i => (e i).val.2
      facet := fun i => (e i).property.1
      cover := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,hi⟩ := mem_iUnion.mp hx
          exact (e i).property.2 hi
        · intro hx
          obtain ⟨i,hi⟩ := cover x hx
          refine mem_iUnion.mpr ⟨e.symm i,?_⟩
          simpa only [Equiv.apply_symm_apply] using hi
      extension := fun i =>
        { map := id
          neighborhood := univ
          neighborhood_open := isOpen_univ
          contains := subset_univ _
          regular := contDiff_id.contDiffOn
          agrees := fun x _ => congrFun (hid (e i).val.1).symm x } }
  refine ⟨P,rfl,?_⟩
  intro i s _ _ j
  exact ⟨fun x => (AffineMap.id ℝ (E d)) x j,
    totalDegreeSpace_mono hq (affine_coordinate_mem (AffineMap.id ℝ (E d)) j),fun _ _ => rfl⟩

set_option maxHeartbeats 1600000 in
theorem affine_geometry {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
    (hd : 2 ≤ n+1) (M : BoundaryFittedMesh Ω) (hne : (Ω : Set (E (n+1))).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E (n+1)))) :
    ∃ R : SmoothAffineCoreRealization Ω, ∃ I : Grid.InitialReservoir (underlying R),
      I.support ⊆ R.core ∧ R.mesh.WholeMapAffine (I.subdivision.parent I.cell) ∧ SmoothTraces R := by
  obtain ⟨U,hid⟩ := identity_boundary_realization M hne hLip
  let F := U.toRegularRealization.toFixedRealization
  let I := Grid.initialReservoir (by omega : 0 < n+1) F
  have ha : F.mesh.WholeMapAffine (I.subdivision.parent I.cell) :=
    ⟨AffineMap.id ℝ (E (n+1)),fun x _ => congrFun (hid (I.subdivision.parent I.cell)) x⟩
  have reg (m : ℕ) (i : Fin U.mesh.n) : RegularCellExtension (U.mesh.T i) m := by
    refine ⟨univ,isOpen_univ,subset_univ _,?_,(U.regularCell i).nonsingular⟩
    rw [hid i]
    exact contDiff_id.contDiffOn
  let R : SmoothAffineCoreRealization Ω := ⟨realizationWithCore F I ha,reg⟩
  refine ⟨R,I,Subset.rfl,ha,?_⟩
  intro q hq
  obtain ⟨P,hP,he⟩ := identity_presentation hd hq U hid hne hLip
  obtain ⟨J,_⟩ := skeleton_joins hd hq P he
  refine ⟨P,J,?_,smooth_subpower R q⟩
  have h : P.realization.toRegularRealization.toFixedRealization = underlying R := by
    rw [hP] <;> rfl
  rw [← h]
  exact ⟨traceIdentity P⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
