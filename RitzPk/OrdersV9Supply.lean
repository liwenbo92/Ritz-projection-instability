import RitzPk.OrdersV9Data
import RitzPk.Completion.Public.TwinSmoothGeometry
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Orders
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

theorem supply {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
    (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hn : (Ω : Set (E (n+1))).Nonempty)
    (h : (Nonempty (BoundaryFittedMesh Ω) ∧ HasOneSidedLipschitzBoundary (Ω : Set (E (n+1)))) ∨
      OneSidedSmoothBoundary Ω) :
    ∃ N, ∃ B : RitzPk.Presentation.Data Ω 1 N, FitV9.Orders.Smooth B ∧ Nonempty (B.Joins 1) := by
  rcases h with ⟨⟨M⟩,hl⟩|hs
  · obtain ⟨U,hid⟩ := identity_boundary_realization M hn hl
    obtain ⟨P,hP,_⟩ := identity_presentation hd (le_refl 1) U hid hn hl
    subst U
    apply FitV9.Orders.obtain_data P hd hb hn _ (Or.inl hid)
    intro m i
    refine ⟨⟨univ,isOpen_univ,subset_univ _,?_,(P.realization.regularCell i).nonsingular⟩⟩
    rw [hid i]
    exact contDiff_id.contDiffOn
  obtain ⟨R,I,_,_,g⟩ := smooth_geometry_exact hd hb hn hs
  obtain ⟨P,J,he,hJ,_⟩ := g 1
  apply FitV9.Orders.obtain_data P hd hb hn _ (Or.inr ⟨J,hJ⟩)
  change ∀ m i, Nonempty (RegularCellExtension
    (P.realization.toRegularRealization.toFixedRealization.mesh.T i) m)
  rw [he]
  exact fun m i => ⟨R.regular m i⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin.Orders
end
