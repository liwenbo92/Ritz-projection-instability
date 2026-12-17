import RitzPk.Completion.Geometry.MixedJoinPatching
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.PieceNormalCofactorAlgebra
import RitzPk.Completion.Geometry.PieceNormalTangentialDerivatives

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem exists_facet_omitted_index (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ∃ j : Fin (d+1), j ∉ P.face i := by
  classical
  by_contra h
  push_neg at h
  have he : P.face i=Finset.univ := Finset.eq_univ_of_forall h
  have hc := P.facet i
  rw [he,Finset.card_univ,Fintype.card_fin] at hc
  omega

def facetOmittedIndex (P : BoundaryPresentation Ω q) (i : Fin P.count) : Fin (d+1) :=
  Classical.choose (exists_facet_omitted_index P i)

theorem facetOmittedIndex_not_mem (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    facetOmittedIndex P i ∉ P.face i :=
  Classical.choose_spec (exists_facet_omitted_index P i)

theorem facet_eq_univ_erase (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    P.face i=Finset.univ.erase (facetOmittedIndex P i) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro he
    subst a
    exact facetOmittedIndex_not_mem P i ha
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_fin,P.facet i]
    omega

theorem facet_omitted_index_unique (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {j : Fin (d+1)} (hj : j ∉ P.face i) : j=facetOmittedIndex P i := by
  classical
  by_contra hne
  apply hj
  rw [facet_eq_univ_erase P i]
  exact Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩

def facetInwardCovector (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    E d →L[ℝ] ℝ :=
  ((FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord
    (facetOmittedIndex P i)).linear.toContinuousLinearMap

theorem facetInwardCovector_sub (P : BoundaryPresentation Ω q) (i : Fin P.count)
    (x y : E d) :
    facetInwardCovector P i (x-y) =
      (FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord
        (facetOmittedIndex P i) x -
      (FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord
        (facetOmittedIndex P i) y := by
  simpa only [facetInwardCovector,vsub_eq_sub] using!
    ((FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord
      (facetOmittedIndex P i)).linearMap_vsub x y

theorem facet_omitted_coordinate_zero (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i)) :
    (FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord
      (facetOmittedIndex P i) ξ = 0 := by
  exact OrderedRefinement.coord_eq_zero_on_vertex_face
    (FixedChart.referenceBasis P.realization.mesh (P.cell i))
    (P.face i : Set (Fin (d+1))) hξ (facetOmittedIndex_not_mem P i)

theorem facetInwardCovector_ne_zero (hd : 1 ≤ d)
    (P : BoundaryPresentation Ω q) (i : Fin P.count) : facetInwardCovector P i≠0 := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(P.face i).card by rw [P.facet i]; omega)
  have hja : facetOmittedIndex P i≠a := by
    intro he
    exact facetOmittedIndex_not_mem P i (he.symm ▸ ha)
  let b := FixedChart.referenceBasis P.realization.mesh (P.cell i)
  have hp : facetInwardCovector P i (b (facetOmittedIndex P i)-b a)=1 := by
    rw [facetInwardCovector_sub]
    change b.coord (facetOmittedIndex P i) (b (facetOmittedIndex P i))-
      b.coord (facetOmittedIndex P i) (b a)=1
    simp [b.coord_apply,hja]
  intro hz
  rw [hz,ContinuousLinearMap.zero_apply] at hp
  norm_num at hp

theorem facetInwardCovector_tangent (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ∀ v ∈ originalFacetDirections P i, facetInwardCovector P i v=0 := by
  have hker : originalFacetDirections P i ≤
      LinearMap.ker (facetInwardCovector P i).toLinearMap := by
    unfold originalFacetDirections
    apply Submodule.span_le.mpr
    rintro v ⟨a,ha,b,hb,rfl⟩
    change facetInwardCovector P i (a-b)=0
    rw [facetInwardCovector_sub,facet_omitted_coordinate_zero P i ha,
      facet_omitted_coordinate_zero P i hb,sub_self]
  exact fun v hv => hker hv

theorem facetInwardCovector_opposite (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i))
    {j : Fin (d+1)} (hj : j ∉ P.face i) :
    facetInwardCovector P i (P.realization.mesh.vertices (P.cell i) j-ξ)=1 := by
  have he := facet_omitted_index_unique P i hj
  subst j
  rw [facetInwardCovector_sub,facet_omitted_coordinate_zero P i hξ,sub_zero]
  change (FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord
    (facetOmittedIndex P i)
    ((FixedChart.referenceBasis P.realization.mesh (P.cell i)) (facetOmittedIndex P i))=1
  rw [(FixedChart.referenceBasis P.realization.mesh (P.cell i)).coord_apply_eq]

theorem actual_volume_derivative_det_ne_zero (P : BoundaryPresentation Ω q)
    (i : Fin P.count) {ξ : E d} (hξ : ξ ∈ (P.realization.mesh.T (P.cell i)).refCell) :
    (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ).det≠0 := by
  obtain ⟨A,hA⟩ := (P.realization.regularCell (P.cell i)).nonsingular ξ hξ
  rw [hA]
  exact det_ne_zero_of_continuousLinearEquiv A

/-- The actual vector is defined on physical points using the original
inverse chart, with no new physical map or mesh carrier. -/
def closedPieceNormal (P : BoundaryPresentation Ω q) (i : Fin P.count) (x : E d) : E d :=
  orientedCofactorNormal (facetInwardCovector P i)
    (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward
      ((P.realization.mesh.T (P.cell i)).inverse x))

theorem closedPieceNormal_forward (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ (P.realization.mesh.T (P.cell i)).refCell) :
    closedPieceNormal P i ((P.realization.mesh.T (P.cell i)).forward ξ) =
      orientedCofactorNormal (facetInwardCovector P i)
        (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ) := by
  unfold closedPieceNormal
  rw [(P.realization.mesh.T (P.cell i)).leftInverse hξ]

theorem closedPieceNormal_continuousOn_cell (hd : 1 ≤ d)
    (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ContinuousOn (closedPieceNormal P i) (P.realization.mesh.T (P.cell i)).cell := by
  have hD : ContinuousOn (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward)
      (P.realization.mesh.T (P.cell i)).refCell :=
    ((P.realization.regularCell (P.cell i)).regular.continuousOn_fderiv_of_isOpen
      (P.realization.regularCell (P.cell i)).neighborhood_open le_rfl).mono
      (P.realization.regularCell (P.cell i)).contains
  have hn : ContinuousOn
      (fun ξ => orientedCofactorNormal (facetInwardCovector P i)
        (fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ))
      (P.realization.mesh.T (P.cell i)).refCell :=
    (orientedCofactorNormal_continuousOn (facetInwardCovector_ne_zero hd P i)).comp
      hD (fun ξ hξ => actual_volume_derivative_det_ne_zero P i hξ)
  exact hn.comp (P.realization.mesh.T (P.cell i)).inverseCont
    (P.realization.mesh.T (P.cell i)).mapsInverse

theorem closedPieceNormal_continuous (hd : 1 ≤ d)
    (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ContinuousOn (closedPieceNormal P i)
      (P.realization.mesh.physicalFace (P.cell i) (P.face i)) := by
  apply (closedPieceNormal_continuousOn_cell hd P i).mono
  rintro x ⟨ξ,hξ,rfl⟩
  exact (P.realization.mesh.T (P.cell i)).mapsForward
    (FixedChart.referenceFace_subset _ _ _ hξ)

theorem closedPieceNormal_unit (hd : 1 ≤ d)
    (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i),
      ‖closedPieceNormal P i x‖=1 := by
  rintro x ⟨ξ,hξ,rfl⟩
  have hξ' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
  rw [closedPieceNormal_forward P i hξ']
  exact orientedCofactorNormal_unit (facetInwardCovector_ne_zero hd P i)
    (actual_volume_derivative_det_ne_zero P i hξ')

/-- The volume and supplied face extension have identical actual
first derivatives on the full original facet direction space, including
all one-sided limits at its boundary. -/
theorem face_extension_derivative_eq (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (i : Fin P.count)
    {ξ : E d} (hξ : ξ ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i)) :
    ∀ v ∈ originalFacetDirections P i,
      fderiv ℝ (P.extension i).map ξ v =
        fderiv ℝ (P.realization.mesh.T (P.cell i)).forward ξ v := by
  have hF := ((P.extension i).regular.contDiffAt
    ((P.extension i).neighborhood_open.mem_nhds ((P.extension i).contains hξ))).differentiableAt (by exact_mod_cast (show q≠0 by omega))
  have hξ' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
  have hG := ((P.realization.regularCell (P.cell i)).regular.contDiffAt
    ((P.realization.regularCell (P.cell i)).neighborhood_open.mem_nhds
      ((P.realization.regularCell (P.cell i)).contains hξ'))).differentiableAt (by norm_num)
  exact derivative_eq_on_convex_directions (convex_convexHull ℝ _)
    (P.extension i).agrees hξ hF.hasFDerivAt hG.hasFDerivAt

/-- Complete construction of the existing closed-piece normal record.
It does not assume the normal record or an outward-normal conclusion. -/
def actualClosedPieceNormals (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) : ClosedOriginalPieceNormals P where
  normal := closedPieceNormal P
  continuous := closedPieceNormal_continuous (by omega) P
  unit := closedPieceNormal_unit (by omega) P
  tangent := by
    intro i ξ hξ v hv
    have hξ' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
    rw [closedPieceNormal_forward P i hξ',face_extension_derivative_eq hq P i hξ v hv]
    exact orientedCofactorNormal_tangent _ _ (facetInwardCovector_tangent P i v hv)
  outward := by
    intro i ξ hξ j hj
    have hξ' := FixedChart.referenceFace_subset P.realization.mesh (P.cell i) (P.face i) hξ
    rw [closedPieceNormal_forward P i hξ']
    apply orientedCofactorNormal_outward (facetInwardCovector_ne_zero (by omega) P i)
      (actual_volume_derivative_det_ne_zero P i hξ')
    rw [facetInwardCovector_opposite P i hξ hj]
    norm_num

end RitzPk.Completion.Geometry.PieceNormal
