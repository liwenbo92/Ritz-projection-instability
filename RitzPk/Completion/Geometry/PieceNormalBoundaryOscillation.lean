import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths
import RitzPk.Completion.Geometry.PieceNormalClosedCover

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Actual original closed face images are compact. No regularity of
a chosen piecewise normal is used in this topological fact. -/
theorem presentation_face_isCompact (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    IsCompact (P.realization.mesh.physicalFace (P.cell i) (P.face i)) := by
  have href : IsCompact
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
    unfold MappedMesh.referenceFace
    exact ((P.face i).finite_toSet.image
      (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ
  exact href.image_of_continuousOn
    ((P.realization.mesh.T (P.cell i)).forwardCont.mono
      (FixedChart.referenceFace_subset _ _ _))

/-- Local piece estimates are pasted on the original boundary with the
same modulus. The local premise is discharged by the original
`FinitePieceNormalData` fields in the public adapter; it is not a new
regularity assumption on the domain or the target. -/
theorem boundary_oscillation_of_piece_modulus_any_degree {g : ℕ}
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins g)
    (μ : ℝ → ℝ) (hμ : ∀ t, 0 ≤ t → 0 ≤ μ t)
    (hmono : MonotoneOn μ (Ici 0))
    (hpiece : ∀ i : Fin P.count,
      ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), x ∉ J.selected →
      ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), y ∉ J.selected →
        dist (J.normal x) (J.normal y) ≤ μ (dist x y)) :
    ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧
      ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected,
      ∀ p ∈ frontier (Ω : Set (E d)) \ J.selected,
        dist x p < r → (∀ z ∈ J.selected, C*dist x p < dist x z) →
        dist (J.normal x) (J.normal p) ≤ C*μ (C*dist x p) := by
  have hcompact : IsCompact (frontier (Ω : Set (E d))) :=
    P.realization.mesh.bounded.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  obtain ⟨L,r,hL,hr,hsets⟩ := exists_small_connected_boundary_set P.oneSided hcompact
  let C : ℝ := max (2*L) (2*(P.count : ℝ)+2)
  have hCL : 2*L ≤ C := le_max_left _ _
  have hCN : 2*(P.count : ℝ)+2 ≤ C := le_max_right _ _
  have hC : 1 ≤ C := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hLC : L ≤ C := by linarith
  refine ⟨C,r,hC,hr,?_⟩
  intro x hx p hp hxp hclear
  obtain ⟨S,_hcompactS,hS,hxS,hpS,hfront,hball⟩ :=
    hsets x hx.1 p hp.1 hxp
  have havoid : ∀ z ∈ S, z ∉ J.selected := by
    intro z hz hzJ
    have hsmall : dist x z ≤ C*dist x p :=
      (hball z hz).trans (mul_le_mul_of_nonneg_right hLC dist_nonneg)
    exact (not_lt_of_ge hsmall) (hclear z hzJ)
  have hdiam : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ C*dist x p := by
    intro u hu v hv
    calc
      dist u v ≤ dist u x+dist x v := dist_triangle _ _ _
      _ ≤ L*dist x p+L*dist x p :=
        add_le_add (by simpa only [dist_comm] using hball u hu) (hball v hv)
      _ = (2*L)*dist x p := by ring
      _ ≤ C*dist x p := mul_le_mul_of_nonneg_right hCL dist_nonneg
  have hargument : 0 ≤ C*dist x p := mul_nonneg hC0 dist_nonneg
  have hbound := finite_closed_cover_oscillation S
    (fun i : Fin P.count => P.realization.mesh.physicalFace (P.cell i) (P.face i))
    J.normal hS (fun i => (presentation_face_isCompact P i).isClosed)
    (by intro z hz; rw [P.cover]; exact hfront hz)
    (hμ _ hargument) (by
      intro i u hu v hv
      apply (hpiece i u hu.2 (havoid u hu.1) v hv.2 (havoid v hv.1)).trans
      exact hmono dist_nonneg hargument (hdiam u hu.1 v hv.1))
    x hxS p hpS
  have hbound' : dist (J.normal x) (J.normal p) ≤
      (2*(P.count : ℝ)+2)*μ (C*dist x p) := by
    simpa only [Fintype.card_fin] using hbound
  exact hbound'.trans (mul_le_mul_of_nonneg_right hCN (hμ _ hargument))

/- Original matched-degree specialization. -/
theorem boundary_oscillation_of_piece_modulus
    (P : BoundaryPresentation Ω q) (J : P.MixedJoins q)
    (μ : ℝ → ℝ) (hμ : ∀ t, 0 ≤ t → 0 ≤ μ t)
    (hmono : MonotoneOn μ (Ici 0))
    (hpiece : ∀ i : Fin P.count,
      ∀ x ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), x ∉ J.selected →
      ∀ y ∈ P.realization.mesh.physicalFace (P.cell i) (P.face i), y ∉ J.selected →
        dist (J.normal x) (J.normal y) ≤ μ (dist x y)) :
    ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧
      ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected,
      ∀ p ∈ frontier (Ω : Set (E d)) \ J.selected,
        dist x p < r → (∀ z ∈ J.selected, C*dist x p < dist x z) →
        dist (J.normal x) (J.normal p) ≤ C*μ (C*dist x p) :=
  boundary_oscillation_of_piece_modulus_any_degree P J μ hμ hmono hpiece

end RitzPk.Completion.Geometry.PieceNormal
