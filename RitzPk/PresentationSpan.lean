import RitzPk.PresentationFill

/-!
# A refined facet spans the whole original parameter plane

There is a left inverse to the label map on the reference vertices.
Thus the labelled vertices are affinely independent in the original
plane, even when a point of interest lies on a new subdivision seam.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open Completion Completion.Geometry RitzMain.Geometry
variable {q g : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}
  {P : BoundaryPresentation Ω q}
namespace Refinement
variable (H : Refinement B P)

def refFace (P : BoundaryPresentation Ω q) (i : Fin P.count) :=
  P.realization.mesh.referenceFace (P.cell i) (P.face i)

def physFace (P : BoundaryPresentation Ω q) (i : Fin P.count) :=
  P.realization.mesh.physicalFace (P.cell i) (P.face i)

def corners (P : BoundaryPresentation Ω q) (i : Fin P.count) (j : ↥(P.face i)) :=
  P.realization.mesh.vertices (P.cell i) j.val

theorem corner_mem (P : BoundaryPresentation Ω q) (i : Fin P.count) (j : ↥(P.face i)) :
    corners P i j ∈ refFace P i := subset_convexHull ℝ _ ⟨_,j.property,rfl⟩

theorem independent (i : Fin P.count) :
    AffineIndependent ℝ ((H.part i).label ∘ corners P i) := by
  apply AffineIndependent.of_comp (H.part i).back
  have he : (H.part i).back ∘ ((H.part i).label ∘ corners P i) = corners P i :=
    funext fun j => (H.part i).left (corner_mem P i j)
  rw [he]
  exact (P.realization.mesh.independent (P.cell i)).subtype (P.face i : Set (Fin (d+1)))

theorem dim_plane (σ : Finset (Fin N)) (h : 0 < σ.card) :
    Module.finrank ℝ (affineSpan ℝ (face σ)).direction + 1 = σ.card := by
  have hi : AffineIndependent ℝ (vertex (N := N)) :=
    (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal.linearIndependent.affineIndependent
  have hc := hi.finrank_vectorSpan_image_finset (s := σ) (n := σ.card - 1) (by omega)
  rw [Finset.coe_image] at hc
  rw [← face_hull,affineSpan_convexHull,direction_affineSpan,hc]
  omega

theorem span_label (hd : 0 < d) (i : Fin P.count) :
    affineSpan ℝ (range ((H.part i).label ∘ corners P i)) = affineSpan ℝ (face (H.part i).σ) := by
  have hc := B.size _ (H.part i).mem
  apply (H.independent i).affineSpan_eq_of_le_of_card_eq_finrank_add_one
  · apply affineSpan_mono
    rintro _ ⟨j,rfl⟩
    exact (H.part i).maps (corner_mem P i j)
  · rw [Fintype.card_coe,P.facet,dim_plane _ (hc.symm ▸ hd),hc]

theorem entire_plane (hd : 0 < d) (i : Fin P.count)
    (L : E N →L[ℝ] ℝ) {ξ : E d}
    (h : ∀ η ∈ refFace P i, L ((H.part i).label η - (H.part i).label ξ) = 0) :
    ∀ z ∈ face (H.part i).σ, L (z - (H.part i).label ξ) = 0 := by
  let f := L.toLinearMap.toAffineMap
  let c := AffineMap.const ℝ (E N) (L ((H.part i).label ξ))
  have he : EqOn f c (range ((H.part i).label ∘ corners P i)) := by
    rintro _ ⟨j,rfl⟩
    exact sub_eq_zero.mp ((map_sub L _ _).symm.trans (h _ (corner_mem P i j)))
  have ha := AffineMap.eqOn_affineSpan he
  rw [H.span_label hd i] at ha
  intro z hz
  rw [map_sub]
  exact sub_eq_zero.mpr (ha (subset_affineSpan ℝ _ hz))

theorem physical_subset (i : Fin P.count) :
    physFace P i ⊆ B.β '' face (H.part i).σ := by
  rintro _ ⟨ξ,hξ,rfl⟩
  exact ⟨_,(H.part i).maps hξ,((H.part i).param hξ).symm⟩

end Refinement

end RitzPk.Presentation
