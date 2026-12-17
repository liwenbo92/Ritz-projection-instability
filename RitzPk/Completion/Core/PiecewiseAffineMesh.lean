import RitzPk.Seeds.PhysicalTraceSection
import RitzMain.Realization.PiecewiseAffineComplexImage
import RitzMain.Realization.UniformHostCollarCover

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open RitzMain.Geometry.Collar
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The literal open image, including any actual domain cracks. -/
def piecewiseAffineImageOpen (F : E d ≃ₜ E d)
    (D : TopologicalSpace.Opens (E d)) : TopologicalSpace.Opens (E d) :=
  ⟨F '' (D : Set (E d)), F.isOpenMap _ D.isOpen⟩

/-- Every actual face inherits an injective affine representative from
one actual containing full cell. This is derived from the mesh, not an
additional facewise-affinity field in the compression blueprint. -/
theorem boundaryFitted_piecewiseFaceAffine
    (M : BoundaryFittedMesh D) (F : E d → E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s)) :
    IsFaceAffine M.complex F := by
  intro f hf
  obtain ⟨s, hfs⟩ := face_in_topCell M hf
  obtain ⟨A, hAs⟩ := hA s
  exact ⟨A.toAffineMap, A.injective,
    hAs.mono (convexHull_mono (show (f : Set (E d)) ⊆ s.val from hfs))⟩

/-- The original top-cell affine equivalences suffice to produce a full
boundary-fitted image mesh on the actual homeomorphic image domain. -/
def piecewiseAffineMeshImage (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s)) :
    BoundaryFittedMesh (piecewiseAffineImageOpen F D) := by
  let ha := boundaryFitted_piecewiseFaceAffine M F hA
  refine {
    complex := piecewiseAffineComplexImage M.complex F F.injective ha
    finite_faces := piecewiseAffineComplexImage_finite_faces M.complex F F.injective ha M.finite_faces
    carrier_eq := ?_
    interior_fit := ?_
    boundary_fit := ?_ }
  · rw [piecewiseAffineComplexImage_space, M.carrier_eq]
    exact F.image_closure _
  · intro t
    obtain ⟨s, hs, hst⟩ := t.property.1
    change s.image F = t.val at hst
    have hcard : s.card = d+1 := by
      rw [← Finset.card_image_of_injective s F.injective, hst]
      exact t.property.2
    change interior (convexHull ℝ (t.val : Set (E d))) ⊆ F '' (D : Set (E d))
    rw [← hst, ha.hull_image hs, ← F.image_interior]
    exact Set.image_mono (M.interior_fit ⟨s, hs, hcard⟩)
  · intro x hx
    change x ∈ frontier (F '' (D : Set (E d))) at hx
    rw [← F.image_frontier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨s, hs, hys, hB⟩ := M.boundary_fit y hy
    refine ⟨s.image F, ⟨s, hs, rfl⟩, ?_, ?_⟩
    · rw [ha.hull_image hs]
      exact ⟨y, hys, rfl⟩
    · change convexHull ℝ (s.image F : Set (E d)) ⊆ frontier (F '' (D : Set (E d)))
      rw [ha.hull_image hs, ← F.image_frontier]
      exact Set.image_mono hB

/-- Identify the image with an independently named actual open set while
keeping exactly the same image complex. In particular an invariant frame,
parent or collar may retain its original open-set type without transporting
the simplicial complex through a dependent equality cast. -/
def piecewiseAffineMeshImageOn (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s))
    (U : TopologicalSpace.Opens (E d)) (hU : F '' (D : Set (E d)) = (U : Set (E d))) :
    BoundaryFittedMesh U where
  complex := (piecewiseAffineMeshImage M F hA).complex
  finite_faces := (piecewiseAffineMeshImage M F hA).finite_faces
  carrier_eq := by
    rw [(piecewiseAffineMeshImage M F hA).carrier_eq]
    exact congrArg closure hU
  interior_fit := by
    intro s
    rw [← hU]
    exact (piecewiseAffineMeshImage M F hA).interior_fit s
  boundary_fit := by
    intro x hx
    rw [← hU] at hx
    obtain ⟨s, hs, hxs, hB⟩ := (piecewiseAffineMeshImage M F hA).boundary_fit x hx
    exact ⟨s, hs, hxs, by rw [← hU]; exact hB⟩

@[simp] theorem piecewiseAffineMeshImageOn_complex
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s))
    (U : TopologicalSpace.Opens (E d)) (hU : F '' (D : Set (E d)) = (U : Set (E d))) :
    (piecewiseAffineMeshImageOn M F hA U hU).complex =
      (piecewiseAffineMeshImage M F hA).complex := rfl

@[simp] theorem piecewiseAffineMeshImage_faces
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s)) :
    (piecewiseAffineMeshImage M F hA).complex.faces =
      (fun s : Finset (E d) => s.image F) '' M.complex.faces := rfl

theorem piecewiseAffineMeshImage_faceHull
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s))
    {f : Finset (E d)} (hf : f ∈ M.complex.faces) :
    convexHull ℝ (f.image F : Set (E d)) = F '' convexHull ℝ (f : Set (E d)) :=
  (boundaryFitted_piecewiseFaceAffine M F hA).hull_image hf

/-- The literal face-image complex has the exact homeomorphic carrier. -/
theorem piecewiseAffineMeshImage_space
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s)) :
    (piecewiseAffineMeshImage M F hA).complex.space = F '' M.complex.space :=
  piecewiseAffineComplexImage_space M.complex F F.injective
    (boundaryFitted_piecewiseFaceAffine M F hA)

/-- All actual top cells, with unchanged vertex cardinalities, are kept.
This reuses the preserved complete top-cell bijection. -/
def piecewiseAffineMeshTopCellEquiv
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s)) :
    simplicialTopCells M.complex ≃ simplicialTopCells (piecewiseAffineMeshImage M F hA).complex :=
  piecewiseAffineComplexImage_topCellEquiv M.complex F F.injective
    (boundaryFitted_piecewiseFaceAffine M F hA)

@[simp] theorem piecewiseAffineMeshTopCellEquiv_vertices
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s))
    (s : simplicialTopCells M.complex) :
    (piecewiseAffineMeshTopCellEquiv M F hA s).val = s.val.image F := rfl

theorem piecewiseAffineMeshTopCellEquiv_hull
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s))
    (s : simplicialTopCells M.complex) :
    simplicialTopCellHull (piecewiseAffineMeshImage M F hA).complex
      (piecewiseAffineMeshTopCellEquiv M F hA s) = F '' simplicialTopCellHull M.complex s :=
  piecewiseAffineMeshImage_faceHull M F hA s.property.1

/-- Literal point incidence is preserved in both directions. -/
theorem piecewiseAffineMeshTopCellEquiv_incident_iff
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s))
    (s : simplicialTopCells M.complex) (x : E d) :
    F x ∈ simplicialTopCellHull (piecewiseAffineMeshImage M F hA).complex
      (piecewiseAffineMeshTopCellEquiv M F hA s) ↔
        x ∈ simplicialTopCellHull M.complex s := by
  rw [piecewiseAffineMeshTopCellEquiv_hull, Set.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    exact F.injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Every whole trace face is transported by the same actual map. This
is valid for an arbitrary boundary subset, so root and child traces can
share this exact identity during later physical-frame assembly. -/
theorem traceFaceSets_piecewiseAffineMeshImage
    (M : BoundaryFittedMesh D) (F : E d ≃ₜ E d)
    (hA : ∀ s : simplicialTopCells M.complex, ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn F A (simplicialTopCellHull M.complex s)) (B : Set (E d)) :
    traceFaceSets (piecewiseAffineMeshImage M F hA) (F '' B) =
      (fun S => F '' S) '' traceFaceSets M B := by
  ext S
  constructor
  · rintro ⟨t, ht, rfl, hB⟩
    obtain ⟨s, hs, rfl⟩ := ht
    rw [piecewiseAffineMeshImage_faceHull M F hA hs] at hB ⊢
    refine ⟨_, ⟨s, hs, rfl, ?_⟩, rfl⟩
    intro x hx
    obtain ⟨y, hy, he⟩ := hB ⟨x, hx, rfl⟩
    exact F.injective he ▸ hy
  · rintro ⟨S, ⟨s, hs, rfl, hB⟩, rfl⟩
    refine ⟨s.image F, ⟨s, hs, rfl⟩,
      (piecewiseAffineMeshImage_faceHull M F hA hs).symm, ?_⟩
    exact Set.image_mono hB

end RitzPk.Completion
