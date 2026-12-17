import RitzPk.Completion.Geometry.PersistentFixedRaw
import RitzPk.Completion.Geometry.PersistentReferenceConformity
import RitzPk.Completion.Geometry.FixedHostReplacementGeometry

/-!
# Persistent operations in the original reference coordinates

The ordered global grid and a whole-boundary host replacement both
produce an actual raw subdivision. The entire forward and inverse
functions are literally inherited from the selected old parent.
Consequently `RawSubdivision.trans` retains the one original chart
through any finite sequence of these operations. This module constructs
the two elementary operations; it does not assert the existence of the
infinite fresh-host schedule or uniform creation-time shape estimates.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Geometry.Collar (simplexBoundaryComplex)
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

namespace Grid

/-- A complete one-step subdivision with the supplied persistent order.
No child chart is normalized or composed with a later affine map. -/
def rawFixedSubdivision (R : FixedRealization D) (O : Order R.mesh)
    (N : ℕ) (hN : 0 < N) : PersistentFixed.RawSubdivision R where
  mesh := rawMesh R O N hN
  parent := rawParent R O N hN
  referenceInto := raw_referenceInto R O N hN
  forward_eq _ := rfl
  inverse_eq _ := rfl
  faceToFace := raw_faceToFace R O N hN
  compatible := raw_compatibleMaps R O N hN
  boundaryFitted := raw_boundaryFitted R O N hN

@[simp] theorem rawFixedSubdivision_mesh (R : FixedRealization D)
    (O : Order R.mesh) (N : ℕ) (hN : 0 < N) :
    (rawFixedSubdivision R O N hN).mesh = rawMesh R O N hN := rfl

/-- The full mapped finite-element spaces, at every unchanged degree,
are genuinely nested through the raw grid operation. -/
def rawFixedSubdivision_nesting (R : FixedRealization D)
    (O : Order R.mesh) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    MappedSubdivision (fun _ => k) R.mesh.T (fun _ => k)
      (rawFixedSubdivision R O N hN).mesh.T :=
  (rawFixedSubdivision R O N hN).fixedRefinement.subdivision k

end Grid

/-- Whole-function forward identity for literal exterior retention and
restriction of the actual host's original reference chart. -/
theorem replacement_forward_eq (R : FixedRealization D) (host : Fin R.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
    (a : Fin (FixedHost.mesh R host N).n) :
    ((FixedHost.mesh R host N).T a).forward =
      (R.mesh.T (FixedHost.parent R host N a)).forward := by
  rcases FixedHost.index_cases R host N a with ⟨i, hi, rfl⟩ | ⟨s, rfl⟩
  · rw [FixedHost.exterior_cell, FixedHost.parent_exterior]
  · rw [FixedHost.inserted_cell, FixedHost.parent_inserted]
    rfl

/-- The inverse is the same whole function as well, not only an inverse
chosen afresh on the new carrier. -/
theorem replacement_inverse_eq (R : FixedRealization D) (host : Fin R.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
    (a : Fin (FixedHost.mesh R host N).n) :
    ((FixedHost.mesh R host N).T a).inverse =
      (R.mesh.T (FixedHost.parent R host N a)).inverse := by
  rcases FixedHost.index_cases R host N a with ⟨i, hi, rfl⟩ | ⟨s, rfl⟩
  · rw [FixedHost.exterior_cell, FixedHost.parent_exterior]
  · rw [FixedHost.inserted_cell, FixedHost.parent_inserted]
    rfl

/-- Replacing an actual current host by a boundary-fitted reference
triangulation preserving its entire boundary is a raw subdivision. -/
def replacementRawSubdivision (R : FixedRealization D) (host : Fin R.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host) ≤ N.complex) :
    PersistentFixed.RawSubdivision R where
  mesh := FixedHost.mesh R host N
  parent := FixedHost.parent R host N
  referenceInto a := by
    intro x hx
    exact FixedHost.reference_into R host N a hx
  forward_eq := replacement_forward_eq R host N
  inverse_eq := replacement_inverse_eq R host N
  faceToFace := FixedHost.faceToFace R host N hboundary
  compatible := FixedHost.compatibleMaps R host N hboundary
  boundaryFitted := FixedHost.boundaryFitted R host N hboundary

/-- Exact finite history: refine a previously constructed stage, then
replace an actual host of that fine mesh, retaining the first original
parent charts throughout. This is a constructor, not an assumed history. -/
def refineAndReplace {R : FixedRealization D} (S : PersistentFixed.RawSubdivision R)
    (O : Order S.mesh) (N : ℕ) (hN : 0 < N)
    (host : Fin (Grid.rawMesh S.realization O N hN).n)
    (P : BoundaryFittedMesh
      (FixedHost.referenceOpen (Grid.rawMesh S.realization O N hN) host))
    (hboundary : simplexBoundaryComplex
      (FixedChart.referenceBasis (Grid.rawMesh S.realization O N hN) host) ≤ P.complex) :
    PersistentFixed.RawSubdivision R :=
  S.trans ((Grid.rawFixedSubdivision S.realization O N hN).trans
    (replacementRawSubdivision
      (Grid.rawFixedSubdivision S.realization O N hN).realization host P hboundary))

end RitzPk.Completion.Geometry.PersistentReference
