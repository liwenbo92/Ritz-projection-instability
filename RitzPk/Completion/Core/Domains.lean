import RitzPk.Completion.Core.PhysicalFamilies
import RitzPk.Analysis.MappedRefinement
import RitzMain.Geometry.OneSidedDomain

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology

variable {d : ℕ}

def ClosedCellBiLipschitz (T : MappedCell d) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
    dist x y / L ≤ dist (T.forward x) (T.forward y) ∧
    dist (T.forward x) (T.forward y) ≤ L * dist x y

structure FixedRealization (Ω : TopologicalSpace.Opens (E d)) where
  mesh : MappedMesh Ω
  faceToFace : mesh.FaceToFace
  compatible : mesh.CompatibleMaps
  boundaryFitted : mesh.BoundaryFitted
  chartBound : Fin mesh.n → ℝ
  chartBiLipschitz : ∀ i, ClosedCellBiLipschitz (mesh.T i) (chartBound i)

/-- A fixed modulus computed from the ORIGINAL volume maps.  Its
finiteness and convergence are proved under the regular C1 extension
premises; it is not a fresh function selected with each output family. -/
def oldDerivativeModulus {Ω : TopologicalSpace.Opens (E d)}
    (R : FixedRealization Ω) (t : ℝ) : ℝ :=
  |t| + sSup {a : ℝ | ∃ i : Fin R.mesh.n, ∃ x ∈ (R.mesh.T i).refCell,
    ∃ y ∈ (R.mesh.T i).refCell, dist x y ≤ |t| ∧
      a = ‖fderiv ℝ (R.mesh.T i).forward x - fderiv ℝ (R.mesh.T i).forward y‖}

/-- Complete unchanged-map subdivision.  The affine reference map and
literal forward identity are the source of the inverse-coordinate
identity, so a coincidence of physical carriers is insufficient. -/
structure FixedRefinement {Ω : TopologicalSpace.Opens (E d)}
    (R : FixedRealization Ω) (M : MappedMesh Ω) where
  parent : Fin M.n → Fin R.mesh.n
  reference : Fin M.n → E d →ᵃ[ℝ] E d
  referenceInto : ∀ i, MapsTo (reference i) (M.T i).refCell (R.mesh.T (parent i)).refCell
  forwardIdentity : ∀ i, EqOn (M.T i).forward
    ((R.mesh.T (parent i)).forward ∘ reference i) (M.T i).refCell
  faceToFace : M.FaceToFace
  compatible : M.CompatibleMaps
  boundaryFitted : M.BoundaryFitted

namespace FixedRefinement
variable {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {M : MappedMesh Ω} (S : FixedRefinement R M)

def subdivision (k : ℕ) : MappedSubdivision (fun _ => k) R.mesh.T (fun _ => k) M.T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ S.parent S.reference S.referenceInto
    S.forwardIdentity (fun _ => le_rfl)

include S in
theorem fullSpace_le (k : ℕ) : (R.mesh.pkStage k).V ≤ (M.pkStage k).V :=
  (S.subdivision k).fullSpace_le Ω

end FixedRefinement

def HasOneSidedLipschitzBoundary (U : Set (E d)) : Prop :=
  ∀ z ∈ frontier U, ∃ G : BoundaryGraph U z, ∃ L : ℝ≥0,
    LipschitzOnWith L G.height (ball 0 G.radius)

def HasOneSidedRegularBoundary (U : Set (E d)) (m : ℕ) : Prop :=
  ∀ z ∈ frontier U, ∃ G : BoundaryGraph U z,
    ContDiffOn ℝ m G.height (ball 0 G.radius)

structure RegularCellExtension (T : MappedCell d) (m : ℕ) where
  neighborhood : Set (E d)
  neighborhood_open : IsOpen neighborhood
  contains : T.refCell ⊆ neighborhood
  regular : ContDiffOn ℝ m T.forward neighborhood
  nonsingular : ∀ x ∈ T.refCell, ∃ A : E d ≃L[ℝ] E d,
    fderiv ℝ T.forward x = A.toContinuousLinearMap

/-- A boundary-face map has a C^m extension near that entire closed face.
The extension need not equal the old volume map away from the face. -/
structure RegularFaceExtension (T : MappedCell d) (face : Set (E d)) (m : ℕ) where
  map : E d → E d
  neighborhood : Set (E d)
  neighborhood_open : IsOpen neighborhood
  contains : face ⊆ neighborhood
  regular : ContDiffOn ℝ m map neighborhood
  agrees : EqOn map T.forward face

structure RegularRealization (Ω : TopologicalSpace.Opens (E d)) (m : ℕ)
    extends FixedRealization Ω where
  regularCell : ∀ i, RegularCellExtension (mesh.T i) m

/-- The complete global reference complex and its glued homeomorphism
are part of the P32/P33 premises.  Boundary-face regularity is separate
from the C^1 volume extensions. -/
structure BoundaryRegularRealization (Ω : TopologicalSpace.Opens (E d)) (m : ℕ)
    extends RegularRealization Ω 1 where
  referenceDomain : TopologicalSpace.Opens (E d)
  referenceMesh : BoundaryFittedMesh referenceDomain
  referenceCells : Fin mesh.n ≃ simplicialTopCells referenceMesh.complex
  sameReferenceCells : ∀ i, (mesh.T i).refCell =
    simplicialTopCellHull referenceMesh.complex (referenceCells i)
  gluedMap : (closure (referenceDomain : Set (E d))) ≃ₜ (closure (Ω : Set (E d)))
  gluedOnCell : ∀ i x (hx : x ∈ (mesh.T i).refCell),
    (gluedMap ⟨x, by
      rw [sameReferenceCells i] at hx
      rw [← referenceMesh.carrier_eq]
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨(referenceCells i).val, (referenceCells i).property.1, hx⟩⟩ : E d) =
      (mesh.T i).forward x
  interiorImage : gluedMap '' {x | (x : E d) ∈ (referenceDomain : Set (E d))} =
    {x | (x : E d) ∈ (Ω : Set (E d))}
  regularOpen : (Ω : Set (E d)) = interior (closure (Ω : Set (E d)))
  boundaryRegular : ∀ i s,
    mesh.physicalFace i s ⊆ frontier (Ω : Set (E d)) →
    RegularFaceExtension (mesh.T i) (mesh.referenceFace i s) m

/-- Stagewise physical shape is weaker than normalized map control. -/
structure SuppliedMappedFamily (Ω : TopologicalSpace.Opens (E d)) where
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ i, MappedMesh (domain i)
  inside : ∀ i, domain i ≤ Ω
  shape : ℝ
  shape_pos : 0 < shape
  shapeBound : ∀ i, (mesh i).ShapeBound shape
  faceToFace : ∀ i, (mesh i).FaceToFace
  individuallyBiLipschitz : ∀ i j, ∃ L : ℝ, ClosedCellBiLipschitz ((mesh i).T j) L
  fine : Filter.Tendsto (fun i => (mesh i).maxDiameter) Filter.atTop (nhds 0)

def SuppliedMappedFamily.CompactExhaustion {Ω : TopologicalSpace.Opens (E d)}
    (B : SuppliedMappedFamily Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∀ᶠ i in Filter.atTop, K ⊆ (B.domain i : Set (E d))

def SuppliedMappedFamily.Subpower {Ω : TopologicalSpace.Opens (E d)}
    (B : SuppliedMappedFamily Ω) : Prop :=
  ∀ p : ℝ, 1 < p → ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in Filter.atTop,
    a * ((B.mesh i).maxDiameter)^p ≤ (B.mesh i).minDiameter

def SuppliedMappedFamily.EventuallyAffine {Ω : TopologicalSpace.Opens (E d)}
    (B : SuppliedMappedFamily Ω) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
    ∀ᶠ i in Filter.atTop, ∀ j,
      (((B.mesh i).T j).cell ∩ K).Nonempty → (B.mesh i).WholeMapAffine j

end RitzPk.Completion
