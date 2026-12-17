import RitzPk.Completion.Geometry.HostLowShellUniformFilling
import RitzPk.Completion.Geometry.HostLowShellAffineBounds
import RitzPk.Completion.Geometry.SuppliedFamilyTransitionGeometry

/-!
# Actual fitted reference meshes from the uniform shell complexes

The output of the compact-family and ring construction is converted to
the existing BoundaryFittedMesh type. Its minimum is the attained minimum
of the actual top-cell diameters. Affine return maps transport the whole
simplex boundary and every complete face. The original arbitrary outer
trace is not identified with the unsplit simplex trace.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open RitzMain.Geometry.OrderedRefinement
open scoped Classical Pointwise

variable {d : ℕ}
local instance (priority := high) decEqLowShell : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

def lowShellSimplexDomain (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    TopologicalSpace.Opens (E d) := ⟨interior (affineBasisHull b),isOpen_interior⟩

theorem lowShellSimplexDomain_closure (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    closure (lowShellSimplexDomain b : Set (E d))=affineBasisHull b := by
  exact Subset.antisymm
    (closure_minimal interior_subset (affineBasisHull_isCompact b).isClosed)
    (affineBasisHull_subset_closure_interior b)

/-- This uses the actual complex and its actual boundary restriction. -/
def lowShellFittedSimplex (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (C : PkComplex d) (hspace : C.space=affineBasisHull b) (hfinite : C.faces.Finite)
    (houter : restrictComplex C (frontier (affineBasisHull b))=simplexBoundaryComplex b) :
    BoundaryFittedMesh (lowShellSimplexDomain b) where
  complex := C
  finite_faces := hfinite
  carrier_eq := hspace.trans (lowShellSimplexDomain_closure b).symm
  interior_fit := by
    intro s
    exact interior_mono ((C.convexHull_subset_space s.property.1).trans_eq hspace)
  boundary_fit := by
    intro x hx
    have hx' : x∈(simplexBoundaryComplex b).space := by
      erw [simplexBoundaryComplex_space,
        ← SuppliedFamily.referenceDomain_frontier b (show
          (lowShellSimplexDomain b : Set (E d))=interior (affineBasisHull b) from rfl)]
      exact hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx'
    have hsC : s∈C.faces := by rw [← houter] at hs; exact hs.1
    refine ⟨s,hsC,hxs,?_⟩
    rw [SuppliedFamily.referenceDomain_frontier b (show
      (lowShellSimplexDomain b : Set (E d))=interior (affineBasisHull b) from rfl)]
    exact simplex_finset_vertex_face_subset_frontier b s hs.2.1 hs.2.2

theorem lowShellFittedSimplex_bounds (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (C : PkComplex d) (hspace : C.space=affineBasisHull b) (hfinite : C.faces.Finite)
    (houter : restrictComplex C (frontier (affineBasisHull b))=simplexBoundaryComplex b)
    {m κ : ℝ}
    (hmin : ∀ s∈C.faces,s.card=d+1 → m≤diam (convexHull ℝ (s : Set (E d))))
    (hshape : fullFacePhysicalShapeBound d C κ) :
    m≤(lowShellFittedSimplex b C hspace hfinite houter).minDiameter ∧
      (lowShellFittedSimplex b C hspace hfinite houter).ShapeBound κ := by
  let F := lowShellFittedSimplex b C hspace hfinite houter
  have hne : (lowShellSimplexDomain b : Set (E d)).Nonempty := affineBasisHull_interior_nonempty b
  constructor
  · obtain ⟨s,hs⟩ := (F.minDiameter_isLeast hne).1
    exact hs ▸ hmin s.val s.property.1 s.property.2
  · intro s
    exact hshape s.val s.property.1 s.property.2

/-- A literal unsplit boundary restriction determines its full whole-hull
trace. An arbitrary prescribed H10 boundary is kept separate. -/
theorem lowShell_unsplit_trace {U : TopologicalSpace.Opens (E d)}
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hU : (U : Set (E d))=interior (affineBasisHull b)) (F : BoundaryFittedMesh U)
    (houter : restrictComplex F.complex (frontier (affineBasisHull b))=simplexBoundaryComplex b) :
    traceFaceSets F (frontier (U : Set (E d)))=
      traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b hU) (frontier (U : Set (E d))) := by
  have hfront := SuppliedFamily.referenceDomain_frontier b hU
  ext S
  constructor
  · rintro ⟨s,hs,rfl,hwhole⟩
    have hsB : s∈(simplexBoundaryComplex b).faces := by
      rw [← houter]
      refine ⟨hs,?_⟩
      intro x hx
      rw [← hfront]
      exact hwhole (subset_convexHull ℝ _ hx)
    exact ⟨s,simplexBoundaryComplex_le_full b hsB,rfl,hwhole⟩
  · rintro ⟨s,hs,rfl,hwhole⟩
    obtain ⟨hsne,hsV⟩ := (fullSimplexComplex_mem_faces b s).mp hs
    have hsproper : s≠basisCellVertices b := by
      intro heq
      obtain ⟨x,hx⟩ := affineBasisHull_interior_nonempty b
      have hxHull : x∈convexHull ℝ (s : Set (E d)) := by
        rw [heq,coe_basisCellVertices]
        exact interior_subset hx
      have hxFront := hwhole hxHull
      rw [hfront] at hxFront
      exact hxFront.2 hx
    have hsB : s∈(simplexBoundaryComplex b).faces := ⟨hsne,hsV,hsproper⟩
    have hsF : s∈F.complex.faces := by rw [← houter] at hsB; exact hsB.1
    exact ⟨s,hsF,rfl,hwhole⟩

/-- The full boundary complex itself follows an actual affine
equivalence whose values on the outer basis are prescribed. -/
theorem lowShell_affine_boundary (b b' : AffineBasis (Fin (d+1)) ℝ (E d))
    (e : E d ≃ᵃ[ℝ] E d) (he : ∀ i,e (b i)=b' i)
    (C : PkComplex d)
    (houter : restrictComplex C (frontier (affineBasisHull b))=simplexBoundaryComplex b) :
    restrictComplex (simplicialComplexAffineImage C e.toAffineMap e.injective)
      (frontier (affineBasisHull b'))=simplexBoundaryComplex b' := by
  have hhull : e '' affineBasisHull b=affineBasisHull b' := by
    erw [affineBasisHull,e.toAffineMap.image_convexHull,← Set.range_comp]
    have heq : e ∘ b=b' := funext he
    erw [heq]
    rfl
  erw [← hhull,← e.toHomeomorphOfFiniteDimensional.image_frontier,simplicialComplexAffineImage_restrict_image,houter]
  apply _root_.Geometry.SimplicialComplex.ext
  refine Eq.trans ?_ (simplexBoundaryFaces_image b b' e.toHomeomorphOfFiniteDimensional he)
  change ((fun s : Finset (E d) => s.image e.toAffineMap) '' (simplexBoundaryComplex b).faces) = _
  apply congrArg (fun f : Finset (E d) → Finset (E d) => f '' (simplexBoundaryComplex b).faces)
  funext s
  ext x
  simp only [Finset.mem_image]
  rfl

theorem lowShell_fullSimplex_image (b b' : AffineBasis (Fin (d+1)) ℝ (E d))
    (e : E d ≃ᵃ[ℝ] E d) (he : ∀ i,e (b i)=b' i) :
    simplicialComplexAffineImage (fullSimplexComplex b) e.toAffineMap e.injective=
      fullSimplexComplex b' := by
  have hV : (basisCellVertices b).image e.toAffineMap = basisCellVertices b' := by
    apply Finset.coe_injective
    rw [Finset.coe_image,coe_basisCellVertices,coe_basisCellVertices,← Set.range_comp]
    exact congrArg Set.range (funext he)
  apply _root_.Geometry.SimplicialComplex.ext
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hsne,hsV⟩ := (fullSimplexComplex_mem_faces b s).mp hs
    apply (fullSimplexComplex_mem_faces b' _).mpr
    refine ⟨hsne.image e.toAffineMap,?_⟩
    rw [← hV]
    exact Finset.image_subset_image (f := e.toAffineMap) hsV
  · intro ht
    obtain ⟨htne,htV⟩ := (fullSimplexComplex_mem_faces b' t).mp ht
    let s := t.image e.symm.toAffineMap
    have hback : s.image e.toAffineMap=t := by
      ext x
      simp [s,Finset.image_image,Function.comp_def]
    have hsV : s⊆basisCellVertices b := by
      apply (Finset.image_subset_image_iff (show Function.Injective e.toAffineMap from e.injective)).mp
      rw [hback,hV]
      exact htV
    exact ⟨s,(fullSimplexComplex_mem_faces b s).mpr ⟨htne.image e.symm.toAffineMap,hsV⟩,hback⟩

theorem lowShell_affine_unsplit_trace {U U' : TopologicalSpace.Opens (E d)}
    (b b' : AffineBasis (Fin (d+1)) ℝ (E d))
    (hU : (U : Set (E d))=interior (affineBasisHull b))
    (hU' : (U' : Set (E d))=interior (affineBasisHull b'))
    (e : E d ≃ᵃ[ℝ] E d) (he : ∀ i,e (b i)=b' i)
    (himage : e '' (U : Set (E d))=(U' : Set (E d)))
    (F : BoundaryFittedMesh U)
    (htrace : traceFaceSets F (frontier (U : Set (E d)))=
      traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b hU) (frontier (U : Set (E d)))) :
    traceFaceSets (referenceAffineMeshOn e F himage) (frontier (U' : Set (E d)))=
      traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b' hU') (frontier (U' : Set (E d))) := by
  have hfront : e '' frontier (U : Set (E d))=frontier (U' : Set (E d)) := by
    erw [e.toHomeomorphOfFiniteDimensional.image_frontier,himage]
  change traceFaceSets (referenceAffineMesh e F) (frontier (U' : Set (E d)))=_
  rw [← hfront,referenceAffineMesh_trace,htrace,← referenceAffineMesh_trace,hfront]
  have hcomplex : (referenceAffineMesh e (SuppliedFamily.unsplitReferenceTemplate b hU)).complex=
      (SuppliedFamily.unsplitReferenceTemplate b' hU').complex := lowShell_fullSimplex_image b b' e he
  unfold traceFaceSets
  rw [hcomplex]

/-- Export the already constructed normalized complex to the actual
reference simplex by one affine return map, with actual finite minima.
Both simplex bases and all boundary vertices are matched literally. -/
theorem lowShell_affine_fitted_return [NeZero d]
    {U : TopologicalSpace.Opens (E d)}
    (b b' : AffineBasis (Fin (d+1)) ℝ (E d))
    (hU : (U : Set (E d))=interior (affineBasisHull b'))
    (e : E d ≃ᵃ[ℝ] E d) (he : ∀ i,e (b i)=b' i)
    {L m κ : ℝ} (hL : 0<L)
    (hf : LipschitzWith ⟨L,hL.le⟩ e) (hi : LipschitzWith ⟨L,hL.le⟩ e.symm)
    (C : PkComplex d) (hspace : C.space=affineBasisHull b) (hfinite : C.faces.Finite)
    (houter : restrictComplex C (frontier (affineBasisHull b))=simplexBoundaryComplex b)
    (hmin : ∀ s∈C.faces,s.card=d+1 → m≤diam (convexHull ℝ (s : Set (E d))))
    (hshape : fullFacePhysicalShapeBound d C κ) :
    ∃ F : BoundaryFittedMesh U,
      F.complex=simplicialComplexAffineImage C e.toAffineMap e.injective ∧
      restrictComplex F.complex (frontier (affineBasisHull b'))=simplexBoundaryComplex b' ∧
      traceFaceSets F (frontier (U : Set (E d)))=
        traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b' hU) (frontier (U : Set (E d))) ∧
      m/L≤F.minDiameter ∧ F.ShapeBound (L^2*κ) := by
  let R := lowShellFittedSimplex b C hspace hfinite houter
  have hhull : e '' affineBasisHull b=affineBasisHull b' := by
    erw [affineBasisHull,e.toAffineMap.image_convexHull,← Set.range_comp]
    erw [show e ∘ b=b' from funext he]
    rfl
  have himage : e '' (lowShellSimplexDomain b : Set (E d))=(U : Set (E d)) := by
    change e '' interior (affineBasisHull b)=(U : Set (E d))
    erw [e.toHomeomorphOfFiniteDimensional.image_interior,hhull,hU]
  let F := referenceAffineMeshOn e R himage
  have hFouter : restrictComplex F.complex (frontier (affineBasisHull b'))=
      simplexBoundaryComplex b' := lowShell_affine_boundary b b' e he C houter
  obtain ⟨hRmin,hRshape⟩ := lowShellFittedSimplex_bounds b C hspace hfinite houter hmin hshape
  have hbounds := lowShell_affineMesh_minimum_shape R
    (affineBasisHull_interior_nonempty b) e hL hf hi hRshape
  refine ⟨F,rfl,hFouter,lowShell_unsplit_trace b' hU F hFouter,?_,hbounds.2⟩
  exact (div_le_div_of_nonneg_right hRmin hL.le).trans hbounds.1

end RitzPk.Completion.Geometry.Host
