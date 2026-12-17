import RitzPk.Completion.HighDim.PacketCompleteCollar
import RitzPk.Completion.Core.PiecewiseAffineMesh

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open scoped Classical

/-- The set of complete hulls in a trace, in an arbitrary affine space. -/
def complexTraceHulls {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : _root_.Geometry.SimplicialComplex ℝ V) (B : Set V) : Set (Set V) :=
  {S | ∃ s ∈ K.faces, S=convexHull ℝ (s : Set V) ∧ S ⊆ B}

theorem complexTraceHulls_eq_of_restriction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K L : _root_.Geometry.SimplicialComplex ℝ V) (B : Set V)
    (h : restrictComplex K B=restrictComplex L B) :
    complexTraceHulls K B=complexTraceHulls L B := by
  have hforward (A C : _root_.Geometry.SimplicialComplex ℝ V)
      (he : restrictComplex A B=restrictComplex C B) :
      complexTraceHulls A B ⊆ complexTraceHulls C B := by
    rintro S ⟨s,hs,rfl,hB⟩
    have hsB : s ∈ (restrictComplex A B).faces :=
      ⟨hs,(subset_convexHull ℝ _).trans hB⟩
    rw [he] at hsB
    exact ⟨s,hsB.1,rfl,hB⟩
  exact Set.Subset.antisymm (hforward K L h) (hforward L K h.symm)

theorem complexTraceHulls_affineImage {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (K : _root_.Geometry.SimplicialComplex ℝ V) (f : V →ᵃ[ℝ] W)
    (hf : Function.Injective f) (B : Set V) :
    complexTraceHulls (simplicialComplexAffineImage K f hf) (f '' B)=
      (fun S => f '' S) '' complexTraceHulls K B := by
  ext S
  constructor
  · rintro ⟨t,ht,rfl,htB⟩
    obtain ⟨s,hs,rfl⟩ := ht
    rw [convexHull_finset_affineImage] at htB ⊢
    refine ⟨_,⟨s,hs,rfl,?_⟩,rfl⟩
    exact (Set.image_subset_image_iff hf).mp htB
  · rintro ⟨S,⟨s,hs,rfl,hB⟩,rfl⟩
    exact ⟨s.image f,⟨s,hs,rfl⟩,(convexHull_finset_affineImage f s).symm,
      Set.image_mono hB⟩

/-- A real finite complex covering an actual regular-open domain, with
its complete boundary represented by a subcomplex, is a fitted mesh. -/
def fittedMeshOfRegularOpenComplex {d : ℕ} (D : TopologicalSpace.Opens (E d))
    (K B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hfin : K.faces.Finite) (hspace : K.space=closure (D : Set (E d)))
    (hregular : interior (closure (D : Set (E d)))=(D : Set (E d)))
    (hBK : B ≤ K) (hBspace : B.space=frontier (D : Set (E d))) : BoundaryFittedMesh D where
  complex := K
  finite_faces := hfin
  carrier_eq := hspace
  interior_fit := by
    intro s
    rw [← hregular,← hspace]
    exact interior_mono (K.convexHull_subset_space s.property.1)
  boundary_fit := by
    intro x hx
    rw [← hBspace] at hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact ⟨s,hBK hs,hxs,by rw [← hBspace]; exact B.convexHull_subset_space hs⟩

end RitzPk.Completion.HighDim

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim
open scoped Classical

variable {n : ℕ}

/-- Exact physical transport of the actual root, frame or collar domain. -/
def sourceOpen (U : Set (Ambient n)) (hU : IsOpen U) : TopologicalSpace.Opens (E (n+2)) :=
  ⟨(coordHomeomorph n).symm '' U,(coordHomeomorph n).symm.isOpenMap U hU⟩

theorem sourceOpen_regular {U : Set (Ambient n)} (hU : IsOpen U)
    (hreg : interior (closure U)=U) :
    interior (closure (sourceOpen U hU : Set (E (n+2))))=(sourceOpen U hU : Set (E (n+2))) := by
  change interior (closure ((coordHomeomorph n).symm '' U))=(coordHomeomorph n).symm '' U
  rw [← (coordHomeomorph n).symm.image_closure,← (coordHomeomorph n).symm.image_interior,hreg]

/-- The resulting mesh retains the literal affine image complex. -/
def sourceFittedMesh {U : Set (Ambient n)} (hU : IsOpen U)
    (K B : _root_.Geometry.SimplicialComplex ℝ (Ambient n))
    (hfin : K.faces.Finite) (hspace : K.space=closure U)
    (hreg : interior (closure U)=U) (hBK : B ≤ K) (hBspace : B.space=frontier U) :
    BoundaryFittedMesh (sourceOpen U hU) :=
  fittedMeshOfRegularOpenComplex (sourceOpen U hU) (sourcePhysicalComplex K) (sourcePhysicalComplex B)
    (simplicialComplexAffineImage_finite_faces K (joinCoordinateAffine n)
      (joinCoordinateAffine_injective n) hfin)
    (by
      rw [sourcePhysicalComplex,simplicialComplexAffineImage_space,hspace]
      exact (coordHomeomorph n).symm.image_closure U)
    (sourceOpen_regular hU hreg)
    (by intro s hs; obtain ⟨t,ht,rfl⟩ := hs; exact ⟨t,hBK ht,rfl⟩)
    (by
      rw [sourcePhysicalComplex,simplicialComplexAffineImage_space,hBspace]
      exact (coordHomeomorph n).symm.image_frontier U)

/-- Rename an already constructed fitted mesh by an exact domain
identity.  The complex and all full cells remain definitionally the same. -/
def fittedMeshOnEqualOpen {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (U : TopologicalSpace.Opens (E d))
    (hU : (D : Set (E d))=(U : Set (E d))) : BoundaryFittedMesh U where
  complex := M.complex
  finite_faces := M.finite_faces
  carrier_eq := by rw [M.carrier_eq,hU]
  interior_fit := by intro s; rw [← hU]; exact M.interior_fit s
  boundary_fit := by
    intro x hx
    rw [← hU] at hx
    obtain ⟨s,hs,hxs,hB⟩ := M.boundary_fit x hx
    exact ⟨s,hs,hxs,by simpa only [hU] using hB⟩

theorem physicalTraceHulls_eq {D : TopologicalSpace.Opens (E (n+2))}
    (M : BoundaryFittedMesh D) (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n))
    (hK : M.complex=sourcePhysicalComplex K) (B : Set (Ambient n)) :
    traceFaceSets M ((coordHomeomorph n).symm '' B)=
      (fun S => (coordHomeomorph n).symm '' S) '' complexTraceHulls K B := by
  change complexTraceHulls M.complex ((coordHomeomorph n).symm '' B)=_
  rw [hK]
  exact complexTraceHulls_affineImage K (joinCoordinateAffine n)
    (joinCoordinateAffine_injective n) B

end RitzPk.PacketPacking
