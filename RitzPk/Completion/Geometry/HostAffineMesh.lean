import RitzPk.Geometry.PhysicalMeshJoin
import RitzMain.Geometry.PhysicalSimilarityInradius
import RitzMain.Realization.CutSimilarityCovariance

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.SmoothCut Set Metric
open scoped Classical

variable {d : ℕ} {Q U : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostAffineMesh : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

def referenceAffineOpen (A : E d ≃ᵃ[ℝ] E d)
    (Q : TopologicalSpace.Opens (E d)) : TopologicalSpace.Opens (E d) :=
  ⟨A '' (Q:Set (E d)),A.toHomeomorphOfFiniteDimensional.isOpenMap _ Q.isOpen⟩

def referenceAffineMesh (A : E d ≃ᵃ[ℝ] E d) (M : BoundaryFittedMesh Q) :
    BoundaryFittedMesh (referenceAffineOpen A Q) where
  complex := simplicialComplexAffineImage M.complex A.toAffineMap A.injective
  finite_faces := simplicialComplexAffineImage_finite_faces _ _ _ M.finite_faces
  carrier_eq := by
    rw [simplicialComplexAffineImage_space,M.carrier_eq]
    exact A.toHomeomorphOfFiniteDimensional.image_closure _
  interior_fit := by
    intro t
    obtain ⟨s,hs,he⟩ := (simplicialComplexAffineImage_mem_faces
      M.complex A.toAffineMap A.injective t.val).mp t.property.1
    have hc := t.property.2
    rw [he,Finset.card_image_of_injective _ (show Function.Injective A.toAffineMap from A.injective)] at hc
    change interior (convexHull ℝ (t.val:Set (E d)))⊆A '' (Q:Set (E d))
    rw [he,convexHull_finset_affineImage]
    change interior (A.toHomeomorphOfFiniteDimensional '' (convexHull ℝ (s:Set (E d)))) ⊆ _
    rw [← A.toHomeomorphOfFiniteDimensional.image_interior]
    exact Set.image_mono (M.interior_fit ⟨s,hs,hc⟩)
  boundary_fit := by
    intro x hx
    change x∈frontier (A.toHomeomorphOfFiniteDimensional '' (Q:Set (E d))) at hx
    rw [← A.toHomeomorphOfFiniteDimensional.image_frontier] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨s,hs,hys,hB⟩ := M.boundary_fit y hy
    refine ⟨s.image A.toAffineMap,simplicialComplexAffineImage_image_face M.complex A.toAffineMap A.injective hs,?_,?_⟩
    · rw [convexHull_finset_affineImage]
      exact ⟨y,hys,rfl⟩
    · change convexHull ℝ (s.image A.toAffineMap:Set (E d))⊆frontier (A.toHomeomorphOfFiniteDimensional '' (Q:Set (E d)))
      rw [convexHull_finset_affineImage,← A.toHomeomorphOfFiniteDimensional.image_frontier]
      exact Set.image_mono hB

/-- Use a literally specified image domain; the actual complex is unchanged. -/
def referenceAffineMeshOn (A : E d ≃ᵃ[ℝ] E d) (M : BoundaryFittedMesh Q)
    (hU : A '' (Q:Set (E d))=(U:Set (E d))) : BoundaryFittedMesh U where
  complex := (referenceAffineMesh A M).complex
  finite_faces := (referenceAffineMesh A M).finite_faces
  carrier_eq := (referenceAffineMesh A M).carrier_eq.trans (congrArg closure hU)
  interior_fit := fun s => by
    rw [← hU]
    exact (referenceAffineMesh A M).interior_fit s
  boundary_fit := by
    intro x hx
    rw [← hU] at hx
    obtain ⟨s,hs,hxs,hB⟩ := (referenceAffineMesh A M).boundary_fit x hx
    exact ⟨s,hs,hxs,by simpa only [referenceAffineOpen,hU] using! hB⟩

@[simp] theorem referenceAffineMesh_faces (A : E d ≃ᵃ[ℝ] E d)
    (M : BoundaryFittedMesh Q) :
    (referenceAffineMesh A M).complex.faces=
      (fun s:Finset (E d) => s.image A.toAffineMap) '' M.complex.faces := rfl

theorem referenceAffineMesh_space (A : E d ≃ᵃ[ℝ] E d)
    (M : BoundaryFittedMesh Q) :
    (referenceAffineMesh A M).complex.space=A '' M.complex.space :=
  simplicialComplexAffineImage_space M.complex A.toAffineMap A.injective

def referenceAffineTopCell (A : E d ≃ᵃ[ℝ] E d) (M : BoundaryFittedMesh Q)
    (s : simplicialTopCells M.complex) :
    simplicialTopCells (referenceAffineMesh A M).complex :=
  ⟨s.val.image A.toAffineMap,simplicialComplexAffineImage_image_face M.complex A.toAffineMap A.injective s.property.1,
    (Finset.card_image_of_injective _ (show Function.Injective A.toAffineMap from A.injective)).trans s.property.2⟩

theorem referenceAffineTopCell_bijective (A : E d ≃ᵃ[ℝ] E d) (M : BoundaryFittedMesh Q) :
    Function.Bijective (referenceAffineTopCell A M) := by
  constructor
  · intro s t h
    apply Subtype.ext
    exact Finset.image_injective A.injective (congrArg Subtype.val h)
  · intro t
    obtain ⟨s,hs,he⟩ := (simplicialComplexAffineImage_mem_faces
      M.complex A.toAffineMap A.injective t.val).mp t.property.1
    have hc := t.property.2
    rw [he,Finset.card_image_of_injective _ (show Function.Injective A.toAffineMap from A.injective)] at hc
    exact ⟨⟨s,hs,hc⟩,Subtype.ext he.symm⟩

def referenceAffineTopCellEquiv (A : E d ≃ᵃ[ℝ] E d) (M : BoundaryFittedMesh Q) :
    simplicialTopCells M.complex ≃ simplicialTopCells (referenceAffineMesh A M).complex :=
  Equiv.ofBijective (referenceAffineTopCell A M) (referenceAffineTopCell_bijective A M)

theorem referenceAffineTopCell_hull (A : E d ≃ᵃ[ℝ] E d) (M : BoundaryFittedMesh Q)
    (s : simplicialTopCells M.complex) :
    simplicialTopCellHull (referenceAffineMesh A M).complex (referenceAffineTopCell A M s)=
      A '' simplicialTopCellHull M.complex s :=
  convexHull_finset_affineImage A.toAffineMap s.val

/-- Complete whole-hull traces, for every boundary subset, follow the
same actual affine image. No vertex-induced trace is substituted. -/
theorem referenceAffineMesh_trace (A : E d ≃ᵃ[ℝ] E d)
    (M : BoundaryFittedMesh Q) (S : Set (E d)) :
    traceFaceSets (referenceAffineMesh A M) (A '' S)=
      (fun T => A '' T) '' traceFaceSets M S := by
  ext T
  constructor
  · rintro ⟨t,ht,rfl,hB⟩
    obtain ⟨s,hs,rfl⟩ := (simplicialComplexAffineImage_mem_faces
      M.complex A.toAffineMap A.injective t).mp ht
    rw [convexHull_finset_affineImage] at hB ⊢
    refine ⟨_,⟨s,hs,rfl,?_⟩,rfl⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := hB ⟨x,hx,rfl⟩
    exact A.injective he ▸ hy
  · rintro ⟨T,⟨s,hs,rfl,hB⟩,rfl⟩
    refine ⟨s.image A.toAffineMap,simplicialComplexAffineImage_image_face M.complex A.toAffineMap A.injective hs,
      (convexHull_finset_affineImage A.toAffineMap s).symm,?_⟩
    exact Set.image_mono hB

def referenceTranslation (c : E d) : E d ≃ᵃ[ℝ] E d :=
  cutPhysicalSimilarity c 1 zero_lt_one

@[simp] theorem referenceTranslation_apply (c x : E d) :
    referenceTranslation c x=c+x := by
  simp only [referenceTranslation,cutPhysicalSimilarity_apply,one_smul]

theorem referenceTranslation_inverse_image (c : E d) (S : Set (E d)) :
    referenceTranslation c '' (referenceTranslation (-c) '' S)=S := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa only [referenceTranslation_apply,add_neg_cancel_left] using hy
  · intro hx
    refine ⟨referenceTranslation (-c) x,⟨x,hx,rfl⟩,?_⟩
    simp only [referenceTranslation_apply,add_neg_cancel_left]

theorem referenceTranslation_diameter (c : E d) (S : Set (E d)) :
    diam (referenceTranslation c '' S)=diam S := by
  have hf : (referenceTranslation c:E d→E d)=(fun x => c+x) :=
    funext (referenceTranslation_apply c)
  rw [hf]
  exact diam_translate S c

theorem referenceTranslation_inradius (c : E d) (S : Set (E d)) :
    physicalInradius (referenceTranslation c '' S)=physicalInradius S := by
  have hf : (referenceTranslation c:E d→E d)=(fun x => c+x) :=
    funext (referenceTranslation_apply c)
  rw [hf]
  exact physicalInradius_translate S c

/-- Translation preserves the genuine attained minimum, not an assigned
mesh scale. The proof uses the complete actual top-cell bijection. -/
theorem referenceTranslation_minimum (c : E d) (M : BoundaryFittedMesh Q)
    (hne : (Q:Set (E d)).Nonempty) :
    (referenceAffineMesh (referenceTranslation c) M).minDiameter=M.minDiameter := by
  let A := referenceTranslation c
  let N := referenceAffineMesh A M
  have hneN : (referenceAffineOpen A Q:Set (E d)).Nonempty := hne.image A
  have hdiam (s : simplicialTopCells M.complex) :
      diam (simplicialTopCellHull N.complex (referenceAffineTopCell A M s))=
        diam (simplicialTopCellHull M.complex s) := by
    rw [referenceAffineTopCell_hull]
    exact referenceTranslation_diameter c _
  apply le_antisymm
  · obtain ⟨s,hs⟩ := (M.minDiameter_isLeast hne).1
    have h := (N.minDiameter_isLeast hneN).2 ⟨referenceAffineTopCell A M s,rfl⟩
    dsimp only at h hs
    rw [hdiam,hs] at h
    exact h
  · obtain ⟨t,ht⟩ := (N.minDiameter_isLeast hneN).1
    obtain ⟨s,rfl⟩ := (referenceAffineTopCell_bijective A M).2 t
    dsimp only at ht
    rw [hdiam] at ht
    exact ht ▸ (M.minDiameter_isLeast hne).2 ⟨s,rfl⟩

theorem referenceTranslation_shape (c : E d) (M : BoundaryFittedMesh Q)
    {κ : ℝ} (hκ : M.ShapeBound κ) :
    (referenceAffineMesh (referenceTranslation c) M).ShapeBound κ := by
  intro t
  obtain ⟨s,rfl⟩ := (referenceAffineTopCell_bijective (referenceTranslation c) M).2 t
  rw [referenceAffineTopCell_hull]
  dsimp only
  rw [referenceTranslation_diameter,referenceTranslation_inradius]
  exact hκ s

end RitzPk.Completion.Geometry.Host
