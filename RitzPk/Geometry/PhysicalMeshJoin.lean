import RitzPk.Seeds.PhysicalTraceSection
import RitzPk.Geometry.WordGeometry
import RitzMain.Geometry.CommonSubcomplexGluing
import RitzMain.Geometry.SimplicialComplexAffineTransport

/-! Actual finite mesh joining and similarity images. Boundary complexes
use WHOLE HULLS contained in a boundary, not just vertices there: the
ordinary diagonal of the planar nonconvex parent is not a boundary face.
This file implements the finite-depth geometry, leaving the separate
physical shape/inradius and energy identification to its consumers. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set
open scoped Classical BigOperators
variable {d : ℕ}
abbrev PkComplex (d : ℕ) := _root_.Geometry.SimplicialComplex ℝ (E d)

/-- Literal whole-hull restriction, closed under taking subfaces. -/
def hullRestrictedComplex (K : PkComplex d) (B : Set (E d)) : PkComplex d where
  faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set (E d)) ⊆ B}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1,?_⟩
    intro t ht hne
    exact ⟨K.down_closed hs.1 ht hne,(convexHull_mono (by exact_mod_cast ht)).trans hs.2⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

theorem hullRestricted_le (K : PkComplex d) (B : Set (E d)) : hullRestrictedComplex K B ≤ K := fun _ hs => hs.1

theorem hullRestricted_space_subset (K : PkComplex d) (B : Set (E d)) : (hullRestrictedComplex K B).space ⊆ B := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact hs.2 hxs

theorem hullBoundary_space {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) :
    (hullRestrictedComplex M.complex (frontier (D : Set (E d)))).space = frontier (D : Set (E d)) := by
  apply Subset.antisymm (hullRestricted_space_subset _ _)
  intro x hx
  obtain ⟨s,hs,hxs,hB⟩ := M.boundary_fit x hx
  exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,⟨hs,hB⟩,hxs⟩

/-- A vertex of a simplex has barycentric coordinate one only at that
vertex. All other points of the closed simplex have strictly smaller
coordinate. The trusted affine basis is on a FULL containing cell. -/
theorem simplex_coord_lt_one_except {b : AffineBasis (Fin (d+1)) ℝ (E d)} (i : Fin (d+1))
    {x : E d} (hx : x ∈ convexHull ℝ (range b)) (hne : x ≠ b i) : b.coord i x < 1 := by
  classical
  have hn : ∀ j, 0 ≤ b.coord j x := by rw [b.convexHull_eq_nonneg_coord] at hx; exact hx
  have hsum := b.sum_coord_apply_eq_one x
  have hle : b.coord i x ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  apply lt_of_le_of_ne hle
  intro h
  have hother (j : Fin (d+1)) (hj : j ≠ i) : b.coord j x = 0 := by
    have hrest := Finset.sum_erase_add Finset.univ (fun j => b.coord j x) (Finset.mem_univ i)
    rw [hsum,h] at hrest
    have hjle : b.coord j x ≤ ∑ a ∈ Finset.univ.erase i, b.coord a x :=
      Finset.single_le_sum (fun j _ => hn j) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    linarith [hn j]
  apply hne
  have he := b.affineCombination_coord_eq_self x
  rw [Finset.univ.affineCombination_eq_linear_combination b _ hsum] at he
  rw [← he,Finset.sum_eq_single i]
  · rw [h,one_smul]
  · intro j hj hjne; rw [hother j hjne,zero_smul]
  · simp

/-- Every vertex of a mesh face must occur in ANY finite generating set
of the same convex hull. Proof uses a strict affine half-space, not a
possibly false claim that equality of arbitrary hulls implies equality
of arbitrary vertex sets. -/
theorem meshFace_vertices_subset_of_hull_eq {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    {s t : Finset (E d)} (hs : s ∈ M.complex.faces)
    (he : convexHull ℝ (s : Set (E d)) = convexHull ℝ (t : Set (E d))) : s ⊆ t := by
  classical
  obtain ⟨T,hst⟩ := face_in_topCell M hs
  let b := physicalTopCellBasis M.complex T
  intro v hv
  have hvT : v ∈ range b := by rw [range_physicalTopCellBasis]; exact hst hv
  obtain ⟨i,rfl⟩ := hvT
  by_contra hn
  have hsmall (y : E d) (hy : y ∈ t) : b.coord i y < 1 := by
    apply simplex_coord_lt_one_except i
    · rw [range_physicalTopCellBasis]
      exact convexHull_mono (by exact_mod_cast hst) (he.symm ▸ (subset_convexHull ℝ (t : Set (E d)) hy))
    · exact fun h => hn (h ▸ hy)
  have hsubset : b.coord i '' (t : Set (E d)) ⊆ Set.Iio 1 := by rintro _ ⟨y,hy,rfl⟩; exact hsmall y hy
  have hcv := convexHull_min hsubset (convex_Iio (𝕜 := ℝ) (1:ℝ))
  have hvh : b i ∈ convexHull ℝ (t : Set (E d)) := he ▸ (subset_convexHull ℝ (s : Set (E d)) hv)
  have hmem : b.coord i (b i) ∈ convexHull ℝ (b.coord i '' (t : Set (E d))) := by
    rw [← AffineMap.image_convexHull]; exact ⟨_,hvh,rfl⟩
  have hlt := hcv hmem
  simpa [AffineBasis.coord_apply] using hlt

/-- Hull match of actual mesh faces gives literal face-set match, because
both finite generating sets are vertices of nondegenerate simplices. -/
theorem meshFace_eq_of_hull_eq {D U : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) (N : BoundaryFittedMesh U)
    {s t : Finset (E d)} (hs : s ∈ M.complex.faces) (ht : t ∈ N.complex.faces)
    (he : convexHull ℝ (s : Set (E d)) = convexHull ℝ (t : Set (E d))) : s = t :=
  Finset.Subset.antisymm (meshFace_vertices_subset_of_hull_eq M hs he) (meshFace_vertices_subset_of_hull_eq N ht he.symm)

theorem hullRestricted_eq_of_traceFaceSets {D U : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D) (N : BoundaryFittedMesh U) (B : Set (E d))
    (h : traceFaceSets M B = traceFaceSets N B) : hullRestrictedComplex M.complex B = hullRestrictedComplex N.complex B := by
  ext s
  constructor
  · intro hs
    have hm : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets N B := by rw [← h]; exact ⟨s,hs.1,rfl,hs.2⟩
    obtain ⟨t,ht,he,hB⟩ := hm
    have e := meshFace_eq_of_hull_eq M N hs.1 ht he
    subst t; exact ⟨ht,hB⟩
  · intro hs
    have hm : convexHull ℝ (s : Set (E d)) ∈ traceFaceSets M B := by rw [h]; exact ⟨s,hs.1,rfl,hs.2⟩
    obtain ⟨t,ht,he,hB⟩ := hm
    have e := meshFace_eq_of_hull_eq N M hs.1 ht he
    subst t; exact ⟨ht,hB⟩

/-- A finite family of actual complexes with cross-face gluing. Each
face of the result literally comes from one component; no arbitrary
refinement or extra cross face is introduced. -/
def joinFiniteComplex {I : Type*} (K : I → PkComplex d)
    (cross : ∀ i j, i ≠ j → ∀ s ∈ (K i).faces, ∀ t ∈ (K j).faces,
      convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) ⊆ convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d)))) : PkComplex d where
  faces := ⋃ i, (K i).faces
  isRelLowerSet_faces := by
    intro s hs; obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact ⟨(K i).nonempty_of_mem_faces hi,fun t ht hne => mem_iUnion.mpr ⟨i,(K i).down_closed hi ht hne⟩⟩
  indep := by intro s hs; obtain ⟨i,hi⟩ := mem_iUnion.mp hs; exact (K i).indep hi
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs; obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    by_cases e : i=j
    · subst j; exact (K i).inter_subset_convexHull hi hj
    · exact cross i j e s hi t hj

theorem joinFiniteComplex_space {I : Type*} (K : I → PkComplex d) (cross) :
    (joinFiniteComplex K cross).space = ⋃ i, (K i).space := by
  ext x; constructor
  · intro hx; obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i,_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hi,hxs⟩⟩
  · intro hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hi
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,mem_iUnion.mpr ⟨i,hs⟩,hxs⟩

/-- Join actual meshes after verifying cover and common-face intersections.
Boundary fit uses genuine hull coverage. Every top face belongs to a
component, so interior fit follows from the original component's fit. -/
def joinFiniteMesh {I : Type*} [Finite I] (D : TopologicalSpace.Opens (E d))
    (U : I → TopologicalSpace.Opens (E d)) (M : ∀ i, BoundaryFittedMesh (U i))
    (hsub : ∀ i, (U i : Set (E d)) ⊆ D)
    (hcover : (⋃ i, closure (U i : Set (E d))) = closure (D : Set (E d)))
    (cross : ∀ i j, i ≠ j → ∀ s ∈ (M i).complex.faces, ∀ t ∈ (M j).complex.faces,
      convexHull ℝ (s : Set (E d)) ∩ convexHull ℝ (t : Set (E d)) ⊆ convexHull ℝ ((s : Set (E d)) ∩ (t : Set (E d))))
    (hboundary : ∀ x ∈ frontier (D : Set (E d)), ∃ i s, s ∈ (M i).complex.faces ∧
      x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d))) : BoundaryFittedMesh D where
  complex := joinFiniteComplex (fun i => (M i).complex) cross
  finite_faces := Set.finite_iUnion (fun i => (M i).finite_faces)
  carrier_eq := by rw [joinFiniteComplex_space]; simp_rw [(M _).carrier_eq]; exact hcover
  interior_fit := by
    intro s; obtain ⟨i,hi⟩ := mem_iUnion.mp s.property.1
    exact ((M i).interior_fit ⟨s.val,hi,s.property.2⟩).trans (hsub i)
  boundary_fit := by
    intro x hx; obtain ⟨i,s,hs,hx',hb⟩ := hboundary x hx
    exact ⟨s,mem_iUnion.mpr ⟨i,hs⟩,hx',hb⟩

namespace ChildSimilarity
/-- Genuine homeomorphism with the actual inverse. -/
def homeomorph (F : ChildSimilarity d) : E d ≃ₜ E d where
  toFun := F.apply
  invFun := F.inv
  left_inv := F.inv_apply
  right_inv := F.apply_inv
  continuous_toFun := by unfold ChildSimilarity.apply; fun_prop
  continuous_invFun := by unfold ChildSimilarity.inv; fun_prop

def imageOpen (F : ChildSimilarity d) (D : TopologicalSpace.Opens (E d)) : TopologicalSpace.Opens (E d) :=
  ⟨F.apply '' (D : Set (E d)),F.homeomorph.isOpenMap _ D.isOpen⟩

def meshImage (F : ChildSimilarity d) {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) : BoundaryFittedMesh (F.imageOpen D) where
  complex := simplicialComplexAffineImage M.complex F.affineMap F.injective
  finite_faces := simplicialComplexAffineImage_finite_faces _ _ _ M.finite_faces
  carrier_eq := by
    rw [simplicialComplexAffineImage_space,M.carrier_eq]
    exact F.homeomorph.image_closure _
  interior_fit := by
    intro t
    obtain ⟨s,hs,he⟩ := (simplicialComplexAffineImage_mem_faces M.complex F.affineMap F.injective t.val).mp t.property.1
    have hcard : s.card = d+1 := by
      have htcard := t.property.2
      letI : DecidableEq (E d) := fun a b => Classical.propDecidable (a = b)
      rw [he] at htcard
      exact (Finset.card_image_of_injective s (show Function.Injective F.affineMap from F.injective)).symm.trans htcard
    change interior (convexHull ℝ (t.val : Set (E d))) ⊆ _
    rw [he,convexHull_finset_affineImage]
    change interior (F.homeomorph '' (convexHull ℝ (s : Set (E d)))) ⊆ _
    rw [← F.homeomorph.image_interior]
    exact Set.image_mono (M.interior_fit ⟨s,hs,hcard⟩)
  boundary_fit := by
    intro x hx
    change x ∈ frontier (F.homeomorph '' (D : Set (E d))) at hx
    rw [← F.homeomorph.image_frontier] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨s,hs,hys,hB⟩ := M.boundary_fit y hy
    refine ⟨_,simplicialComplexAffineImage_image_face M.complex F.affineMap F.injective hs,?_,?_⟩
    · rw [convexHull_finset_affineImage]; exact ⟨y,hys,rfl⟩
    · rw [convexHull_finset_affineImage]
      change _ ⊆ frontier (F.homeomorph '' (D : Set (E d)))
      rw [← F.homeomorph.image_frontier]; exact Set.image_mono hB

theorem traceFaceSets_image (F : ChildSimilarity d) {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) (B : Set (E d)) :
    traceFaceSets (F.meshImage M) (F.apply '' B) = (fun S => F.apply '' S) '' traceFaceSets M B := by
  ext S; constructor
  · rintro ⟨t,ht,rfl,hB⟩
    obtain ⟨s,hs,he⟩ := (simplicialComplexAffineImage_mem_faces M.complex F.affineMap F.injective t).mp ht
    subst t; rw [convexHull_finset_affineImage] at hB ⊢
    refine ⟨_,⟨s,hs,rfl,?_⟩,rfl⟩
    intro x hx; obtain ⟨y,hy,he⟩ := hB ⟨x,hx,rfl⟩; exact F.injective he ▸ hy
  · rintro ⟨S,⟨s,hs,rfl,hB⟩,rfl⟩
    refine ⟨_,simplicialComplexAffineImage_image_face M.complex F.affineMap F.injective hs,
      (convexHull_finset_affineImage F.affineMap s).symm,?_⟩
    exact Set.image_mono hB
end ChildSimilarity
end RitzPk
