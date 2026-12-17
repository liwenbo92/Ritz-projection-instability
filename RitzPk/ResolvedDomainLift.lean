import RitzPk.ResolvedDomainFacets
import RitzPk.Completion.Geometry.CellwiseLift

/-! Number the vertices of every actual face in the reference cells used by
`CellwiseLift`. Subsets and strict subsets retain the same cell index, including
the empty subface. All equations below are equalities of the original sets. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.ResolvedDomain
open Set RitzMain.Analysis.Sobolev Completion.Geometry
open scoped Classical NNReal

variable {d m : ℕ} {D Ω : TopologicalSpace.Opens (E d)}
    (M : BoundaryFittedMesh D)

/-- Actual vertices of a face specified by local indices. -/
def faceAt (i : Fin (CellwiseLift.enumeration M).1) (t : Finset (Fin (d+1))) :
    Finset (E d) :=
  t.image (physicalTopCellBasis M.complex ((CellwiseLift.enumeration M).2 i))

theorem faceAt_card (i : Fin (CellwiseLift.enumeration M).1) (t : Finset (Fin (d+1))) :
    (faceAt M i t).card = t.card :=
  Finset.card_image_of_injective _ (physicalTopCellBasis M.complex
    ((CellwiseLift.enumeration M).2 i)).ind.injective

theorem faceAt_mem (i : Fin (CellwiseLift.enumeration M).1) (t : Finset (Fin (d+1)))
    (ht : t.Nonempty) : faceAt M i t ∈ M.complex.faces := by
  let c := (CellwiseLift.enumeration M).2 i
  refine M.complex.down_closed c.property.1 ?_ (ht.image _)
  intro x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  change physicalTopCellBasis M.complex c j ∈ (c.val : Set (E d))
  rw [← range_physicalTopCellBasis M.complex c]
  exact mem_range_self _

/-- Any original face can be indexed inside an actual full cell of the
fixed enumeration. -/
theorem exists_faceAt {s : Finset (E d)} (hs : s ∈ M.complex.faces) :
    ∃ i : Fin (CellwiseLift.enumeration M).1, ∃ t, faceAt M i t = s := by
  obtain ⟨c,hsc⟩ := face_in_topCell M hs
  obtain ⟨i,rfl⟩ := (CellwiseLift.enumeration M).2.surjective c
  let b := physicalTopCellBasis M.complex ((CellwiseLift.enumeration M).2 i)
  let t := Finset.univ.filter fun j => b j ∈ s
  refine ⟨i,t,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hj).2
  · intro hx
    have hx' : x ∈ range b := by
      unfold b
      rw [range_physicalTopCellBasis]
      exact hsc hx
    obtain ⟨j,rfl⟩ := hx'
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

/-- Proper subfaces are indexed without renumbering the parent simplex. -/
theorem faceAt_subface {i : Fin (CellwiseLift.enumeration M).1} {t : Finset (Fin (d+1))}
    {s : Finset (E d)} (hs : faceAt M i t = s)
    (u : Finset (E d)) (hu : u ⊂ s) :
    ∃ v ⊂ t, faceAt M i v = u := by
  let b := physicalTopCellBasis M.complex ((CellwiseLift.enumeration M).2 i)
  let v := t.filter fun j => b j ∈ u
  have hv : faceAt M i v = u := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      have hx' := hu.1 hx
      rw [← hs] at hx'
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx'
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hx⟩,rfl⟩
  refine ⟨v,Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩,hv⟩
  intro he
  rw [he,hs] at hv
  exact (Finset.ssubset_iff_subset_ne.mp hu).2 hv.symm

section Lift

variable (hne : (D : Set (E d)).Nonempty)
    (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
    {K : ℝ≥0} (hK : LipschitzWith K F)
    (P : ∀ s : simplicialTopCells M.complex,
      CellwiseLift.Chart m F (simplicialTopCellHull M.complex s))

theorem lift_referenceFace (i : Fin (CellwiseLift.mesh M hne F hF hK P).n) (t : Finset (Fin (d+1))) :
    (CellwiseLift.mesh M hne F hF hK P).referenceFace i t = convexHull ℝ (faceAt M i t : Set (E d)) := by
  rw [faceAt,Finset.coe_image]
  rfl

theorem lift_physicalFace (i : Fin (CellwiseLift.mesh M hne F hF hK P).n) (t : Finset (Fin (d+1))) :
    (CellwiseLift.mesh M hne F hF hK P).physicalFace i t = F '' (CellwiseLift.mesh M hne F hF hK P).referenceFace i t := by
  rw [CellwiseLift.physical_face]
  rfl

/-- A nonempty reference face is the hull of actual vertices of this
mesh, with the original cardinality. -/
theorem lift_source (i : Fin (CellwiseLift.mesh M hne F hF hK P).n) (t : Finset (Fin (d+1))) (ht : t.Nonempty) :
    ∃ s ∈ M.complex.faces, s.card = t.card ∧
      (CellwiseLift.mesh M hne F hF hK P).referenceFace i t = convexHull ℝ (s : Set (E d)) :=
  ⟨faceAt M i t,faceAt_mem M i t ht,faceAt_card M i t,
    lift_referenceFace M hne F hF hK P i t⟩

/-- The numbering for any mesh face and all its proper subfaces in the
same lifted cell. -/
theorem lift_face (s : Finset (E d)) (hs : s ∈ M.complex.faces) :
    ∃ i : Fin (CellwiseLift.mesh M hne F hF hK P).n, ∃ t : Finset (Fin (d+1)), t.card = s.card ∧
      (CellwiseLift.mesh M hne F hF hK P).referenceFace i t = convexHull ℝ (s : Set (E d)) ∧
      ∀ u ⊂ s, ∃ v ⊂ t, (CellwiseLift.mesh M hne F hF hK P).referenceFace i v = convexHull ℝ (u : Set (E d)) := by
  obtain ⟨i,t,he⟩ := exists_faceAt M hs
  refine ⟨i,t,?_,?_,?_⟩
  · rw [← he,faceAt_card]
  · rw [lift_referenceFace,he]
  · intro u hu
    obtain ⟨v,hv,hvu⟩ := faceAt_subface M he u hu
    exact ⟨v,hv,by rw [lift_referenceFace,hvu]⟩

/-- In particular all boundary facets and their subfaces survive using
the exact cell enumeration of `CellwiseLift.mesh`. -/
theorem lift_facet (s : Finset (E d)) (hs : s ∈ M.complex.faces) (hcard : s.card = d)
    (_hfront : convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d))) :
    ∃ i : Fin (CellwiseLift.mesh M hne F hF hK P).n, ∃ t : Finset (Fin (d+1)), t.card = d ∧
      (CellwiseLift.mesh M hne F hF hK P).referenceFace i t = convexHull ℝ (s : Set (E d)) ∧
      ∀ u ⊂ s, ∃ v ⊂ t, (CellwiseLift.mesh M hne F hF hK P).referenceFace i v = convexHull ℝ (u : Set (E d)) := by
  obtain ⟨i,t,ht,hface,hsub⟩ := lift_face M hne F hF hK P s hs
  exact ⟨i,t,ht.trans hcard,hface,hsub⟩

end Lift
end RitzPk.ResolvedDomain
