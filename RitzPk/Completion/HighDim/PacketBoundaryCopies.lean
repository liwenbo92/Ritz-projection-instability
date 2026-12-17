import RitzPk.Completion.HighDim.PacketPrescribedFrame
import RitzMain.Geometry.PrescribedAnnulusEnds

/-!
# One complete root boundary and its literal child boundary copies

The actual closed children are pairwise disjoint and strictly inside the
true open parent. Their complete frontier complexes and the root frontier
complex therefore have disjoint spaces. The finite union of their actual
face sets is a geometric simplicial complex. Its restrictions recover
every original component literally. No independent child triangulations
are selected or identified by equality of their carriers.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzMain.Geometry.Collar
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-family form of the protected disjoint end-complex union. -/
def disjointFamilyComplex {ι : Type*} (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hdis : Pairwise (fun i j => Disjoint (K i).space (K j).space)) :
    _root_.Geometry.SimplicialComplex ℝ E where
  faces := ⋃ i, (K i).faces
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact ⟨(K i).nonempty_of_mem_faces hi,
      fun t ht hne => mem_iUnion.mpr ⟨i,(K i).down_closed hi ht hne⟩⟩
  indep := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact (K i).indep hi
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    by_cases hij : i=j
    · subst j
      exact (K i).inter_subset_convexHull hi hj
    · rintro x ⟨hxs,hxt⟩
      exact False.elim (Set.disjoint_left.mp (hdis hij)
        ((K i).convexHull_subset_space hi hxs) ((K j).convexHull_subset_space hj hxt))

theorem disjointFamilyComplex_space {ι : Type*}
    (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hdis : Pairwise (fun i j => Disjoint (K i).space (K j).space)) :
    (disjointFamilyComplex K hdis).space=⋃ i, (K i).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i,_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hi,hxs⟩⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hi
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s,mem_iUnion.mpr ⟨i,hs⟩,hxs⟩

theorem disjointFamilyComplex_finite {ι : Type*} [Finite ι]
    (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hdis : Pairwise (fun i j => Disjoint (K i).space (K j).space))
    (hK : ∀ i, (K i).faces.Finite) : (disjointFamilyComplex K hdis).faces.Finite :=
  Set.finite_iUnion hK

theorem disjointFamilyComplex_restrict {ι : Type*}
    (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hdis : Pairwise (fun i j => Disjoint (K i).space (K j).space)) (i : ι) :
    restrictComplex (disjointFamilyComplex K hdis) (K i).space=K i := by
  ext s
  constructor
  · rintro ⟨hs,hsub⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hs
    by_cases hji : j=i
    · simpa only [hji] using hj
    · obtain ⟨x,hx⟩ := (K j).nonempty_of_mem_faces hj
      exact False.elim (Set.disjoint_left.mp (hdis hji)
        ((K j).subset_space hj hx) (hsub hx))
  · intro hs
    exact ⟨mem_iUnion.mpr ⟨i,hs⟩,(K i).subset_space hs⟩

end RitzPk.Completion.HighDim.SourceRelative

namespace RitzPk.PacketPacking
open Set RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

def childProductAffine (i : Fin (childCount p M)) : Ambient p →ᵃ[ℝ] Ambient p :=
  (coordLinearEquiv p).toAffineMap.comp
    ((physicalChild hp hlarge i).affineMap.comp (coordLinearEquiv p).symm.toAffineMap)

@[simp] theorem childProductAffine_apply (i : Fin (childCount p M)) (x : Ambient p) :
    childProductAffine hp hlarge i x=childProduct hp hlarge i x := rfl

theorem childProductAffine_injective (i : Fin (childCount p M)) :
    Function.Injective (childProductAffine hp hlarge i) := (childProduct hp hlarge i).injective

def childBoundaryCopy (B : _root_.Geometry.SimplicialComplex ℝ (Ambient p))
    (i : Fin (childCount p M)) : _root_.Geometry.SimplicialComplex ℝ (Ambient p) :=
  RitzMain.Geometry.simplicialComplexAffineImage B (childProductAffine hp hlarge i)
    (childProductAffine_injective hp hlarge i)

theorem childBoundaryCopy_space (B : _root_.Geometry.SimplicialComplex ℝ (Ambient p))
    (i : Fin (childCount p M)) :
    (childBoundaryCopy hp hlarge B i).space=childProduct hp hlarge i '' B.space :=
  RitzMain.Geometry.simplicialComplexAffineImage_space B (childProductAffine hp hlarge i)
    (childProductAffine_injective hp hlarge i)

/-- Produce the complete frame-frontier complex from one root mesh and
its actual child images, with exact component restriction identities. -/
theorem packet_boundary_copies
    (B : _root_.Geometry.SimplicialComplex ℝ (Ambient p))
    (hBspace : B.space=frontier (rootOpen p M)) (hBfinite : B.faces.Finite) :
    ∃ T : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      T.space=frontier (packetFrameProduct hp hlarge) ∧ T.faces.Finite ∧
      restrictComplex T (frontier (rootOpen p M))=B ∧
      (∀ i, restrictComplex T (childProduct hp hlarge i '' frontier (rootOpen p M))=
        childBoundaryCopy hp hlarge B i) ∧
      (∀ s ∈ T.faces, s ∈ B.faces ∨ ∃ i, s ∈ (childBoundaryCopy hp hlarge B i).faces) := by
  let K : Option (Fin (childCount p M)) → _root_.Geometry.SimplicialComplex ℝ (Ambient p)
    | none => B
    | some i => childBoundaryCopy hp hlarge B i
  have hchild (i : Fin (childCount p M)) :
      (K (some i)).space=childProduct hp hlarge i '' frontier (rootOpen p M) := by
    rw [show K (some i)=childBoundaryCopy hp hlarge B i from rfl,
      childBoundaryCopy_space,hBspace]
  have hrootchild (i : Fin (childCount p M)) : Disjoint (K none).space (K (some i)).space := by
    rw [show K none=B from rfl,hBspace,hchild i]
    apply Set.disjoint_left.mpr
    intro x hxroot hxchild
    have hxclosed : x ∈ closedChildProduct hp hlarge i := Set.image_mono frontier_subset_closure hxchild
    have hxopen := closedChildProduct_inside hp hlarge i hxclosed
    rw [(rootOpen_isOpen p M).frontier_eq] at hxroot
    exact hxroot.2 hxopen
  have hdis : Pairwise (fun i j => Disjoint (K i).space (K j).space) := by
    intro i j hij
    cases i with
    | none =>
        cases j with
        | none => exact (hij rfl).elim
        | some j => exact hrootchild j
    | some i =>
        cases j with
        | none => exact (hrootchild i).symm
        | some j =>
            rw [hchild i,hchild j]
            apply (closedChildProduct_disjoint hp hlarge
              (fun h => hij (congrArg some h))).mono
            · exact Set.image_mono frontier_subset_closure
            · exact Set.image_mono frontier_subset_closure
  let T := disjointFamilyComplex K hdis
  have hTspace : T.space=frontier (packetFrameProduct hp hlarge) := by
    rw [disjointFamilyComplex_space,frontier_packetFrameProduct]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact Or.inl (hBspace ▸ hi)
      | some i => exact Or.inr (mem_iUnion.mpr ⟨i,(hchild i) ▸ hi⟩)
    · rintro (hx|hx)
      · exact mem_iUnion.mpr ⟨none,hBspace.symm ▸ hx⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨some i,(hchild i).symm ▸ hi⟩
  refine ⟨T,hTspace,disjointFamilyComplex_finite K hdis ?_,?_,?_,?_⟩
  · intro i
    cases i with
    | none => exact hBfinite
    | some i =>
        exact RitzMain.Geometry.simplicialComplexAffineImage_finite_faces
          B (childProductAffine hp hlarge i) (childProductAffine_injective hp hlarge i) hBfinite
  · have h := disjointFamilyComplex_restrict K hdis none
    rw [show K none = B from rfl,hBspace] at h
    exact h
  · intro i
    have h := disjointFamilyComplex_restrict K hdis (some i)
    rw [hchild i] at h
    exact h
  · intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    cases i with
    | none => exact Or.inl hi
    | some i => exact Or.inr ⟨i,hi⟩

end RitzPk.PacketPacking
