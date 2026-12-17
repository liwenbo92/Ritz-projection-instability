import RitzMain.Geometry.SimplicialComplexFromCells
import RitzMain.Geometry.SimplexFaceCut
import RitzMain.Geometry.FrustumFaceIncidence
import RitzMain.Geometry.ExposedComplexGluing
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
The actual full simplex complex and its unrefined original boundary.
Boundary faces are exactly nonempty proper finite subsets of the genuine
affine-basis vertices. Barycentric zero-coordinate support faces establish
exposure of every vertex face and exact frontier coverage. No centering,
prescribed exposure, nondegeneracy or boundary-coverage witness is an input.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

def fullSimplexComplex (b : AffineBasis (Fin (d + 1)) ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexFromCells (fun _ : Unit => basisCellVertices b)
    (fun _ => basisCellVertices_independent b) (fun _ _ => by simp only [inter_self])

theorem fullSimplexComplex_mem_faces (b : AffineBasis (Fin (d + 1)) ℝ E) (s : Finset E) :
    s ∈ (fullSimplexComplex b).faces ↔ s.Nonempty ∧ s ⊆ basisCellVertices b := by
  change (s.Nonempty ∧ ∃ _ : Unit, s ⊆ basisCellVertices b) ↔ _
  simp

theorem fullSimplexComplex_space (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (fullSimplexComplex b).space = convexHull ℝ (range b) := by
  rw [fullSimplexComplex, simplicialComplexFromCells_space]
  simp only [iUnion_const, coe_basisCellVertices]

theorem fullSimplexComplex_finite_faces (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (fullSimplexComplex b).faces.Finite := by
  apply (basisCellVertices b).powerset.finite_toSet.subset
  intro s hs
  exact Finset.mem_powerset.mpr ((fullSimplexComplex_mem_faces b s).mp hs).2

theorem fullSimplexComplex_cell_mem (b : AffineBasis (Fin (d + 1)) ℝ E) :
    basisCellVertices b ∈ (fullSimplexComplex b).faces :=
  (fullSimplexComplex_mem_faces b _).mpr ⟨basisCellVertices_nonempty b, Finset.Subset.refl _⟩

theorem fullSimplexComplex_independent (b : AffineBasis (Fin (d + 1)) ℝ E)
    {s : Finset E} (hs : s ∈ (fullSimplexComplex b).faces) :
    AffineIndependent ℝ ((↑) : s → E) := (fullSimplexComplex b).indep hs

/-- A barycentric zero-coordinate face is exposed by the negative linear
part of that actual affine coordinate; its affine constant is retained. -/
theorem simplex_coord_zero_isExposed (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    IsExposed ℝ (convexHull ℝ (range b)) {x ∈ convexHull ℝ (range b) | b.coord i x = 0} := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  let L : E →L[ℝ] ℝ := (b.coord i).linear.toContinuousLinearMap
  have hform (x : E) : b.coord i x = L x + b.coord i 0 := congrFun (b.coord i).decomp x
  have hbound : ∀ x ∈ convexHull ℝ (range b), (-L) x ≤ b.coord i 0 := by
    intro x hx
    have hcoords : ∀ j, 0 ≤ b.coord j x := by
      simpa only [b.convexHull_eq_nonneg_coord, mem_setOf_eq] using hx
    have hi := hcoords i
    rw [hform] at hi
    change -(L x) ≤ b.coord i 0
    linarith
  have hset : {x ∈ convexHull ℝ (range b) | (-L) x = b.coord i 0} =
      {x ∈ convexHull ℝ (range b) | b.coord i x = 0} := by
    ext x
    simp only [mem_setOf_eq, neg_apply]
    rw [hform x]
    constructor <;> rintro ⟨hx, heq⟩ <;> exact ⟨hx, by linarith⟩
  rw [← hset]
  exact isExposed_level_of_le _ (-L) _ hbound

/-- Every genuine vertex face is exposed, including the empty face and the
whole simplex. The finite intersection includes the body itself. -/
theorem simplex_vertex_face_isExposed (b : AffineBasis (Fin (d + 1)) ℝ E)
    (I : Set (Fin (d + 1))) :
    IsExposed ℝ (convexHull ℝ (range b)) (convexHull ℝ (b '' I)) := by
  let P := convexHull ℝ (range b)
  let Z : Fin (d + 1) → Set E := fun i => {x ∈ P | b.coord i x = 0}
  let T := Finset.univ.filter (fun i => i ∉ I)
  let F : Finset (Set E) := insert P (T.image Z)
  have hF : ∀ G ∈ F, IsExposed ℝ P G := by
    intro G hG
    rcases Finset.mem_insert.mp hG with hGP | hG
    · subst G
      exact IsExposed.refl P
    · obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hG
      exact simplex_coord_zero_isExposed b i
  have hset : ⋂₀ (F : Set (Set E)) = convexHull ℝ (b '' I) := by
    ext x
    rw [mem_vertex_face_iff]
    constructor
    · intro hx
      have hxP : x ∈ P := hx P (Finset.mem_insert_self P (T.image Z))
      refine ⟨hxP, ?_⟩
      intro i hi
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact (hx (Z i) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hiT, rfl⟩))).2
    · rintro ⟨hxP, hzero⟩
      intro G hG
      rcases Finset.mem_insert.mp hG with hGP | hG
      · subst G
        exact hxP
      · obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hG
        exact ⟨hxP, hzero i (Finset.mem_filter.mp hiT).2⟩
  rw [← hset]
  exact IsExposed.sInter (Finset.insert_nonempty P (T.image Z)) hF

theorem simplex_vertex_face_ne_whole (b : AffineBasis (Fin (d + 1)) ℝ E)
    (I : Set (Fin (d + 1))) (hI : I ≠ univ) :
    convexHull ℝ (b '' I) ≠ convexHull ℝ (range b) := by
  intro heq
  apply hI
  apply Subset.antisymm (subset_univ I)
  intro i _
  by_contra hi
  have hbi : b i ∈ convexHull ℝ (b '' I) := by
    rw [heq]
    exact subset_convexHull ℝ _ (mem_range_self i)
  have hz := coord_eq_zero_on_vertex_face b I hbi hi
  rw [b.coord_apply_eq] at hz
  norm_num at hz

theorem simplex_vertex_face_mem_properSupportingFaces
    (b : AffineBasis (Fin (d + 1)) ℝ E) (I : Set (Fin (d + 1)))
    (hne : I.Nonempty) (hI : I ≠ univ) :
    convexHull ℝ (b '' I) ∈ properSupportingFaces (convexHull ℝ (range b)) := by
  obtain ⟨i, hi⟩ := hne
  exact ⟨⟨b i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩,
    simplex_vertex_face_ne_whole b I hI, simplex_vertex_face_isExposed b I⟩

theorem simplex_finset_vertex_face_image (b : AffineBasis (Fin (d + 1)) ℝ E)
    (s : Finset E) (hs : s ⊆ basisCellVertices b) :
    b '' {i | b i ∈ s} = (s : Set E) := by
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    have hxV : x ∈ (basisCellVertices b : Set E) := hs hx
    rw [coe_basisCellVertices] at hxV
    obtain ⟨i, rfl⟩ := hxV
    exact ⟨i, hx, rfl⟩

theorem simplex_finset_vertex_face_isExposed (b : AffineBasis (Fin (d + 1)) ℝ E)
    (s : Finset E) (hs : s ⊆ basisCellVertices b) :
    IsExposed ℝ (convexHull ℝ (range b)) (convexHull ℝ (s : Set E)) := by
  rw [← simplex_finset_vertex_face_image b s hs]
  exact simplex_vertex_face_isExposed b _

/-- A nonempty proper finite subset of the actual vertices determines an
actual nonempty proper supporting face of the original simplex. -/
theorem simplex_finset_vertex_face_mem_properSupportingFaces
    (b : AffineBasis (Fin (d + 1)) ℝ E) (s : Finset E) (hne : s.Nonempty)
    (hs : s ⊆ basisCellVertices b) (hneq : s ≠ basisCellVertices b) :
    convexHull ℝ (s : Set E) ∈ properSupportingFaces (convexHull ℝ (range b)) := by
  let I : Set (Fin (d + 1)) := {i | b i ∈ s}
  have hI : I ≠ univ := by
    intro heq
    apply hneq
    apply Finset.Subset.antisymm hs
    intro x hxV
    have hxrange : x ∈ range b := by
      change x ∈ (basisCellVertices b : Set E) at hxV
      rwa [coe_basisCellVertices] at hxV
    obtain ⟨i, rfl⟩ := hxrange
    have hi : i ∈ I := by rw [heq]; trivial
    exact hi
  have hproper := simplex_vertex_face_ne_whole b I hI
  have himage : b '' I = (s : Set E) := simplex_finset_vertex_face_image b s hs
  rw [himage] at hproper
  exact ⟨convexHull_nonempty_iff.mpr hne, hproper, simplex_finset_vertex_face_isExposed b s hs⟩

theorem simplex_finset_vertex_face_subset_frontier (b : AffineBasis (Fin (d + 1)) ℝ E)
    (s : Finset E) (hs : s ⊆ basisCellVertices b) (hneq : s ≠ basisCellVertices b) :
    convexHull ℝ (s : Set E) ⊆ frontier (convexHull ℝ (range b)) := by
  obtain rfl | hne := s.eq_empty_or_nonempty
  · simp
  · have hG := simplex_finset_vertex_face_mem_properSupportingFaces b s hne hs hneq
    exact proper_exposed_subset_frontier hG.2.2 hG.2.1

def simplexBoundaryComplex (b : AffineBasis (Fin (d + 1)) ℝ E) :
    _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := {s | s.Nonempty ∧ s ⊆ basisCellVertices b ∧ s ≠ basisCellVertices b}
    isRelLowerSet_faces := ?_
    indep := fun hs => (fullSimplexComplex b).indep
      ((fullSimplexComplex_mem_faces b _).mpr ⟨hs.1, hs.2.1⟩)
    inter_subset_convexHull := fun hs ht => (fullSimplexComplex b).inter_subset_convexHull
      ((fullSimplexComplex_mem_faces b _).mpr ⟨hs.1, hs.2.1⟩)
      ((fullSimplexComplex_mem_faces b _).mpr ⟨ht.1, ht.2.1⟩) }
  rintro s ⟨hsne, hsV, hsneq⟩
  refine ⟨hsne, ?_⟩
  intro t hts htne
  refine ⟨htne, hts.trans hsV, ?_⟩
  intro htV
  apply hsneq
  apply Finset.Subset.antisymm hsV
  rw [← htV]
  exact hts

theorem simplexBoundaryComplex_mem_faces (b : AffineBasis (Fin (d + 1)) ℝ E) (s : Finset E) :
    s ∈ (simplexBoundaryComplex b).faces ↔
      s.Nonempty ∧ s ⊆ basisCellVertices b ∧ s ≠ basisCellVertices b := Iff.rfl

theorem simplexBoundaryComplex_mem_faces_iff_proper
    (b : AffineBasis (Fin (d + 1)) ℝ E) (s : Finset E) :
    s ∈ (simplexBoundaryComplex b).faces ↔ s.Nonempty ∧ s ⊂ basisCellVertices b := by
  rw [simplexBoundaryComplex_mem_faces, Finset.ssubset_iff_subset_ne]

theorem simplexBoundaryComplex_le_full (b : AffineBasis (Fin (d + 1)) ℝ E) :
    simplexBoundaryComplex b ≤ fullSimplexComplex b :=
  fun _ hs => (fullSimplexComplex_mem_faces b _).mpr ⟨hs.1, hs.2.1⟩

theorem simplexBoundaryComplex_finite_faces (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (simplexBoundaryComplex b).faces.Finite :=
  (fullSimplexComplex_finite_faces b).subset (simplexBoundaryComplex_le_full b)

theorem simplexBoundaryComplex_independent (b : AffineBasis (Fin (d + 1)) ℝ E)
    {s : Finset E} (hs : s ∈ (simplexBoundaryComplex b).faces) :
    AffineIndependent ℝ ((↑) : s → E) := (simplexBoundaryComplex b).indep hs

theorem simplexBoundaryComplex_faces_subordinate (b : AffineBasis (Fin (d + 1)) ℝ E)
    {s : Finset E} (hs : s ∈ (simplexBoundaryComplex b).faces) :
    ∃ G ∈ properSupportingFaces (convexHull ℝ (range b)), (s : Set E) ⊆ G :=
  ⟨convexHull ℝ (s : Set E),
    simplex_finset_vertex_face_mem_properSupportingFaces b s hs.1 hs.2.1 hs.2.2,
    subset_convexHull ℝ _⟩

/-- The actual original boundary, including its empty zero-dimensional
case, follows from nonnegative and strictly positive barycentric coordinates. -/
theorem simplexBoundaryComplex_space (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (simplexBoundaryComplex b).space = frontier (convexHull ℝ (range b)) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact simplex_finset_vertex_face_subset_frontier b s hs.2.1 hs.2.2 hxs
  · intro x hx
    have hclosed : IsClosed (convexHull ℝ (range b)) := by
      rw [← coe_basisCellVertices b]
      exact (basisCellVertices b).finite_toSet.isCompact_convexHull ℝ |>.isClosed
    have hxP : x ∈ convexHull ℝ (range b) := by
      simpa only [hclosed.closure_eq] using hx.1
    have hcoords : ∀ j, 0 ≤ b.coord j x := by
      simpa only [b.convexHull_eq_nonneg_coord, mem_setOf_eq] using hxP
    have hnot : ¬ ∀ i, 0 < b.coord i x := by
      intro hpos
      apply hx.2
      rw [b.interior_convexHull]
      exact hpos
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    have hzero : b.coord i x = 0 := le_antisymm (le_of_not_gt hi) (hcoords i)
    let I : Finset (Fin (d + 1)) := Finset.univ.erase i
    let s : Finset E := I.image b
    have hxs : x ∈ convexHull ℝ (s : Set E) := by
      change x ∈ convexHull ℝ ((I.image b : Finset E) : Set E)
      rw [Finset.coe_image]
      apply (mem_vertex_face_iff b (I : Set (Fin (d + 1))) x).mpr
      refine ⟨hxP, ?_⟩
      intro j hj
      have hji : j = i := by simpa [I] using hj
      subst j
      exact hzero
    have hsV : s ⊆ basisCellVertices b := by
      change I.image b ⊆ Finset.univ.image b
      exact Finset.image_subset_image (Finset.subset_univ I)
    have hsneq : s ≠ basisCellVertices b := by
      intro heq
      change I.image b = Finset.univ.image b at heq
      have hI : I = Finset.univ := Finset.image_injective b.ind.injective heq
      have hiI : i ∈ I := by rw [hI]; exact Finset.mem_univ i
      simp [I] at hiI
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s, ⟨convexHull_nonempty_iff.mp ⟨x, hxs⟩, hsV, hsneq⟩, hxs⟩

/-- On each genuine proper vertex face the unrefined boundary keeps the
full simplex complex's literal face restriction. -/
theorem simplexBoundaryComplex_restrict_vertex_face (b : AffineBasis (Fin (d + 1)) ℝ E)
    (I : Set (Fin (d + 1))) (hI : I ≠ univ) :
    restrictComplex (simplexBoundaryComplex b) (convexHull ℝ (b '' I)) =
      restrictComplex (fullSimplexComplex b) (convexHull ℝ (b '' I)) := by
  ext s
  constructor
  · rintro ⟨hs, hsF⟩
    exact ⟨simplexBoundaryComplex_le_full b hs, hsF⟩
  · rintro ⟨hs, hsF⟩
    obtain ⟨hsne, hsV⟩ := (fullSimplexComplex_mem_faces b s).mp hs
    refine ⟨⟨hsne, hsV, ?_⟩, hsF⟩
    intro heq
    have hV : (basisCellVertices b : Set E) ⊆ convexHull ℝ (b '' I) := by
      rw [← heq]
      exact hsF
    have hPF : convexHull ℝ (range b) ⊆ convexHull ℝ (b '' I) := by
      rw [← coe_basisCellVertices b]
      exact convexHull_min hV (convex_convexHull ℝ _)
    have hFP : convexHull ℝ (b '' I) ⊆ convexHull ℝ (range b) :=
      convexHull_mono (by rintro _ ⟨i, _hi, rfl⟩; exact mem_range_self i)
    exact simplex_vertex_face_ne_whole b I hI (Subset.antisymm hFP hPF)

theorem simplexBoundaryComplex_vertex_face_space (b : AffineBasis (Fin (d + 1)) ℝ E)
    (I : Set (Fin (d + 1))) (hI : I ≠ univ) :
    (restrictComplex (simplexBoundaryComplex b) (convexHull ℝ (b '' I))).space =
      convexHull ℝ (b '' I) := by
  rw [simplexBoundaryComplex_restrict_vertex_face b I hI,
    restrictComplex_space_of_isExposed (fullSimplexComplex b) (simplex_vertex_face_isExposed b I)
      (by rw [fullSimplexComplex_space])]
  rw [fullSimplexComplex_space]
  exact inter_eq_right.mpr (convexHull_mono
    (by rintro _ ⟨i, _hi, rfl⟩; exact mem_range_self i))

end
end RitzMain.Geometry.Collar
