import RitzPk.ResolvedDomainLift
import RitzMain.Realization.AdmissibleRitzBackground

/-! Enumerate all true boundary facets in the cell numbering used by
`CellwiseLift`. Transfer comparison-stable unions of proper subfaces exactly. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.ResolvedDomain
open Set RitzMain.Analysis.Sobolev Completion.Geometry
open AffineExpressions Completion.HighDim.SourceRelative
open scoped Classical NNReal

variable {d m : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- The table refers to the original mesh and does not depend on a later
choice of homeomorphism or on chart extensions. The source column enumerates
every distinct boundary facet precisely once. -/
structure FacetTable (M : BoundaryFittedMesh D) where
  count : ℕ
  count_pos : 0 < count
  cell : Fin count → Fin (CellwiseLift.enumeration M).1
  face : Fin count → Finset (Fin (d+1))
  facet : ∀ i, (face i).card = d
  source : Fin count → Finset (E d)
  source_eq : ∀ i, faceAt M (cell i) (face i) = source i
  source_mem : ∀ i, source i ∈ M.complex.faces
  source_card : ∀ i, (source i).card = d
  source_frontier : ∀ i, convexHull ℝ (source i : Set (E d)) ⊆ frontier (D : Set (E d))
  source_injective : Function.Injective source
  source_all : ∀ s ∈ M.complex.faces, s.card = d →
    convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d)) → ∃ i, source i = s
  cover : (⋃ i, convexHull ℝ (source i : Set (E d))) = frontier (D : Set (E d))

/-- Choose the entire table in the source domain. Nonemptiness is needed
here because a boundary presentation explicitly requires a positive count. -/
theorem nonempty_facetTable (M : BoundaryFittedMesh D) (hd : 2 ≤ d)
    (hne : (D : Set (E d)).Nonempty)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d)))) :
    Nonempty (FacetTable M) := by
  let B := {s ∈ M.complex.faces | s.card = d ∧
    convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d))}
  have hfin : B.Finite := M.finite_faces.subset (fun _ h => h.1)
  letI : Fintype B := hfin.fintype
  let q := (Fintype.equivFin B).symm
  let src : Fin (Fintype.card B) → Finset (E d) := fun i => (q i).val
  have hsrc (i) : src i ∈ B := (q i).property
  have hAll (s : Finset (E d)) (hs : s ∈ B) : ∃ i, src i = s := by
    obtain ⟨i,hi⟩ := q.surjective ⟨s,hs⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hB : Nonempty (↥B) := by
    have hb := CellwiseLift.bounded_image (Ω := D) M (Homeomorph.refl _) (by simp)
    obtain ⟨x,hx⟩ := bounded_open_frontier_nonempty (by omega) D hb hne
    obtain ⟨s,hs,hcard,_,hfront⟩ := boundary_facet M hreg hx
    exact ⟨s,hs,hcard,hfront⟩
  choose c t hct using fun i => exists_faceAt M (hsrc i).1
  refine ⟨{
    count := Fintype.card B
    count_pos := Fintype.card_pos_iff.mpr hB
    cell := c
    face := t
    facet := fun i => by rw [← faceAt_card M (c i),hct]; exact (hsrc i).2.1
    source := src
    source_eq := hct
    source_mem := fun i => (hsrc i).1
    source_card := fun i => (hsrc i).2.1
    source_frontier := fun i => (hsrc i).2.2
    source_injective := fun _ _ h => q.injective (Subtype.ext h)
    source_all := fun s hs hc hf => hAll s ⟨hs,hc,hf⟩
    cover := ?_ }⟩
  refine Subset.antisymm (iUnion_subset (fun i => (hsrc i).2.2)) ?_
  intro x hx
  obtain ⟨s,hs,hcard,hxs,hfront⟩ := boundary_facet M hreg hx
  obtain ⟨i,hi⟩ := hAll s ⟨hs,hcard,hfront⟩
  exact mem_iUnion.mpr ⟨i,by rwa [hi]⟩

namespace FacetTable
variable {M : BoundaryFittedMesh D} (T : FacetTable M)

/-- The restriction to proper faces is justified by excluding whole
boundary facets in the selected stratum. The statement does not impose
that condition on the other boundary points. -/
theorem source_original {tests : Finset (Form (E d) × Form (E d))}
    (hu : ∀ s ∈ M.complex.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (E d))) q)
    {S : Set (E d)} (hS : ∀ x ∈ S, ∀ y, PreservesComparisons tests x y → y ∈ S)
    (hsub : S ⊆ frontier (D : Set (E d)))
    (hproper : ∀ i, ¬ convexHull ℝ (T.source i : Set (E d)) ⊆ S) :
    ∃ A : Finset (Fin T.count × Finset (Fin (d+1))),
      (∀ a ∈ A, a.2 ⊂ T.face a.1) ∧
      S = ⋃ a ∈ A, convexHull ℝ (faceAt M (T.cell a.1) a.2 : Set (E d)) := by
  let A := Finset.univ.filter (fun a : Fin T.count × Finset (Fin (d+1)) =>
    a.2 ⊂ T.face a.1 ∧ convexHull ℝ (faceAt M (T.cell a.1) a.2 : Set (E d)) ⊆ S)
  refine ⟨A,fun a ha => (Finset.mem_filter.mp ha).2.1,Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hcov := hsub hx
    rw [← T.cover] at hcov
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hcov
    obtain ⟨u,_,hui,hxu,hUS⟩ :=
      (show ResolvedDomain D tests from ⟨M,hu⟩).subface (T.source i) (T.source_mem i) hS hx hxi
    have hstrict : u ⊂ T.source i := Finset.ssubset_iff_subset_ne.mpr
      ⟨hui,fun he => hproper i (by rwa [← he])⟩
    obtain ⟨v,hv,hvu⟩ := faceAt_subface M (T.source_eq i) u hstrict
    refine mem_iUnion₂.mpr ⟨(i,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,?_⟩,?_⟩
    · exact (show convexHull ℝ (faceAt M (T.cell i) v : Set (E d)) ⊆ S by rwa [hvu])
    · exact (show x ∈ convexHull ℝ (faceAt M (T.cell i) v : Set (E d)) by rwa [hvu])
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp ha).2.2 hxa

section Lift

variable (hne : (D : Set (E d)).Nonempty)
    (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
    {K : ℝ≥0} (hK : LipschitzWith K F)
    (P : ∀ s : simplicialTopCells M.complex,
      CellwiseLift.Chart m F (simplicialTopCellHull M.complex s))

theorem referenceFace (i : Fin T.count) :
    (CellwiseLift.mesh M hne F hF hK P).referenceFace (T.cell i) (T.face i) =
      convexHull ℝ (T.source i : Set (E d)) := by
  rw [lift_referenceFace,T.source_eq]

theorem physicalFace (i : Fin T.count) :
    (CellwiseLift.mesh M hne F hF hK P).physicalFace (T.cell i) (T.face i) =
      F '' convexHull ℝ (T.source i : Set (E d)) := by
  rw [lift_physicalFace,T.referenceFace]

theorem physical_cover :
    (⋃ i, (CellwiseLift.mesh M hne F hF hK P).physicalFace (T.cell i) (T.face i)) =
      frontier (Ω : Set (E d)) := by
  simp_rw [T.physicalFace hne F hF hK P]
  rw [← image_iUnion,T.cover,F.image_frontier,hF]

/-- Every actual proper subface of a table facet is represented by a proper
subface in the same cell numbering. -/
theorem reference_subface (i : Fin T.count) (u : Finset (E d)) (hu : u ⊂ T.source i) :
    ∃ v ⊂ T.face i, (CellwiseLift.mesh M hne F hF hK P).referenceFace (T.cell i) v =
      convexHull ℝ (u : Set (E d)) := by
  obtain ⟨v,hv,hvu⟩ := faceAt_subface M (T.source_eq i) u hu
  exact ⟨v,hv,by rw [lift_referenceFace,hvu]⟩

/-- In the other direction, the numbering preserves strict containment of
all vertex sets, including the empty set. -/
theorem subface_reference (i : Fin T.count) (v : Finset (Fin (d+1))) (hv : v ⊂ T.face i) :
    ∃ u ⊂ T.source i, (CellwiseLift.mesh M hne F hF hK P).referenceFace (T.cell i) v =
      convexHull ℝ (u : Set (E d)) := by
  refine ⟨faceAt M (T.cell i) v,?_,lift_referenceFace M hne F hF hK P _ _⟩
  rw [← T.source_eq]
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_mono _ hv.1,?_⟩
  intro he
  have hc := congrArg Finset.card he
  rw [faceAt_card,faceAt_card] at hc
  exact (Finset.card_lt_card hv).ne hc

/-- A comparison-stable proper stratum has exactly the same physical image
as the prescribed finite union of numbered proper faces. -/
theorem original {tests : Finset (Form (E d) × Form (E d))}
    (hu : ∀ s ∈ M.complex.faces, ∀ q ∈ tests,
      UniformComparison (convexHull ℝ (s : Set (E d))) q)
    {S : Set (E d)} (hS : ∀ x ∈ S, ∀ y, PreservesComparisons tests x y → y ∈ S)
    (hsub : S ⊆ frontier (D : Set (E d)))
    (hproper : ∀ i, ¬ convexHull ℝ (T.source i : Set (E d)) ⊆ S) :
    ∃ A : Finset (Fin T.count × Finset (Fin (d+1))),
      (∀ a ∈ A, a.2 ⊂ T.face a.1) ∧
      F '' S = ⋃ a ∈ A, (CellwiseLift.mesh M hne F hF hK P).physicalFace (T.cell a.1) a.2 := by
  obtain ⟨A,hA,hcov⟩ := T.source_original hu hS hsub hproper
  refine ⟨A,hA,?_⟩
  rw [hcov]
  simp_rw [lift_physicalFace M hne F hF hK P, lift_referenceFace M hne F hF hK P, image_iUnion]

end Lift
end FacetTable
end RitzPk.ResolvedDomain
