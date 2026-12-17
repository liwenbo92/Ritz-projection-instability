import RitzPk.Completion.Core.FacetPathsTopology

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem selectedInteriorFacet_connected (hd : 2 ≤ d)
    (M : BoundaryFittedMesh D) (A : Finset (simplicialTopCells M.complex))
    (U : TopologicalSpace.Opens (E d)) (hconn : IsConnected (U : Set (E d)))
    (hcover : (U : Set (E d)) ⊆ selectedCellCarrier M A)
    (hinterior : ∀ s ∈ A, interior (simplicialTopCellHull M.complex s) ⊆
      (U : Set (E d))) :
    ∀ s t : {i : simplicialTopCells M.complex // i ∈ A},
      Relation.ReflTransGen
        (fun s t : {i : simplicialTopCells M.complex // i ∈ A} =>
          InteriorFacetAdjacentOn M U s.val t.val) s t := by
  refine selectedInteriorFacet_connected_of_punctured_preconnected hd M A U ?_
    hcover hinterior
  exact actualOpen_sdiff_facetPathSingularSet_preconnected M U hconn

/-- The original whole-frame statement retains its exact actual-open
hypothesis and conclusion. Its geometric producer is now shared. -/
theorem fullFacet_connected (hd : 2 ≤ d) (M : BoundaryFittedMesh D)
    (hconn : IsConnected (D : Set (E d))) :
    ∀ s t : simplicialTopCells M.complex,
      Relation.ReflTransGen (InteriorFacetAdjacent M) s t := by
  classical
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  have hcover : (D : Set (E d)) ⊆ selectedCellCarrier M Finset.univ := by
    simpa only [selectedCellCarrier, Finset.mem_univ, iUnion_true] using
      simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq
  intro s t
  have h := selectedInteriorFacet_connected hd M Finset.univ D hconn hcover
    (fun i _ => M.interior_fit i)
    ⟨s, Finset.mem_univ s⟩ ⟨t, Finset.mem_univ t⟩
  exact facetPath_map Subtype.val (fun h => h) h

/-- Connected interior of the literal selected cell union supplies the
full-facet chains used by tangential polynomial propagation. No reference
to the original open domain is substituted for this network interior. -/
theorem selectedFullFacet_connected (hd : 2 ≤ d)
    (M : BoundaryFittedMesh D) (A : Finset (simplicialTopCells M.complex))
    (hconn : IsConnected (interior (selectedCellCarrier M A))) :
    ∀ s t : {i : simplicialTopCells M.complex // i ∈ A},
      Relation.ReflTransGen
        (fun s t : {i : simplicialTopCells M.complex // i ∈ A} =>
          FullFacetAdjacent M s.val t.val) s t := by
  let U : TopologicalSpace.Opens (E d) :=
    ⟨interior (selectedCellCarrier M A), isOpen_interior⟩
  have hin (s : simplicialTopCells M.complex) (hs : s ∈ A) :
      interior (simplicialTopCellHull M.complex s) ⊆ (U : Set (E d)) := by
    apply interior_mono
    intro x hx
    exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, hx⟩⟩
  intro s t
  exact facetPath_map (A := ↥A) (B := ↥A)
    (r := fun s t => InteriorFacetAdjacentOn M U s.val t.val)
    (s := fun s t => FullFacetAdjacent M s.val t.val)
    id (fun h => interiorFacetAdjacentOn_fullFacet M U h)
    (selectedInteriorFacet_connected hd M A U hconn interior_subset hin s t)

/-- Values which agree across every true facet agree along the actual
facet chain. The codomain can be a complete polynomial space. -/
theorem eq_of_facetPath {I Y : Type*} {r : I → I → Prop}
    (f : I → Y) (hedge : ∀ i j, r i j → f i = f j)
    {i j : I} (h : Relation.ReflTransGen r i j) : f i = f j := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hedge _ _ hbc)

end RitzPk.Completion
