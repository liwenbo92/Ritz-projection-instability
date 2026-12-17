import RitzMain.Realization.BoundaryFittedMeshMetrics

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def InteriorFacetAdjacent (M : BoundaryFittedMesh D)
    (s t : simplicialTopCells M.complex) : Prop :=
  s ≠ t ∧ ∃ f : Finset (E d), f ∈ M.complex.faces ∧ f.card = d ∧
    f ⊆ s.val ∧ f ⊆ t.val ∧ ∃ x : E d, ∃ r : ℝ, 0 < r ∧
    x ∈ convexHull ℝ (f : Set (E d)) ∧ ball x r ⊆ (D : Set (E d)) ∧
    ball x r ⊆ simplicialTopCellHull M.complex s ∪ simplicialTopCellHull M.complex t

/-- The patch is inside the explicitly named open set. This allows one
physical complex to serve several connected selected material regions. -/
def InteriorFacetAdjacentOn (M : BoundaryFittedMesh D)
    (U : TopologicalSpace.Opens (E d))
    (s t : simplicialTopCells M.complex) : Prop :=
  s ≠ t ∧ ∃ f : Finset (E d), f ∈ M.complex.faces ∧ f.card = d ∧
    f ⊆ s.val ∧ f ⊆ t.val ∧ ∃ x : E d, ∃ r : ℝ, 0 < r ∧
    x ∈ convexHull ℝ (f : Set (E d)) ∧ ball x r ⊆ (U : Set (E d)) ∧
    ball x r ⊆ simplicialTopCellHull M.complex s ∪ simplicialTopCellHull M.complex t

/-- Only the full common physical facet is retained in this relation.
It suffices for polynomial uniqueness when a separate full-projection
fact is available, but not for distributional flux transmission. -/
def FullFacetAdjacent (M : BoundaryFittedMesh D)
    (s t : simplicialTopCells M.complex) : Prop :=
  ∃ f : Finset (E d), f ∈ M.complex.faces ∧ f.card = d ∧
    convexHull ℝ (f : Set (E d)) ⊆
      simplicialTopCellHull M.complex s ∩ simplicialTopCellHull M.complex t

def selectedCellCarrier (M : BoundaryFittedMesh D)
    (A : Finset (simplicialTopCells M.complex)) : Set (E d) :=
  ⋃ s ∈ A, simplicialTopCellHull M.complex s

theorem interiorFacetAdjacentOn_fullFacet (M : BoundaryFittedMesh D)
    (U : TopologicalSpace.Opens (E d))
    {s t : simplicialTopCells M.complex} (h : InteriorFacetAdjacentOn M U s t) :
    FullFacetAdjacent M s t := by
  obtain ⟨hne, f, hf, hcard, hfs, hft, hpatch⟩ := h
  refine ⟨f, hf, hcard, ?_⟩
  exact subset_inter
    (convexHull_mono (show (f : Set (E d)) ⊆ (s.val : Set (E d)) from fun _ h => hfs h))
    (convexHull_mono (show (f : Set (E d)) ⊆ (t.val : Set (E d)) from fun _ h => hft h))

/-- Map a genuine facet chain without replacing it by a vertex incidence
chain. This elementary relation lemma is also used for selected networks. -/
theorem facetPath_map {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (hf : ∀ {a b}, r a b → s (f a) (f b))
    {a b : A} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s (f a) (f b) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .tail ih (hf hbc)

end RitzPk.Completion
