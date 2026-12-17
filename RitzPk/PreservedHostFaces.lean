import RitzPk.Completion.Core.BackgroundInsertionGeometry
import RitzMain.Geometry.MacroSeedRetention

/-!
# The literal single-host property

Retain the entire finite collection of original exterior faces. Require an
actual subdivision, with the original top simplex absent from the result.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The outer trace is the entire boundary complex of the physical host.
Every other original face is retained as a literal set of vertices. -/
def SingleHost (M N : BoundaryFittedMesh D) (s : simplicialTopCells M.complex) : Prop :=
  s.val ∉ N.complex.faces ∧
  ∃ F : _root_.Geometry.SimplicialComplex ℝ (E d),
    F.faces.Finite ∧ F.space = simplicialTopCellHull M.complex s ∧
    restrictComplex F (frontier (simplicialTopCellHull M.complex s)) =
      simplexBoundaryComplex (physicalTopCellBasis M.complex s) ∧
    ∀ t, t ∈ N.complex.faces ↔ (t ∈ M.complex.faces ∧ t ≠ s.val) ∨ t ∈ F.faces

theorem SingleHost.old {M N : BoundaryFittedMesh D} {s : simplicialTopCells M.complex}
    (h : SingleHost M N s) (t : simplicialTopCells M.complex) (hne : t ≠ s) :
    ∃ t' : simplicialTopCells N.complex, t'.val = t.val ∧
      simplicialTopCellHull N.complex t' = simplicialTopCellHull M.complex t := by
  obtain ⟨_,_,_,_,_,hf⟩ := h
  have ht := (hf t.val).mpr (Or.inl ⟨t.property.1, fun e => hne (Subtype.ext e)⟩)
  exact ⟨⟨t.val, ht, t.property.2⟩, rfl, rfl⟩

theorem strict_submesh_removes_host (hd : 0 < d)
    (M N : BoundaryFittedMesh D) (s : simplicialTopCells M.complex)
    {U : TopologicalSpace.Opens (E d)} (P : BoundaryFittedMesh U)
    (hp : P.complex ≤ N.complex) (hU : (U : Set (E d)).Nonempty)
    (hi : closure (U : Set (E d)) ⊆ interior (simplicialTopCellHull M.complex s)) :
    s.val ∉ N.complex.faces := by
  intro hs
  let b := physicalTopCellBasis M.complex s
  have hv : basisCellVertices b = s.val := by
    apply Finset.coe_injective
    rw [coe_basisCellVertices, range_physicalTopCellBasis]
  have hb : basisCellVertices b ∈ N.complex.faces := hv.symm ▸ hs
  obtain ⟨x,hx⟩ := hU
  obtain ⟨t,_⟩ := P.exists_top_cell_of_closure (subset_closure hx)
  obtain ⟨v,hv'⟩ := Finset.card_pos.mp (show 0 < t.val.card by rw [t.property.2]; omega)
  have ht : ({v} : Finset (E d)) ∈ N.complex.faces :=
    hp (P.complex.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hv')
      (Finset.singleton_nonempty _))
  have hne : ({v} : Finset (E d)) ≠ basisCellVertices b := by
    intro he
    have hcard := congrArg Finset.card (he.trans hv)
    rw [Finset.card_singleton, s.property.2] at hcard
    omega
  have hvc : v ∈ closure (U : Set (E d)) := by
    rw [← P.carrier_eq]
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t.val, t.property.1, subset_convexHull ℝ _ hv'⟩
  have hvi : v ∈ interior (convexHull ℝ (range b)) := by
    rw [range_physicalTopCellBasis]
    exact hi hvc
  have hf := macro_old_face_inter_subset_frontier N.complex b hb ht hne
    (show v ∈ _ from ⟨subset_convexHull ℝ _ (by simp), interior_subset hvi⟩)
  exact hf.2 hvi

end RitzPk.Completion
