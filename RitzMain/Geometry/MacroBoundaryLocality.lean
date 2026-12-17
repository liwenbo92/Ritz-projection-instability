import RitzMain.Geometry.MacroSimplexReplacement
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
Literal preservation of every face whose closed hull contacts the boundary
of an open set. Replacement is confined to a full macro inside that open
set. Thus neither the removed macro nor any filling face can contact the
boundary, and all contacting old faces remain identical finite vertex sets.
The result covers contacts in every face dimension and transfers pointwise
boundary estimates with their original constants and physical diameters.
-/

set_option autoImplicit false
open Set Metric

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

theorem disjoint_frontier_of_subset_open {X : Type*} [TopologicalSpace X]
    {S U : Set X} (hU : IsOpen U) (hS : S ⊆ U) : Disjoint S (frontier U) := by
  apply Set.disjoint_left.mpr
  intro x hxS hxfront
  exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hU) hxfront (hS hxS)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Contact is defined using the full closed face hull, so vertex-only
and edge-only contacts are included. -/
def boundaryContactFaces (U : Set E) (K : _root_.Geometry.SimplicialComplex ℝ E) :
    Set (Finset E) :=
  {s | s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ frontier U).Nonempty}

theorem boundaryContactFaces_mem_iff (U : Set E)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (s : Finset E) :
    s ∈ boundaryContactFaces U K ↔
      s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ frontier U).Nonempty := Iff.rfl

theorem boundaryContactFaces_finite (U : Set E)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : K.faces.Finite) :
    (boundaryContactFaces U K).Finite := hfinite.subset (fun _ hs => hs.1)

section Replacement

variable (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces)
    (R : _root_.Geometry.SimplicialComplex ℝ E)
    (hRspace : R.space = convexHull ℝ (range b))
    (hRboundary : restrictComplex R (frontier (convexHull ℝ (range b))) = simplexBoundaryComplex b)
    {U : Set E} (hU : IsOpen U) (hmacroU : convexHull ℝ (range b) ⊆ U)

include hU hmacroU

/-- For an arbitrary contacting finite face, membership in the replaced
complex is exactly its original membership. -/
theorem replaceMacroComplex_mem_faces_iff_of_boundary_contact {s : Finset E}
    (hcontact : (convexHull ℝ (s : Set E) ∩ frontier U).Nonempty) :
    s ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces ↔ s ∈ K.faces := by
  have hdis := disjoint_frontier_of_subset_open hU hmacroU
  have hsneq : s ≠ basisCellVertices b := by
    intro heq
    obtain ⟨x, hxhull, hxfront⟩ := hcontact
    have hxmacro : x ∈ convexHull ℝ (range b) := by
      simpa only [heq, coe_basisCellVertices] using hxhull
    exact Set.disjoint_left.mp hdis hxmacro hxfront
  constructor
  · rintro (⟨hsK, _hsneq⟩ | hsR)
    · exact hsK
    · obtain ⟨x, hxhull, hxfront⟩ := hcontact
      have hxmacro : x ∈ convexHull ℝ (range b) :=
        replaceMacroComplex_filling_face_hull_subset b R hRspace hsR hxhull
      exact False.elim (Set.disjoint_left.mp hdis hxmacro hxfront)
  · exact fun hs => Or.inl ⟨hs, hsneq⟩

/-- Literal equality of contacting face sets, with no face-dimension
restriction or original noncontact assumption. -/
theorem replaceMacroComplex_boundaryContactFaces :
    boundaryContactFaces U (replaceMacroComplex K b hmacro R hRspace hRboundary) =
      boundaryContactFaces U K := by
  ext s
  change (s ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces ∧
      (convexHull ℝ (s : Set E) ∩ frontier U).Nonempty) ↔
    (s ∈ K.faces ∧ (convexHull ℝ (s : Set E) ∩ frontier U).Nonempty)
  constructor
  · rintro ⟨hs, hc⟩
    exact ⟨(replaceMacroComplex_mem_faces_iff_of_boundary_contact
      K b hmacro R hRspace hRboundary hU hmacroU hc).mp hs, hc⟩
  · rintro ⟨hs, hc⟩
    exact ⟨(replaceMacroComplex_mem_faces_iff_of_boundary_contact
      K b hmacro R hRspace hRboundary hU hmacroU hc).mpr hs, hc⟩

/-- Any pointwise predicate at boundary-contact points has exactly the
same validity on the old and replaced complexes. -/
theorem replaceMacroComplex_boundary_estimate_iff (P : Finset E → E → Prop) :
    (∀ s ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U, P s x) ↔
    (∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U, P s x) := by
  constructor
  · intro h s hs x hx
    exact h s ((replaceMacroComplex_mem_faces_iff_of_boundary_contact
      K b hmacro R hRspace hRboundary hU hmacroU ⟨x, hx⟩).mpr hs) x hx
  · intro h s hs x hx
    exact h s ((replaceMacroComplex_mem_faces_iff_of_boundary_contact
      K b hmacro R hRspace hRboundary hU hmacroU ⟨x, hx⟩).mp hs) x hx

/-- An estimate supplied only on the original contacting cells transfers
to every contacting point of every replacement face. -/
theorem replaceMacroComplex_boundary_estimate_transfer (P : Finset E → E → Prop)
    (hP : ∀ s ∈ boundaryContactFaces U K,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U, P s x) :
    ∀ s ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U, P s x := by
  intro s hs x hx
  have hsK := (replaceMacroComplex_mem_faces_iff_of_boundary_contact
    K b hmacro R hRspace hRboundary hU hmacroU ⟨x, hx⟩).mp hs
  exact hP s ⟨hsK, ⟨x, hx⟩⟩ x hx

/-- The true target boundary may differ from the computational boundary.
The original constant and actual Euclidean face diameter are unchanged. -/
theorem replaceMacroComplex_boundary_infDist_le_diam_sq (Ω : Set E) (C : ℝ)
    (hestimate : ∀ s ∈ boundaryContactFaces U K,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U,
        Metric.infDist x (frontier Ω) ≤ C * Metric.diam (convexHull ℝ (s : Set E)) ^ 2) :
    ∀ s ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces,
      ∀ x ∈ convexHull ℝ (s : Set E) ∩ frontier U,
        Metric.infDist x (frontier Ω) ≤ C * Metric.diam (convexHull ℝ (s : Set E)) ^ 2 :=
  replaceMacroComplex_boundary_estimate_transfer K b hmacro R hRspace hRboundary hU hmacroU
    (fun s x => Metric.infDist x (frontier Ω) ≤
      C * Metric.diam (convexHull ℝ (s : Set E)) ^ 2) hestimate

end Replacement

end
end RitzMain.Geometry.Collar
