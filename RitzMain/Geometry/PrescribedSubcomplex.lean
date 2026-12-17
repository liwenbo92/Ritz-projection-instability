import RitzMain.Geometry.ExposedComplexGluing
import RitzMain.Geometry.RelativeSupportingFaces

/-!
Exact preservation of an actual prescribed simplicial subcomplex.

The cell hypotheses are convexity and literal common exposed faces. A simplex
is subordinate to a cell by its actual vertices; restriction coverage follows
by cutting that simplex with the common exposed face and taking the resulting
nonempty vertex subface. No local triangulation or restriction oracle is an
input. Downward closure of a selected cell family then places every contact
with an unselected cell on that cell's intrinsic frontier.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restrictComplex_space_subset_inter
    (K : _root_.Geometry.SimplicialComplex ℝ E) {P : Set E} (hP : Convex ℝ P) :
    (restrictComplex K P).space ⊆ K.space ∩ P := by
  intro x hx
  obtain ⟨s, ⟨hs, hsP⟩, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact ⟨_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩,
    convexHull_min hsP hP hxs⟩

/-- Subordination to original cells and their actual exposed intersections
make literal restriction cover precisely the intersection of the spaces. -/
theorem restrictComplex_space_of_cell_subordination
    (K : _root_.Geometry.SimplicialComplex ℝ E) {C : Set (Set E)}
    (hconv : ∀ Q ∈ C, Convex ℝ Q)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hsub : ∀ s ∈ K.faces, ∃ Q ∈ C, (s : Set E) ⊆ Q)
    {P : Set E} (hPC : P ∈ C) :
    (restrictComplex K P).space = K.space ∩ P := by
  classical
  apply Subset.antisymm (restrictComplex_space_subset_inter K (hconv P hPC))
  rintro x ⟨hxK, hxP⟩
  obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
  obtain ⟨Q, hQC, hsQ⟩ := hsub s hs
  have hsq : convexHull ℝ (s : Set E) ⊆ Q := convexHull_min hsQ (hconv Q hQC)
  have hQP : IsExposed ℝ Q (Q ∩ P) := (hinter Q hQC P hPC).1
  let t := s.filter (fun y => y ∈ P)
  have htcoe : (t : Set E) = (s : Set E) ∩ (Q ∩ P) := by
    ext y
    simp only [t, Finset.coe_filter, mem_setOf_eq, mem_inter_iff]
    exact ⟨fun hy => ⟨hy.1, hsQ hy.1, hy.2⟩,
      fun hy => ⟨hy.1, hy.2.2⟩⟩
  have hxt : x ∈ convexHull ℝ (t : Set E) := by
    rw [htcoe, ← convexHull_inter_isExposed hQP hsq]
    exact ⟨hxs, hsq hxs, hxP⟩
  have htne : t.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxt⟩
  have htK : t ∈ K.faces := K.down_closed hs (Finset.filter_subset _ _) htne
  exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
    ⟨t, ⟨htK, fun y hy => (Finset.mem_filter.mp hy).2⟩, hxt⟩

/-- A selected cell family is closed under actual nonempty exposed subfaces.
Its union can meet an unselected original cell only on the latter's intrinsic
frontier. Properness is proved from this downward closure, not assumed. -/
theorem unselected_cell_inter_prescribed_union_subset_intrinsicFrontier
    {C D : Set (Set E)}
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hDC : D ⊆ C)
    (hclosed : ∀ Q ∈ D, ∀ F : Set E, F.Nonempty → IsExposed ℝ Q F → F ∈ D)
    {P : Set E} (hPC : P ∈ C) (hPD : P ∉ D) :
    P ∩ ⋃₀ D ⊆ intrinsicFrontier ℝ P := by
  rintro x ⟨hxP, Q, hQD, hxQ⟩
  obtain ⟨hPQ, hQP⟩ := hinter P hPC Q (hDC hQD)
  have hproper : P ∩ Q ≠ P := by
    intro heq
    have hmeetD : P ∩ Q ∈ D := hclosed Q hQD (P ∩ Q) ⟨x, hxP, hxQ⟩ hQP
    exact hPD (heq ▸ hmeetD)
  exact proper_exposed_subset_intrinsicFrontier hPQ hproper ⟨hxP, hxQ⟩

/-- Every selected cell is already fully covered by the literal restriction
of the given global prescribed complex. -/
theorem prescribed_cell_restrict_space
    (K : _root_.Geometry.SimplicialComplex ℝ E) {C D : Set (Set E)}
    (hconv : ∀ Q ∈ C, Convex ℝ Q)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hDC : D ⊆ C) (hspace : K.space = ⋃₀ D)
    (hsub : ∀ s ∈ K.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)
    {P : Set E} (hPD : P ∈ D) : (restrictComplex K P).space = P := by
  have hsubC : ∀ s ∈ K.faces, ∃ Q ∈ C, (s : Set E) ⊆ Q := by
    intro s hs
    obtain ⟨Q, hQD, hsQ⟩ := hsub s hs
    exact ⟨Q, hDC hQD, hsQ⟩
  rw [restrictComplex_space_of_cell_subordination K hconv hinter hsubC (hDC hPD), hspace]
  apply Subset.antisymm inter_subset_right
  intro x hxP
  exact ⟨⟨P, hPD, hxP⟩, hxP⟩

theorem prescribed_cell_restrict_space_finite
    (K : _root_.Geometry.SimplicialComplex ℝ E) {C D : Set (Set E)}
    (hconv : ∀ Q ∈ C, Convex ℝ Q)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hDC : D ⊆ C) (hspace : K.space = ⋃₀ D) (hfinite : K.faces.Finite)
    (hsub : ∀ s ∈ K.faces, ∃ Q ∈ D, (s : Set E) ⊆ Q)
    {P : Set E} (hPD : P ∈ D) :
    (restrictComplex K P).space = P ∧ (restrictComplex K P).faces.Finite :=
  ⟨prescribed_cell_restrict_space K hconv hinter hDC hspace hsub hPD,
    restrictComplex_finite_faces K P hfinite⟩

theorem restrictComplex_nested_of_subset
    (K : _root_.Geometry.SimplicialComplex ℝ E) {P F : Set E} (hFP : F ⊆ P) :
    restrictComplex (restrictComplex K P) F = restrictComplex K F := by
  rw [restrictComplex_inter, inter_eq_right.mpr hFP]

theorem restrictComplex_eq_self_of_space_subset
    (K : _root_.Geometry.SimplicialComplex ℝ E) {P : Set E} (hKP : K.space ⊆ P) :
    restrictComplex K P = K := by
  ext s
  constructor
  · exact fun hs => hs.1
  · intro hs
    exact ⟨hs, fun x hx => hKP
      (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs (subset_convexHull ℝ _ hx))⟩

end RitzMain.Geometry.Collar
