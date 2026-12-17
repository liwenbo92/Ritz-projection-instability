import RitzMain.Geometry.MiddleArrangementCover
import RitzMain.Geometry.PrescribedSubcomplex

/-!
The actual inner trace of the constructed supporting-hyperplane middle layer.

The inner body is the all-lower-side cell of the full arrangement. Its actual
exposed intersections with the retained exterior cells prove restriction
coverage. A false sign in each exterior cell then places every trace simplex
on one scaled original proper supporting face. No trace or incidence oracle
is an input, and no ambient full-dimensional simplex basis is required.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def middleArrangementSignCell (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ)
    (σ : PolytopeSupportIndex V → Bool) : Set E :=
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  hyperplaneSignCell (convexHull ℝ (W : Set E)) (polytopeSupportFunctional V h0) (fun _ => t) σ

def middleFullArrangementCells (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ) : Set (Set E) :=
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  finiteHyperplaneArrangement (convexHull ℝ (W : Set E))
    (polytopeSupportFunctional V h0) (fun _ => t)

/-- The actual inner polytope is a cell of the full arrangement, though it
is not one of the exterior sign patterns retained in the middle family. -/
theorem middle_all_true_cell_eq_inner_body (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    (hAQ : t • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E)) :
    middleArrangementSignCell W V h0 t (fun _ => true) = t • convexHull ℝ (V : Set E) := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  ext x
  rw [middleArrangementSignCell, mem_hyperplaneSignCell]
  change (x ∈ convexHull ℝ (W : Set E) ∧
    ∀ G : PolytopeSupportIndex V, polytopeSupportFunctional V h0 G x ≤ t) ↔
      x ∈ t • convexHull ℝ (V : Set E)
  constructor
  · exact fun hx => (mem_smul_convexHull_iff_supportFunctional_le V h0 ht x).mpr hx.2
  · exact fun hx => ⟨hAQ hx, (mem_smul_convexHull_iff_supportFunctional_le V h0 ht x).mp hx⟩

theorem middle_inner_body_mem_fullArrangement (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    (hAQ : t • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E)) :
    t • convexHull ℝ (V : Set E) ∈ middleFullArrangementCells W V h0 t := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  refine ⟨⟨0, 0, interior_subset h0, by simp⟩, (fun _ => true), ?_⟩
  exact middle_all_true_cell_eq_inner_body W V h0 ht hAQ

theorem middleArrangementCells_subset_fullArrangement (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ) :
    middleArrangementCells W V h0 t ⊆ middleFullArrangementCells W V h0 t := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exact exteriorSignArrangement_subset _ _ _

theorem middleFullArrangementCells_convex_compact (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ) {F : Set E}
    (hF : F ∈ middleFullArrangementCells W V h0 t) : Convex ℝ F ∧ IsCompact F := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exact finiteHyperplaneArrangement_convex_compact ⟨W, rfl⟩
    (polytopeSupportFunctional V h0) (fun _ => t) hF

theorem middleFullArrangementCells_inter_isExposed (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ) {F H : Set E}
    (hF : F ∈ middleFullArrangementCells W V h0 t)
    (hH : H ∈ middleFullArrangementCells W V h0 t) :
    IsExposed ℝ F (F ∩ H) ∧ IsExposed ℝ H (F ∩ H) := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exact finiteHyperplaneArrangement_inter_isExposed _ _ _ hF hH

theorem middle_cell_inter_inner_isExposed (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    (hAQ : t • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E))
    {F : Set E} (hF : F ∈ middleArrangementCells W V h0 t) :
    IsExposed ℝ F (F ∩ t • convexHull ℝ (V : Set E)) ∧
      IsExposed ℝ (t • convexHull ℝ (V : Set E)) (F ∩ t • convexHull ℝ (V : Set E)) :=
  middleFullArrangementCells_inter_isExposed W V h0 t
    (middleArrangementCells_subset_fullArrangement W V h0 t hF)
    (middle_inner_body_mem_fullArrangement W V h0 ht hAQ)

theorem scaled_polytopeSupportFace_eq_level (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V)
    {t : ℝ} (ht : 0 < t) :
    t • G.val = {x ∈ t • convexHull ℝ (V : Set E) | polytopeSupportFunctional V h0 G x = t} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨y, G.property.2.2.subset hy, rfl⟩, ?_⟩
    simp only [map_smul, smul_eq_mul, polytopeSupportFunctional_eq_one_of_mem V h0 G hy, mul_one]
  · rintro ⟨⟨y, hy, rfl⟩, hlevel⟩
    refine ⟨y, ?_, rfl⟩
    rw [polytopeSupportFunctional_face_level V h0 G]
    refine ⟨hy, ?_⟩
    apply mul_left_cancel₀ ht.ne'
    simpa only [map_smul, smul_eq_mul, mul_one] using hlevel

/-- A retained exterior cell has a genuine upper-side index. On its
intersection with the inner body the corresponding support is exactly t. -/
theorem middle_cell_inner_inter_subset_original_face (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    {F : Set E} (hF : F ∈ middleArrangementCells W V h0 t) :
    ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      F ∩ t • convexHull ℝ (V : Set E) ⊆ t • G := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  obtain ⟨_hne, σ, ⟨G, hσG⟩, hσ⟩ := hF
  refine ⟨G.val, G.property, ?_⟩
  rintro x ⟨hxF, hxA⟩
  have hxsign := (mem_hyperplaneSignCell (convexHull ℝ (W : Set E))
    (polytopeSupportFunctional V h0) (fun _ => t) σ x).mp (hσ.symm ▸ hxF)
  have hge : t ≤ polytopeSupportFunctional V h0 G x := by
    simpa only [hσG, Bool.false_eq_true, if_false] using hxsign.2 G
  have hle := (mem_smul_convexHull_iff_supportFunctional_le V h0 ht x).mp hxA G
  rw [scaled_polytopeSupportFace_eq_level V h0 G ht]
  exact ⟨hxA, le_antisymm hle hge⟩

theorem middle_cell_inter_inner_subset_frontier (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    {F : Set E} (hF : F ∈ middleArrangementCells W V h0 t) :
    F ∩ t • convexHull ℝ (V : Set E) ⊆ frontier (t • convexHull ℝ (V : Set E)) := by
  rintro x ⟨hxF, hxA⟩
  have hxmiddle : x ∈ convexHull ℝ (W : Set E) \ interior (t • convexHull ℝ (V : Set E)) := by
    rw [← sUnion_middleArrangementCells W V h0 ht]
    exact ⟨F, hF, hxF⟩
  exact ⟨subset_closure hxA, hxmiddle.2⟩

/-- Literal restriction to the convex inner body, whose intersection with
the actual middle space is its boundary. -/
def middleInnerTrace (M : _root_.Geometry.SimplicialComplex ℝ E) (V : Finset E) (t : ℝ) :
    _root_.Geometry.SimplicialComplex ℝ E := restrictComplex M (t • convexHull ℝ (V : Set E))

theorem middleInnerTrace_space_inter (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    (hAQ : t • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E))
    (M : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : ∀ s ∈ M.faces, ∃ F ∈ middleArrangementCells W V h0 t, (s : Set E) ⊆ F) :
    (middleInnerTrace M V t).space = M.space ∩ t • convexHull ℝ (V : Set E) := by
  have hsubFull : ∀ s ∈ M.faces, ∃ F ∈ middleFullArrangementCells W V h0 t,
      (s : Set E) ⊆ F := by
    intro s hs
    obtain ⟨F, hF, hsF⟩ := hsub s hs
    exact ⟨F, middleArrangementCells_subset_fullArrangement W V h0 t hF, hsF⟩
  exact restrictComplex_space_of_cell_subordination M
    (fun _ hF => (middleFullArrangementCells_convex_compact W V h0 t hF).1)
    (fun _ hF _ hH => middleFullArrangementCells_inter_isExposed W V h0 t hF hH)
    hsubFull (middle_inner_body_mem_fullArrangement W V h0 ht hAQ)

theorem middleInnerTrace_space (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    (hAQ : t • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E))
    (M : _root_.Geometry.SimplicialComplex ℝ E)
    (hspace : M.space = convexHull ℝ (W : Set E) \ interior (t • convexHull ℝ (V : Set E)))
    (hsub : ∀ s ∈ M.faces, ∃ F ∈ middleArrangementCells W V h0 t, (s : Set E) ⊆ F) :
    (middleInnerTrace M V t).space = frontier (t • convexHull ℝ (V : Set E)) := by
  rw [middleInnerTrace_space_inter W V h0 ht hAQ M hsub, hspace]
  have hAclosed : IsClosed (t • convexHull ℝ (V : Set E)) := by
    rw [smul_convexHull_eq_iInter_supportFunctional_le V h0 ht]
    exact isClosed_iInter (fun G => isClosed_le (polytopeSupportFunctional V h0 G).continuous continuous_const)
  ext x
  constructor
  · rintro ⟨hxmiddle, hxA⟩
    exact ⟨subset_closure hxA, hxmiddle.2⟩
  · intro hx
    have hxA : x ∈ t • convexHull ℝ (V : Set E) := by
      simpa only [hAclosed.closure_eq] using hx.1
    exact ⟨⟨hAQ hxA, hx.2⟩, hxA⟩

theorem middleInnerTrace_finite_faces (M : _root_.Geometry.SimplicialComplex ℝ E)
    (V : Finset E) (t : ℝ) (hfinite : M.faces.Finite) : (middleInnerTrace M V t).faces.Finite :=
  restrictComplex_finite_faces M _ hfinite

theorem middleInnerTrace_faces_subordinate (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t)
    (M : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : ∀ s ∈ M.faces, ∃ F ∈ middleArrangementCells W V h0 t, (s : Set E) ⊆ F) :
    ∀ s ∈ (middleInnerTrace M V t).faces,
      ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)), (s : Set E) ⊆ t • G := by
  rintro s ⟨hsM, hsA⟩
  obtain ⟨F, hF, hsF⟩ := hsub s hsM
  obtain ⟨G, hG, hFG⟩ := middle_cell_inner_inter_subset_original_face W V h0 ht hF
  exact ⟨G, hG, fun x hx => hFG ⟨hsF hx, hsA hx⟩⟩

theorem middleInnerTrace_restrict (M : _root_.Geometry.SimplicialComplex ℝ E)
    (V : Finset E) (t : ℝ) {H : Set E} (hHA : H ⊆ t • convexHull ℝ (V : Set E)) :
    restrictComplex (middleInnerTrace M V t) H = restrictComplex M H :=
  restrictComplex_nested_of_subset M hHA

end
end RitzMain.Geometry.Collar
