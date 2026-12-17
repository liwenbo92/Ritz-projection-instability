import RitzMain.Geometry.ConeHullGeometry
import RitzMain.Geometry.ConeAffineIndependence
import RitzMain.Geometry.SimplicialComplexFromCells
import RitzMain.Geometry.SupportingFaceCover

/-!
Actual compatible coning of a supplied boundary triangulation to an interior
apex at zero. The input is the prescribed geometric boundary complex, with
its original-face subordination. Cone independence, intersections, coverage,
finiteness and exact boundary preservation are proved outputs. Construction
of the entire frustum boundary triangulation remains a separate induction.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal subordination of the prescribed boundary simplices to original
nonempty proper exposed faces; it contains no cone conclusion. -/
def boundaryFacesSubordinate (P : Set E) (K : _root_.Geometry.SimplicialComplex ℝ E) : Prop :=
  ∀ s ∈ K.faces, ∃ G ∈ properSupportingFaces P, (s : Set E) ⊆ G

theorem subordinate_face_hull_subset_frontier {P : Set E}
    (hP : Convex ℝ P) {K : _root_.Geometry.SimplicialComplex ℝ E}
    (hsub : boundaryFacesSubordinate P K) {s : Finset E} (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set E) ⊆ frontier P := by
  obtain ⟨G, hG, hsG⟩ := hsub s hs
  exact (convexHull_min hsG (hG.2.2.convex hP)).trans
    (proper_exposed_subset_frontier hG.2.2 hG.2.1)

def coneCellVertices (K : _root_.Geometry.SimplicialComplex ℝ E) :
    Option {s : Finset E // s ∈ K.faces} → Finset E := by
  classical
  exact fun q => match q with
    | none => {0}
    | some s => insert 0 s.val

theorem coneCellVertices_independent {P : Set E} (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (q : Option {s : Finset E // s ∈ K.faces}) :
    AffineIndependent ℝ ((↑) : coneCellVertices K q → E) := by
  classical
  cases q with
  | none =>
    change AffineIndependent ℝ ((↑) : ({0} : Finset E) → E)
    exact affineIndependent_of_subsingleton ℝ _
  | some s =>
    obtain ⟨G, hG, hsG⟩ := hsub s.val s.property
    exact affineIndependent_insert_zero_of_subordinate_proper_exposed h0
      hG.2.2 hG.1 hG.2.1 (K.indep s.property) hsG

theorem apex_hull_inter_cone (S : Set E) :
    convexHull ℝ ({0} : Set E) ∩ convexHull ℝ (insert 0 S) =
      convexHull ℝ (({0} : Set E) ∩ insert 0 S) := by
  have h0 : (0 : E) ∈ convexHull ℝ (insert 0 S) := subset_convexHull ℝ _ (mem_insert 0 S)
  have hr : ({0} : Set E) ∩ insert 0 S = {0} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert 0 S))
  rw [hr, convexHull_singleton, inter_eq_left.mpr (singleton_subset_iff.mpr h0)]

theorem coneCellVertices_inter {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate P K)
    (q r : Option {s : Finset E // s ∈ K.faces}) :
    convexHull ℝ (coneCellVertices K q : Set E) ∩
        convexHull ℝ (coneCellVertices K r : Set E) =
      convexHull ℝ ((coneCellVertices K q : Set E) ∩ (coneCellVertices K r : Set E)) := by
  classical
  cases q with
  | none =>
    cases r with
    | none => simp [coneCellVertices]
    | some t => simpa only [coneCellVertices, Finset.coe_singleton, Finset.coe_insert] using
        apex_hull_inter_cone (t.val : Set E)
  | some s =>
    cases r with
    | none => simpa only [coneCellVertices, Finset.coe_singleton, Finset.coe_insert, inter_comm] using
        apex_hull_inter_cone (s.val : Set E)
    | some t =>
      have h := convexHull_insert_zero_inter hP h0
        (subordinate_face_hull_subset_frontier hP hsub s.property)
        (subordinate_face_hull_subset_frontier hP hsub t.property)
        (K.convexHull_inter_convexHull s.property t.property)
      have hi : insert (0 : E) ((s.val : Set E) ∩ (t.val : Set E)) =
          insert 0 (s.val : Set E) ∩ insert 0 (t.val : Set E) := by ext x; simp; tauto
      simpa only [coneCellVertices, Finset.coe_insert, hi] using h

def coneComplex {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  simplicialComplexFromCells (coneCellVertices K) (coneCellVertices_independent h0 K hsub)
    (coneCellVertices_inter hP h0 K hsub)

theorem coneComplex_mem_faces {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K) (s : Finset E) :
    s ∈ (coneComplex hP h0 K hsub).faces ↔
      s.Nonempty ∧ ∃ q : Option {s : Finset E // s ∈ K.faces}, s ⊆ coneCellVertices K q := Iff.rfl

theorem coneComplex_contains_base {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    {s : Finset E} (hs : s ∈ K.faces) : s ∈ (coneComplex hP h0 K hsub).faces := by
  classical
  exact ⟨K.nonempty_of_mem_faces hs, some ⟨s, hs⟩, Finset.subset_insert 0 s⟩

theorem coneComplex_apex_face {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K) :
    ({0} : Finset E) ∈ (coneComplex hP h0 K hsub).faces := by
  classical
  exact ⟨Finset.singleton_nonempty 0, none, Finset.Subset.refl _⟩

theorem coneComplex_finite_faces {P : Set E} (hP : Convex ℝ P) (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hfinite : K.faces.Finite) : (coneComplex hP h0 K hsub).faces.Finite := by
  classical
  apply simplicialComplexFromCells_finite_faces
  have hb : (({{0}} : Set (Finset E)) ∪ (fun s : Finset E => insert 0 s) '' K.faces).Finite :=
    (finite_singleton _).union (hfinite.image _)
  apply hb.subset
  rintro S ⟨q, rfl⟩
  cases q with
  | none => exact Or.inl rfl
  | some s => exact Or.inr ⟨s.val, s.property, rfl⟩

/-- Every original boundary simplex is retained literally, and no newly
added face is contained in the original boundary. -/
theorem coneComplex_boundary_faces_iff {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) (K : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate P K) (s : Finset E) :
    (s ∈ (coneComplex hP h0 K hsub).faces ∧ (s : Set E) ⊆ frontier P) ↔ s ∈ K.faces := by
  classical
  constructor
  · rintro ⟨hs, hsb⟩
    have hno : (0 : E) ∉ s := fun hz => (hsb hz).2 h0
    obtain ⟨hsne, q, hsq⟩ := hs
    cases q with
    | none =>
      obtain ⟨x, hx⟩ := hsne
      have hx0 : x = 0 := Finset.mem_singleton.mp (hsq hx)
      exact False.elim (hno (hx0 ▸ hx))
    | some t =>
      apply K.down_closed t.property _ hsne
      intro x hx
      rcases Finset.mem_insert.mp (hsq hx) with hx0 | hxt
      · exact False.elim (hno (hx0 ▸ hx))
      · exact hxt
  · intro hs
    exact ⟨coneComplex_contains_base hP h0 K hsub hs,
      (subset_convexHull ℝ _).trans (subordinate_face_hull_subset_frontier hP hsub hs)⟩

/-- Actual convex-body coverage is derived from the prescribed boundary
coverage and the gauge-normalized boundary representative. -/
theorem coneComplex_space_eq_body {P : Set E} (hP : Convex ℝ P)
    (hcompact : IsCompact P) (h0 : (0 : E) ∈ interior P)
    (K : _root_.Geometry.SimplicialComplex ℝ E) (hsub : boundaryFacesSubordinate P K)
    (hboundary : K.space = frontier P) : (coneComplex hP h0 K hsub).space = P := by
  classical
  apply Subset.antisymm
  · intro z hz
    obtain ⟨s, ⟨_, q, hsq⟩, hzs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hz
    have hzq := convexHull_mono hsq hzs
    cases q with
    | none =>
      have hz0 : z = 0 := by simpa only [coneCellVertices, Finset.coe_singleton,
        convexHull_singleton, mem_singleton_iff] using hzq
      exact hz0 ▸ interior_subset h0
    | some t =>
      simp only [coneCellVertices, Finset.coe_insert] at hzq
      apply convexHull_min _ hP hzq
      rintro x (rfl | hx)
      · exact interior_subset h0
      · have hxb := (subordinate_face_hull_subset_frontier hP hsub t.property)
          (subset_convexHull ℝ _ hx)
        simpa only [hcompact.isClosed.closure_eq] using hxb.1
  · intro z hz
    rcases body_radial_frontier_representation hP hcompact h0 hz with hz0 | ⟨r, hr, x, hx, hrx⟩
    · rw [hz0]
      exact _root_.Geometry.SimplicialComplex.subset_space
        (coneComplex_apex_face hP h0 K hsub) (Finset.mem_singleton_self 0)
    · have hxK : x ∈ K.space := hboundary.symm ▸ hx
      obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
      have hcell : insert (0 : E) s ∈ (coneComplex hP h0 K hsub).faces :=
        ⟨Finset.insert_nonempty _ _, some ⟨s, hs⟩, Finset.Subset.refl _⟩
      apply _root_.Geometry.SimplicialComplex.convexHull_subset_space hcell
      rw [Finset.coe_insert, ← hrx]
      exact smul_mem_convexHull_insert_zero hxs ⟨hr.1.le, hr.2⟩

end
end RitzMain.Geometry.Collar
