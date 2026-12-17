import RitzMain.Geometry.FiniteHyperplaneArrangement
import RitzMain.Geometry.PolytopeSupportingHalfspaces
import RitzMain.Geometry.PolytopalTriangulationInduction

/-!
Actual exterior selection from the finite supporting-hyperplane arrangement.
Selecting at least one upper side covers exactly the outer body minus the
interior of the inner polytope. Face closure and the proved rank induction
then yield a genuine finite geometric triangulation of this middle region.
Joining its boundary traces to the two prescribed frustum buffers is separate.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def exteriorSignArrangement {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) : Set (Set E) :=
  {F | F.Nonempty ∧ ∃ σ : ι → Bool, (∃ i, σ i = false) ∧ hyperplaneSignCell P l c σ = F}

theorem exteriorSignArrangement_subset {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    exteriorSignArrangement P l c ⊆ finiteHyperplaneArrangement P l c := by
  rintro F ⟨hne, σ, _hout, hσ⟩
  exact ⟨hne, σ, hσ⟩

theorem finite_exteriorSignArrangement {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) : (exteriorSignArrangement P l c).Finite :=
  (finite_finiteHyperplaneArrangement P l c).subset (exteriorSignArrangement_subset P l c)

/-- Equality planes are retained on the outside, including all degenerate
cuts. With an empty index type both sides of this equality are empty. -/
theorem sUnion_exteriorSignArrangement {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    ⋃₀ exteriorSignArrangement P l c = P \ {x | ∀ i, l i x < c i} := by
  classical
  apply Subset.antisymm
  · rintro x ⟨F, ⟨_hne, σ, ⟨i, hi⟩, rfl⟩, hx⟩
    have hmem := (mem_hyperplaneSignCell P l c σ x).mp hx
    refine ⟨hmem.1, ?_⟩
    intro hstrict
    have hge : c i ≤ l i x := by simpa only [hi, Bool.false_eq_true, if_false] using hmem.2 i
    exact (not_lt_of_ge hge) (hstrict i)
  · rintro x ⟨hxP, hxnot⟩
    have hxnot' : ¬ ∀ i, l i x < c i := hxnot
    obtain ⟨i, hi⟩ := not_forall.mp hxnot'
    let σ : ι → Bool := fun j => if l j x < c j then true else false
    have hxcell : x ∈ hyperplaneSignCell P l c σ := by
      apply (mem_hyperplaneSignCell P l c σ x).mpr
      refine ⟨hxP, ?_⟩
      intro j
      by_cases hj : l j x < c j
      · simpa [σ, hj] using hj.le
      · simpa [σ, hj] using (le_of_not_gt hj)
    exact ⟨hyperplaneSignCell P l c σ,
      ⟨⟨x, hxcell⟩, σ, ⟨i, by simp [σ, hi]⟩, rfl⟩, hxcell⟩

def middleArrangementCells (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ) : Set (Set E) :=
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exteriorSignArrangement (convexHull ℝ (W : Set E)) (polytopeSupportFunctional V h0) (fun _ => t)

theorem finite_middleArrangementCells (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ) :
    (middleArrangementCells W V h0 t).Finite := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exact finite_exteriorSignArrangement _ _ _

theorem middleArrangementCells_nonempty (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ)
    {F : Set E} (hF : F ∈ middleArrangementCells W V h0 t) : F.Nonempty := hF.1

theorem middleArrangementCells_finite_vertex_hull (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ)
    {F : Set E} (hF : F ∈ middleArrangementCells W V h0 t) :
    ∃ U : Finset E, convexHull ℝ (U : Set E) = F := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exact finiteHyperplaneArrangement_finite_vertex_hull ⟨W, rfl⟩
    (polytopeSupportFunctional V h0) (fun _ => t) (exteriorSignArrangement_subset _ _ _ hF)

theorem middleArrangementCells_convex_compact (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ)
    {F : Set E} (hF : F ∈ middleArrangementCells W V h0 t) : Convex ℝ F ∧ IsCompact F := by
  obtain ⟨U, hU⟩ := middleArrangementCells_finite_vertex_hull W V h0 t hF
  rw [← hU]
  exact ⟨convex_convexHull ℝ _, U.finite_toSet.isCompact_convexHull ℝ⟩

theorem middleArrangementCells_inter_isExposed (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (t : ℝ)
    {F G : Set E} (hF : F ∈ middleArrangementCells W V h0 t)
    (hG : G ∈ middleArrangementCells W V h0 t) :
    IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  exact finiteHyperplaneArrangement_inter_isExposed _ _ _
    (exteriorSignArrangement_subset _ _ _ hF) (exteriorSignArrangement_subset _ _ _ hG)

theorem sUnion_middleArrangementCells (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t) :
    ⋃₀ middleArrangementCells W V h0 t =
      convexHull ℝ (W : Set E) \ interior (t • convexHull ℝ (V : Set E)) := by
  classical
  letI : Fintype (PolytopeSupportIndex V) := Fintype.ofFinite _
  change ⋃₀ exteriorSignArrangement _ _ _ = _
  rw [sUnion_exteriorSignArrangement]
  ext x
  simp only [mem_sdiff, mem_setOf_eq,
    mem_interior_smul_convexHull_iff_supportFunctional_lt V h0 ht]

/-- The actual middle region has a finite nondegenerate geometric
triangulation. No prescribed buffer traces are asserted by this endpoint. -/
theorem exists_middle_arrangement_triangulation [FiniteDimensional ℝ E] (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = convexHull ℝ (W : Set E) \ interior (t • convexHull ℝ (V : Set E)) ∧
      L.faces.Finite ∧
      (∀ F ∈ middleArrangementCells W V h0 t, (restrictComplex L F).space = F) ∧
      (∀ s ∈ L.faces, ∃ F ∈ middleArrangementCells W V h0 t, (s : Set E) ⊆ F) := by
  classical
  let A := middleArrangementCells W V h0 t
  have hpoly : ∀ F ∈ A, ∃ U : Finset E, convexHull ℝ (U : Set E) = F :=
    fun _ hF => middleArrangementCells_finite_vertex_hull W V h0 t hF
  have hinter : ∀ F ∈ A, ∀ G ∈ A, IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) :=
    fun _ hF _ hG => middleArrangementCells_inter_isExposed W V h0 t hF hG
  obtain ⟨L, hspace, hfinite, _hempty, hcell, hsub⟩ :=
    exists_prescribed_polytopal_triangulation (polytopalFaceClosure A) ∅ (empty_subset _)
      (fun _ hF => hF.1) (fun _ hF => polytopalFaceClosure_finite_vertex_hull hpoly hF)
      (fun _ hF _ hG => polytopalFaceClosure_inter_isExposed hpoly hinter hF hG)
      (fun _ hF _ hFG hne => polytopalFaceClosure_closed_under_subfaces hpoly hF hFG hne)
      (fun _ hF => hF.elim) (⊥ : _root_.Geometry.SimplicialComplex ℝ E)
      (by simp only [_root_.Geometry.SimplicialComplex.space_bot, sUnion_empty])
      finite_empty (fun _ hs => hs.elim)
      (finite_polytopalFaceClosure (finite_middleArrangementCells W V h0 t) hpoly)
  refine ⟨L, hspace.trans ((sUnion_polytopalFaceClosure A).trans
    (sUnion_middleArrangementCells W V h0 ht)), hfinite, ?_, ?_⟩
  · intro F hF
    exact hcell F (original_mem_polytopalFaceClosure hF (middleArrangementCells_nonempty W V h0 t hF))
  · intro s hs
    obtain ⟨G, hG, hsG⟩ := hsub s hs
    obtain ⟨F, hFA, hGF⟩ := polytopalFaceClosure_subset_original hG
    exact ⟨F, hFA, hsG.trans hGF⟩

end
end RitzMain.Geometry.Collar
