import RitzMain.Geometry.SimplexFillingPurity

/-!
Purity of a finite actual simplicial complex whose space is contained in
the closure of its ordinary interior. A facet centroid avoids every other
face hull. Finiteness gives an open neighborhood disjoint from those hulls;
interior density then forces an ambient open set inside that facet.

The density premise is derived for the closure of every open set, without
requiring that open set to equal the interior of its closure. It is also
derived for every convex body with nonempty interior. No purity, full-face
cover, shape estimate, or geometric compatibility is supplied as an oracle.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interior density and the actual finite common-face geometry suffice
to give every maximal face nonempty ambient interior. -/
theorem finite_complex_facet_has_interior_of_dense_space
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space))
    {s : Finset E} (hs : s ∈ R.facets) :
    (interior (convexHull ℝ (s : Set E))).Nonempty := by
  let B : Set E := ⋃ t ∈ R.faces \ {s}, convexHull ℝ (t : Set E)
  have hothers : (R.faces \ {s}).Finite := hfinite.sdiff
  have hBclosed : IsClosed B := hothers.isClosed_biUnion
    (fun t _ => (t.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have hxs : s.centroid ℝ id ∈ convexHull ℝ (s : Set E) :=
    s.centroid_mem_convexHull (R.nonempty_of_mem_faces hs.1)
  have hxU : s.centroid ℝ id ∈ Bᶜ := by
    intro hxB
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxB
    have hst := face_centroid_mem_other_face_implies_subset R hs.1 ht.1 hxt
    have heq : s = t := hs.2 ht.1 hst
    have htneq : t ≠ s := by simpa only [mem_singleton_iff] using ht.2
    exact htneq heq.symm
  have hxR : s.centroid ℝ id ∈ R.space := R.convexHull_subset_space hs.1 hxs
  have hnonempty : (Bᶜ ∩ interior R.space).Nonempty :=
    (mem_closure_iff.mp (hDense hxR)) Bᶜ hBclosed.isOpen_compl hxU
  have hsub : Bᶜ ∩ interior R.space ⊆ convexHull ℝ (s : Set E) := by
    rintro y ⟨hyB, hyInterior⟩
    have hyR : y ∈ R.space := interior_subset hyInterior
    obtain ⟨t, ht, hyt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hyR
    by_cases heq : t = s
    · simpa only [heq] using hyt
    · exact False.elim (hyB (mem_iUnion₂.mpr
        ⟨t, ⟨ht, by simpa only [mem_singleton_iff]⟩, hyt⟩))
  exact hnonempty.mono (interior_maximal hsub
    (hBclosed.isOpen_compl.inter isOpen_interior))

theorem finite_complex_facet_card_of_dense_space [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space))
    {s : Finset E} (hs : s ∈ R.facets) : s.card = Module.finrank ℝ E + 1 := by
  have htop : affineSpan ℝ (range ((↑) : s → E)) = ⊤ := by
    simpa using affineSpan_eq_top_of_nonempty_interior
      (finite_complex_facet_has_interior_of_dense_space R hfinite hDense hs)
  have hcard : Fintype.card s = Module.finrank ℝ E + 1 :=
    (R.indep hs.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop
  simpa only [Fintype.card_coe] using hcard

theorem finite_complex_exists_containing_full_facet_of_dense_space [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space))
    {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.facets, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  obtain ⟨t, ht, hst⟩ := finite_complex_exists_containing_facet R hfinite hs
  exact ⟨t, ht, hst, finite_complex_facet_card_of_dense_space R hfinite hDense ht⟩

theorem finite_complex_face_contained_full_face_of_dense_space [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space))
    {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  obtain ⟨t, ht, hst, hcard⟩ :=
    finite_complex_exists_containing_full_facet_of_dense_space R hfinite hDense hs
  exact ⟨t, ht.1, hst, hcard⟩

/-- Actual full-cardinality faces cover the whole complex space. -/
theorem finite_complex_space_eq_union_full_faces_of_dense_space [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space)) :
    R.space = ⋃ t ∈ {t ∈ R.faces | t.card = Module.finrank ℝ E + 1},
      convexHull ℝ (t : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hst, hcard⟩ :=
      finite_complex_face_contained_full_face_of_dense_space R hfinite hDense hs
    exact mem_iUnion₂.mpr ⟨t, ⟨ht, hcard⟩, convexHull_mono hst hxs⟩
  · intro x hx
    obtain ⟨t, ⟨ht, _hcard⟩, hxt⟩ := mem_iUnion₂.mp hx
    exact R.convexHull_subset_space ht hxt

/-- A full ambient basis determines the dimension but imposes no simplex
restriction on the body filled by the complex. -/
theorem finite_complex_facet_card_of_dense_space_basis {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space))
    {s : Finset E} (hs : s ∈ R.facets) : s.card = d + 1 := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  have hbcard : d + 1 = Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_fin] using b.card_eq_finrank_add_one
  exact (finite_complex_facet_card_of_dense_space R hfinite hDense hs).trans hbcard.symm

theorem finite_complex_face_contained_full_face_of_dense_space_basis {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hDense : R.space ⊆ closure (interior R.space))
    {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.faces, s ⊆ t ∧ t.card = d + 1 := by
  obtain ⟨t, ht, hst⟩ := finite_complex_exists_containing_facet R hfinite hs
  exact ⟨t, ht.1, hst, finite_complex_facet_card_of_dense_space_basis b R hfinite hDense ht⟩

/-- Every open set is contained in the interior of its closure. Closing
that inclusion gives the density needed for its actual complex filling. -/
theorem complex_space_subset_closure_interior_of_open_closure
    (R : _root_.Geometry.SimplicialComplex ℝ E) (U : Set E) (hU : IsOpen U)
    (hspace : R.space = closure U) : R.space ⊆ closure (interior R.space) := by
  rw [hspace]
  exact closure_mono (interior_maximal subset_closure hU)

theorem finite_complex_facet_card_of_open_closure [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (U : Set E) (hU : IsOpen U) (hspace : R.space = closure U)
    {s : Finset E} (hs : s ∈ R.facets) : s.card = Module.finrank ℝ E + 1 :=
  finite_complex_facet_card_of_dense_space R hfinite
    (complex_space_subset_closure_interior_of_open_closure R U hU hspace) hs

theorem finite_complex_face_contained_full_face_of_open_closure [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (U : Set E) (hU : IsOpen U) (hspace : R.space = closure U)
    {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 :=
  finite_complex_face_contained_full_face_of_dense_space R hfinite
    (complex_space_subset_closure_interior_of_open_closure R U hU hspace) hs

theorem finite_complex_space_eq_union_full_faces_of_open_closure [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (U : Set E) (hU : IsOpen U) (hspace : R.space = closure U) :
    R.space = ⋃ t ∈ {t ∈ R.faces | t.card = Module.finrank ℝ E + 1},
      convexHull ℝ (t : Set E) :=
  finite_complex_space_eq_union_full_faces_of_dense_space R hfinite
    (complex_space_subset_closure_interior_of_open_closure R U hU hspace)

theorem complex_space_subset_closure_interior_of_convex_body
    (R : _root_.Geometry.SimplicialComplex ℝ E) (P : Set E) (hP : Convex ℝ P)
    (hinterior : (interior P).Nonempty) (hspace : R.space = P) :
    R.space ⊆ closure (interior R.space) := by
  rw [hspace, hP.closure_interior_eq_closure_of_nonempty_interior hinterior]
  exact subset_closure

theorem finite_complex_facet_card_of_convex_body [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (P : Set E) (hP : Convex ℝ P) (hinterior : (interior P).Nonempty) (hspace : R.space = P)
    {s : Finset E} (hs : s ∈ R.facets) : s.card = Module.finrank ℝ E + 1 :=
  finite_complex_facet_card_of_dense_space R hfinite
    (complex_space_subset_closure_interior_of_convex_body R P hP hinterior hspace) hs

theorem finite_complex_face_contained_full_face_of_convex_body [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (P : Set E) (hP : Convex ℝ P) (hinterior : (interior P).Nonempty) (hspace : R.space = P)
    {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 :=
  finite_complex_face_contained_full_face_of_dense_space R hfinite
    (complex_space_subset_closure_interior_of_convex_body R P hP hinterior hspace) hs

theorem finite_complex_space_eq_union_full_faces_of_convex_body [FiniteDimensional ℝ E]
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (P : Set E) (hP : Convex ℝ P) (hinterior : (interior P).Nonempty) (hspace : R.space = P) :
    R.space = ⋃ t ∈ {t ∈ R.faces | t.card = Module.finrank ℝ E + 1},
      convexHull ℝ (t : Set E) :=
  finite_complex_space_eq_union_full_faces_of_dense_space R hfinite
    (complex_space_subset_closure_interior_of_convex_body R P hP hinterior hspace)

end
end RitzMain.Geometry.Collar
