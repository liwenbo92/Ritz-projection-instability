import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic

/-!
Geometric purity of a finite actual simplicial filling of a full simplex.
Positive centroid weights detect vertex containment through the checked
common-face intersection law. A facet centroid avoids all other face hulls;
finiteness and density of the body's interior force its hull to contain an
ambient open set. Thus every facet has the actual ambient full cardinality.
Purity or a full-dimensional covering family is not supplied as a premise.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A face centroid cannot lie in the hull of another face unless the
entire first vertex set belongs to the second. -/
theorem face_centroid_mem_other_face_implies_subset
    (R : _root_.Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ R.faces) (ht : t ∈ R.faces)
    (hxt : s.centroid ℝ id ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  have hsne := R.nonempty_of_mem_faces hs
  letI : Nonempty s := hsne.to_subtype
  have hxs : s.centroid ℝ id ∈ convexHull ℝ (s : Set E) :=
    s.centroid_mem_convexHull hsne
  have hxinter := R.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  let J : Set s := {j | (j : E) ∈ t}
  have himage : ((↑) : s → E) '' J = (s : Set E) ∩ (t : Set E) := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.property, hj⟩
    · rintro ⟨hxs', hxt'⟩
      exact ⟨⟨x, hxs'⟩, hxt', rfl⟩
  have hxspan : s.centroid ℝ id ∈ affineSpan ℝ (((↑) : s → E) '' J) := by
    rw [himage]
    exact convexHull_subset_affineSpan _ hxinter
  have hcent : (Finset.univ : Finset s).centroid ℝ ((↑) : s → E) = s.centroid ℝ id :=
    Finset.centroid_univ ℝ s
  rw [← hcent, Finset.centroid_def] at hxspan
  have hw : ∑ j ∈ (Finset.univ : Finset s), (Finset.univ.centroidWeights ℝ) j = 1 :=
    Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty
  intro x hxs'
  by_contra hxt'
  let j : s := ⟨x, hxs'⟩
  have hj : j ∉ J := hxt'
  have hz := (R.indep hs).eq_zero_of_affineCombination_mem_affineSpan hw hxspan
    (Finset.mem_univ j) hj
  have hpos : 0 < (Finset.univ.centroidWeights ℝ) j := by
    rw [Finset.centroidWeights_apply]
    apply inv_pos.mpr
    exact_mod_cast (Finset.card_pos.mpr (Finset.univ_nonempty : (Finset.univ : Finset s).Nonempty))
  exact (ne_of_gt hpos) hz

/-- Finite face sets supply an actual maximal containing face by maximum
cardinality, independently of any geometric purity assertion. -/
theorem finite_complex_exists_containing_facet
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    {s : Finset E} (hs : s ∈ R.faces) : ∃ t ∈ R.facets, s ⊆ t := by
  let F : Set (Finset E) := {t ∈ R.faces | s ⊆ t}
  have hF : F.Finite := hfinite.subset (fun _ ht => ht.1)
  obtain ⟨t, ⟨ht, hst⟩, hmax⟩ := F.exists_max_image Finset.card hF ⟨s, hs, Finset.Subset.refl s⟩
  refine ⟨t, ⟨ht, ?_⟩, hst⟩
  intro u hu htu
  exact Finset.eq_of_subset_of_card_le htu (hmax u ⟨hu, hst.trans htu⟩)

/-- A facet in a finite filling of a genuine full simplex has nonempty
ambient interior. The density and the local neighborhood are both derived. -/
theorem finite_simplex_filling_facet_has_interior {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hspace : R.space = convexHull ℝ (range b)) {s : Finset E} (hs : s ∈ R.facets) :
    (interior (convexHull ℝ (s : Set E))).Nonempty := by
  let P := convexHull ℝ (range b)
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
  have hdense : P ⊆ closure (interior P) := by
    rw [(convex_convexHull ℝ (range b)).closure_interior_eq_closure_of_nonempty_interior
      ⟨Finset.univ.centroid ℝ b, b.centroid_mem_interior_convexHull⟩]
    exact subset_closure
  have hxP : s.centroid ℝ id ∈ P := by
    change s.centroid ℝ id ∈ convexHull ℝ (range b)
    rw [← hspace]
    exact R.convexHull_subset_space hs.1 hxs
  have hnonempty : (Bᶜ ∩ interior P).Nonempty :=
    (mem_closure_iff.mp (hdense hxP)) Bᶜ hBclosed.isOpen_compl hxU
  have hsub : Bᶜ ∩ interior P ⊆ convexHull ℝ (s : Set E) := by
    rintro y ⟨hyB, hyP⟩
    have hyR : y ∈ R.space := by
      rw [hspace]
      exact interior_subset hyP
    obtain ⟨t, ht, hyt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hyR
    by_cases heq : t = s
    · simpa only [heq] using hyt
    · exact False.elim (hyB (mem_iUnion₂.mpr ⟨t, ⟨ht, by simpa only [mem_singleton_iff]⟩, hyt⟩))
  exact hnonempty.mono (interior_maximal hsub (hBclosed.isOpen_compl.inter isOpen_interior))

/-- Every actual facet has precisely the ambient simplex cardinality. -/
theorem simplex_filling_facet_card {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hspace : R.space = convexHull ℝ (range b)) {s : Finset E} (hs : s ∈ R.facets) :
    s.card = d + 1 := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  have htop : affineSpan ℝ (range ((↑) : s → E)) = ⊤ := by
    simpa using affineSpan_eq_top_of_nonempty_interior
      (finite_simplex_filling_facet_has_interior b R hfinite hspace hs)
  have hcard : Fintype.card s = Module.finrank ℝ E + 1 :=
    (R.indep hs.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop
  have hbcard : d + 1 = Module.finrank ℝ E + 1 := by
    simpa only [Fintype.card_fin] using b.card_eq_finrank_add_one
  simpa only [Fintype.card_coe] using hcard.trans hbcard.symm

theorem simplex_filling_exists_containing_full_facet {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hspace : R.space = convexHull ℝ (range b)) {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.facets, s ⊆ t ∧ t.card = d + 1 := by
  obtain ⟨t, ht, hst⟩ := finite_complex_exists_containing_facet R hfinite hs
  exact ⟨t, ht, hst, simplex_filling_facet_card b R hfinite hspace ht⟩

theorem simplex_filling_face_contained_full_face {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hspace : R.space = convexHull ℝ (range b)) {s : Finset E} (hs : s ∈ R.faces) :
    ∃ t ∈ R.faces, s ⊆ t ∧ t.card = d + 1 := by
  obtain ⟨t, ht, hst, hcard⟩ := simplex_filling_exists_containing_full_facet b R hfinite hspace hs
  exact ⟨t, ht.1, hst, hcard⟩

/-- Full-cardinality actual faces alone cover the entire filling space. -/
theorem simplex_filling_space_eq_union_full_faces {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E)
    (R : _root_.Geometry.SimplicialComplex ℝ E) (hfinite : R.faces.Finite)
    (hspace : R.space = convexHull ℝ (range b)) :
    R.space = ⋃ t ∈ {t ∈ R.faces | t.card = d + 1}, convexHull ℝ (t : Set E) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨t, ht, hst, hcard⟩ := simplex_filling_face_contained_full_face b R hfinite hspace hs
    exact mem_iUnion₂.mpr ⟨t, ⟨ht, hcard⟩, convexHull_mono hst hxs⟩
  · intro x hx
    obtain ⟨t, ⟨ht, _hcard⟩, hxt⟩ := mem_iUnion₂.mp hx
    exact R.convexHull_subset_space ht hxt

end
end RitzMain.Geometry.Collar
