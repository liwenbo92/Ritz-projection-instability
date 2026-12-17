import RitzMain.Realization.ExactOrderedBackground
import RitzMain.Geometry.SimplexBoundaryComplex

/-!
Genuine boundary fitting propagates under ordered background refinement.
Every covered boundary point is carried by a full face hull contained
in the frontier, with lower-dimensional crack faces allowed. The proof
cuts the ordered subdivision along an exposed face of an original
macro simplex.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar

variable {d : ℕ}

def boundaryHullCover (Ω : TopologicalSpace.Opens (E d))
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) : Prop :=
  ∀ x ∈ frontier (Ω : Set (E d)),
    ∃ s ∈ K.faces, convexHull ℝ (s : Set (E d)) ⊆ frontier (Ω : Set (E d)) ∧
      x ∈ convexHull ℝ (s : Set (E d))

theorem exactOrderedBackground_old_face_hull_cover
    (Ω : TopologicalSpace.Opens (E d))
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hK : K.faces.Finite)
    (hKΩ : K.space = closure (Ω : Set (E d))) (N : ℕ) (hN : 0 < N)
    {s : Finset (E d)} (hs : s ∈ K.faces) {x : E d}
    (hx : x ∈ convexHull ℝ (s : Set (E d))) :
    ∃ u ∈ (exactOrderedBackground K hK N hN).faces,
      convexHull ℝ (u : Set (E d)) ⊆ convexHull ℝ (s : Set (E d)) ∧
      x ∈ convexHull ℝ (u : Set (E d)) := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  obtain ⟨t, ht, hst, htcard⟩ := finite_complex_face_contained_full_face_of_open_closure
    K hK (Ω : Set (E d)) Ω.isOpen hKΩ hs
  let T : simplicialTopCells K :=
    ⟨t, ht, by simpa only [E, finrank_euclideanSpace_fin] using htcard⟩
  let b := globallyOrderedBases (physicalTopCellBasis K) T
  let G := macroGridComplex b N hN
  have htRange : range b = (t : Set (E d)) := by
    dsimp only [b]
    rw [globallyOrderedBases_range, range_physicalTopCellBasis]
  have hsub : s ⊆ basisCellVertices b := by
    rw [← Finset.coe_subset, coe_basisCellVertices, htRange]
    exact hst
  have hCut := simplex_finset_vertex_face_isExposed b s hsub
  have hG : G.space = convexHull ℝ (range b) := macroGridComplex_space b N hN
  have hGS : convexHull ℝ (s : Set (E d)) ⊆ G.space := by
    rw [hG, htRange]
    exact convexHull_mono hst
  have hxG : x ∈ (restrictComplex G (convexHull ℝ (s : Set (E d)))).space := by
    rw [restrictComplex_space_of_isExposed G hCut hG.le, inter_eq_right.mpr hGS]
    exact hx
  obtain ⟨u, ⟨hu, huS⟩, hxu⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxG
  obtain ⟨hne, r, hur⟩ := (simplicialComplexFromBases_mem_faces (macroGridBases b N hN)
    (macroGridBases_inter b N hN) u).mp hu
  have huRefined : u ∈ (exactOrderedBackground K hK N hN).faces :=
    (globallyRefinedComplex_mem_faces (physicalTopCellBasis K) (physicalTopCellBasis_inter K)
      N hN u).mpr ⟨hne, T, r, hur⟩
  exact ⟨u, huRefined, convexHull_min huS (convex_convexHull ℝ _), hxu⟩

theorem exactOrderedBackground_boundaryHullCover
    (Ω : TopologicalSpace.Opens (E d))
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hK : K.faces.Finite)
    (hKΩ : K.space = closure (Ω : Set (E d))) (hBoundary : boundaryHullCover Ω K)
    (N : ℕ) (hN : 0 < N) :
    boundaryHullCover Ω (exactOrderedBackground K hK N hN) := by
  intro x hx
  obtain ⟨s, hs, hsBoundary, hxs⟩ := hBoundary x hx
  obtain ⟨u, hu, huS, hxu⟩ := exactOrderedBackground_old_face_hull_cover Ω K hK hKΩ N hN hs hxs
  exact ⟨u, hu, huS.trans hsBoundary, hxu⟩

theorem boundaryHullCover_of_restrict_compl_eq
    (Ω : TopologicalSpace.Opens (E d))
    (K R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hBoundary : boundaryHullCover Ω K)
    (hOut : restrictComplex R ((Ω : Set (E d)))ᶜ =
      restrictComplex K ((Ω : Set (E d)))ᶜ) :
    boundaryHullCover Ω R := by
  intro x hx
  obtain ⟨s, hs, hsBoundary, hxs⟩ := hBoundary x hx
  have hsub : (s : Set (E d)) ⊆ (Ω : Set (E d))ᶜ := by
    intro y hy hyΩ
    have h := hsBoundary (subset_convexHull ℝ _ hy)
    exact h.2 (Ω.isOpen.interior_eq.symm ▸ hyΩ)
  have hmem : s ∈ (restrictComplex K ((Ω : Set (E d)))ᶜ).faces := ⟨hs, hsub⟩
  rw [← hOut] at hmem
  exact ⟨s, hmem.1, hsBoundary, hxs⟩

theorem exists_exactOrdered_coarse_boundary_fitted_interior_cell (hd : 0 < d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : (Ω : Set (E d)).Nonempty)
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hK : K.faces.Finite)
    (hKΩ : K.space = closure (Ω : Set (E d)))
    (hKinterior : fullFaceInteriorSubset K (Ω : Set (E d))) (hKboundary : boundaryHullCover Ω K) :
    ∃ (K₀ : _root_.Geometry.SimplicialComplex ℝ (E d)) (_ : K₀.faces.Finite)
      (s₀ : simplicialTopCells K₀),
      K₀.space = closure (Ω : Set (E d)) ∧ fullFaceInteriorSubset K₀ (Ω : Set (E d)) ∧
      boundaryHullCover Ω K₀ ∧ simplicialTopCellHull K₀ s₀ ⊆ (Ω : Set (E d)) := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  obtain ⟨_, b, _, _, hb, _, hbound⟩ := exists_exactOrderedBackground_physical_bounds hd K hK
  obtain ⟨N, hNbig⟩ := exists_nat_gt (b / r)
  have hNposR : 0 < (N : ℝ) := (div_pos hb hr).trans hNbig
  have hN : 0 < N := by exact_mod_cast hNposR
  let K₀ := exactOrderedBackground K hK N hN
  have hfin : K₀.faces.Finite := exactOrderedBackground_finite K hK N hN
  have hs : K₀.space = closure (Ω : Set (E d)) := exactOrderedBackground_space Ω K hK hKΩ N hN
  obtain ⟨s₀, hx₀⟩ := mem_iUnion.mp (simplicialTopCellHull_cover Ω K₀ hfin hs hx)
  have hdiam : Metric.diam (simplicialTopCellHull K₀ s₀) < r := by
    apply ((hbound N hN).1 s₀.val s₀.property.1 s₀.property.2).2.trans_lt
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hNposR).2 (by linarith [(div_lt_iff₀ hr).1 hNbig])
  refine ⟨K₀, hfin, s₀, hs, exactOrderedBackground_fullFaceInterior K hK hKinterior N hN,
    exactOrderedBackground_boundaryHullCover Ω K hK hKΩ hKboundary N hN, ?_⟩
  intro y hy
  apply hball
  exact (Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded K₀ s₀) hy hx₀).trans_lt hdiam

end RitzMain.Geometry.OrderedRefinement
