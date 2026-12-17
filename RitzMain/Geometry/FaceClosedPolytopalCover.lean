import RitzMain.Geometry.FinitePolytopeFaces
import Mathlib.Data.Set.Finite.Lattice

/-!
The actual nonempty face closure of a finite polytopal covering family.

The hypotheses describe only the original finite family: finite vertex hulls
and literal pairwise exposed intersections. The face closure, its finiteness,
its unchanged union and its new pairwise incidence are derived here. No
ambient interior or full-dimensionality is required for lower-dimensional faces.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restricting an exposed face to any subset of the original set preserves
exposure in that subset. The empty-intersection case uses `IsExposed`'s empty
set convention. No convexity of the restricting subset is assumed. -/
theorem isExposed_inter_restrict {P H A : Set E} (hH : IsExposed ℝ P H)
    (hA : A ⊆ P) : IsExposed ℝ A (H ∩ A) := by
  rintro ⟨w, hwH, hwA⟩
  obtain ⟨f, hf⟩ := hH ⟨w, hwH⟩
  have hwmax : w ∈ P ∧ ∀ y ∈ P, f y ≤ f w := by
    simpa only [hf, mem_setOf_eq] using hwH
  refine ⟨f, ?_⟩
  ext x
  constructor
  · rintro ⟨hxH, hxA⟩
    have hxmax : x ∈ P ∧ ∀ y ∈ P, f y ≤ f x := by
      simpa only [hf, mem_setOf_eq] using hxH
    exact ⟨hxA, fun y hy => hxmax.2 y (hA hy)⟩
  · rintro ⟨hxA, hxmax⟩
    refine ⟨?_, hxA⟩
    rw [hf]
    exact ⟨hA hxA, fun y hy => (hwmax.2 y hy).trans (hxmax w hwA)⟩

/-- The finite-vertex transitivity theorem in a form that accepts a literal
finite-hull representation of the original body. -/
theorem isExposed_trans_of_finite_hull {P G H : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hG : IsExposed ℝ P G) (hH : IsExposed ℝ G H) : IsExposed ℝ P H := by
  obtain ⟨V, rfl⟩ := hpoly
  exact isExposed_trans_of_finite_vertex_hull V hG hH

theorem exposed_face_finite_vertex_hull {P G : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hG : IsExposed ℝ P G) : ∃ W : Finset E, convexHull ℝ (W : Set E) = G := by
  classical
  obtain ⟨V, rfl⟩ := hpoly
  refine ⟨V.filter (fun x => x ∈ G), ?_⟩
  have hcoe : ((V.filter (fun x => x ∈ G) : Finset E) : Set E) =
      (V : Set E) ∩ G := by ext x; simp
  rw [hcoe]
  exact (exposed_face_eq_convexHull_vertices V hG).symm

/-- Add all actual nonempty exposed faces of the original cells, including
each nonempty original cell itself. -/
def polytopalFaceClosure (C : Set (Set E)) : Set (Set E) :=
  {G | G.Nonempty ∧ ∃ P ∈ C, IsExposed ℝ P G}

theorem mem_polytopalFaceClosure {C : Set (Set E)} {G : Set E} :
    G ∈ polytopalFaceClosure C ↔ G.Nonempty ∧ ∃ P ∈ C, IsExposed ℝ P G := Iff.rfl

theorem polytopalFaceClosure_eq_biUnion (C : Set (Set E)) :
    polytopalFaceClosure C = ⋃ P ∈ C, nonemptySupportingFaces P := by
  ext G
  simp only [polytopalFaceClosure, nonemptySupportingFaces, mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨hne, P, hPC, hPG⟩
    exact ⟨P, hPC, hne, hPG⟩
  · rintro ⟨P, hPC, hne, hPG⟩
    exact ⟨hne, P, hPC, hPG⟩

theorem finite_polytopalFaceClosure {C : Set (Set E)} (hC : C.Finite)
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P) :
    (polytopalFaceClosure C).Finite := by
  rw [polytopalFaceClosure_eq_biUnion]
  apply hC.biUnion
  intro P hPC
  obtain ⟨V, rfl⟩ := hpoly P hPC
  exact finite_nonemptySupportingFaces V

theorem original_mem_polytopalFaceClosure {C : Set (Set E)} {P : Set E}
    (hPC : P ∈ C) (hne : P.Nonempty) : P ∈ polytopalFaceClosure C :=
  ⟨hne, P, hPC, IsExposed.refl P⟩

theorem polytopalFaceClosure_nonempty {C : Set (Set E)} {G : Set E}
    (hG : G ∈ polytopalFaceClosure C) : G.Nonempty := hG.1

theorem polytopalFaceClosure_subset_original {C : Set (Set E)} {G : Set E}
    (hG : G ∈ polytopalFaceClosure C) : ∃ P ∈ C, G ⊆ P := by
  obtain ⟨_hne, P, hPC, hPG⟩ := hG
  exact ⟨P, hPC, hPG.subset⟩

theorem sUnion_polytopalFaceClosure (C : Set (Set E)) :
    ⋃₀ polytopalFaceClosure C = ⋃₀ C := by
  apply Subset.antisymm
  · rintro x ⟨G, hG, hxG⟩
    obtain ⟨P, hPC, hGP⟩ := polytopalFaceClosure_subset_original hG
    exact ⟨P, hPC, hGP hxG⟩
  · rintro x ⟨P, hPC, hxP⟩
    exact ⟨P, original_mem_polytopalFaceClosure hPC ⟨x, hxP⟩, hxP⟩

theorem polytopalFaceClosure_finite_vertex_hull {C : Set (Set E)}
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    {G : Set E} (hG : G ∈ polytopalFaceClosure C) :
    ∃ V : Finset E, convexHull ℝ (V : Set E) = G := by
  obtain ⟨_hne, P, hPC, hPG⟩ := hG
  exact exposed_face_finite_vertex_hull (hpoly P hPC) hPG

theorem polytopalFaceClosure_convex_compact {C : Set (Set E)}
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    {G : Set E} (hG : G ∈ polytopalFaceClosure C) : Convex ℝ G ∧ IsCompact G := by
  obtain ⟨V, rfl⟩ := polytopalFaceClosure_finite_vertex_hull hpoly hG
  exact ⟨convex_convexHull ℝ _, V.finite_toSet.isCompact_convexHull ℝ⟩

theorem polytopalFaceClosure_closed_under_subfaces {C : Set (Set E)}
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    {G H : Set E} (hG : G ∈ polytopalFaceClosure C) (hH : IsExposed ℝ G H)
    (hne : H.Nonempty) : H ∈ polytopalFaceClosure C := by
  obtain ⟨_hneG, P, hPC, hPG⟩ := hG
  exact ⟨hne, P, hPC, isExposed_trans_of_finite_hull (hpoly P hPC) hPG hH⟩

theorem polytopalFaceClosure_idempotent {C : Set (Set E)}
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P) :
    polytopalFaceClosure (polytopalFaceClosure C) = polytopalFaceClosure C := by
  apply Subset.antisymm
  · rintro H ⟨hne, G, hG, hGH⟩
    exact polytopalFaceClosure_closed_under_subfaces hpoly hG hGH hne
  · intro G hG
    exact original_mem_polytopalFaceClosure hG hG.1

/-- If two original cells meet in a face of the first, then any subset of
the first meets any face of the second in an exposed face of that subset. -/
theorem isExposed_inter_with_face_of_other_cell {P Q G H : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hPQ : IsExposed ℝ P (P ∩ Q)) (hH : IsExposed ℝ Q H) (hGP : G ⊆ P) :
    IsExposed ℝ G (G ∩ H) := by
  have hOH : IsExposed ℝ (P ∩ Q) (H ∩ (P ∩ Q)) :=
    isExposed_inter_restrict hH inter_subset_right
  have hPH : IsExposed ℝ P (H ∩ (P ∩ Q)) :=
    isExposed_trans_of_finite_hull hpoly hPQ hOH
  have hrestrict := isExposed_inter_restrict hPH hGP
  have heq : (H ∩ (P ∩ Q)) ∩ G = G ∩ H := by
    ext x
    constructor
    · exact fun hx => ⟨hx.2, hx.1.1⟩
    · exact fun hx => ⟨⟨hx.2, hGP hx.1, hH.subset hx.2⟩, hx.1⟩
  rw [heq] at hrestrict
  exact hrestrict

/-- Pairwise incidence for the new faces is derived through the literal
intersection of their original cells and finite-vertex face transitivity. -/
theorem polytopalFaceClosure_inter_isExposed {C : Set (Set E)}
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    {G H : Set E} (hG : G ∈ polytopalFaceClosure C) (hH : H ∈ polytopalFaceClosure C) :
    IsExposed ℝ G (G ∩ H) ∧ IsExposed ℝ H (G ∩ H) := by
  obtain ⟨_hneG, P, hPC, hPG⟩ := hG
  obtain ⟨_hneH, Q, hQC, hQH⟩ := hH
  obtain ⟨hPQ, hQP⟩ := hinter P hPC Q hQC
  refine ⟨isExposed_inter_with_face_of_other_cell (hpoly P hPC) hPQ hQH hPG.subset, ?_⟩
  have hQP' : IsExposed ℝ Q (Q ∩ P) := by simpa only [inter_comm] using hQP
  have hresult := isExposed_inter_with_face_of_other_cell (hpoly Q hQC) hQP' hPG hQH.subset
  simpa only [inter_comm] using hresult

theorem polytopalFaceClosure_closed_under_inter {C : Set (Set E)}
    (hpoly : ∀ P ∈ C, ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    {G H : Set E} (hG : G ∈ polytopalFaceClosure C) (hH : H ∈ polytopalFaceClosure C)
    (hne : (G ∩ H).Nonempty) : G ∩ H ∈ polytopalFaceClosure C :=
  polytopalFaceClosure_closed_under_subfaces hpoly hG
    (polytopalFaceClosure_inter_isExposed hpoly hinter hG hH).1 hne

end RitzMain.Geometry.Collar
