import RitzMain.Geometry.MiddleInnerTrace
import RitzMain.Geometry.CompatibleComplexUnion
import RitzMain.Geometry.FrustumFaceIncidence

/-!
Actual cross-simplex identities at the two collar interfaces. The inner
interface uses the all-lower arrangement cell as a convex container. The
outer interface uses the whole middle-side body and one original frustum.
No assertion that every frustum and arrangement cell meet in mutual exposed
faces is needed. Their already constructed traces give literal restrictions.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem innerBuffer_middle_cross (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {r : ℝ} (hr : 0 < r)
    (hAQ : r • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E))
    (I M : _root_.Geometry.SimplicialComplex ℝ E)
    (hIA : I.space ⊆ r • convexHull ℝ (V : Set E))
    (hMsub : ∀ t ∈ M.faces, ∃ F ∈ middleArrangementCells W V h0 r, (t : Set E) ⊆ F)
    (htrace : restrictComplex I (frontier (r • convexHull ℝ (V : Set E))) = middleInnerTrace M V r)
    {s t : Finset E} (hs : s ∈ I.faces) (ht : t ∈ M.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  obtain ⟨F, hF, htF⟩ := hMsub t ht
  let A := r • convexHull ℝ (V : Set E)
  have hinc : A ∩ F ⊆ frontier A := by
    intro x hx
    exact middle_cell_inter_inner_subset_frontier W V h0 hr hF ⟨hx.2, hx.1⟩
  have hface := middle_cell_inter_inner_isExposed W V h0 hr hAQ hF
  have hAF : IsExposed ℝ A (A ∩ F) := by simpa only [inter_comm] using hface.2
  have hFA : IsExposed ℝ F (A ∩ F) := by simpa only [inter_comm] using hface.1
  have hFconv := (middleArrangementCells_convex_compact W V h0 r hF).1
  have hLF : (restrictComplex M F).space ⊆ F :=
    (restrictComplex_space_subset_inter M hFconv).trans inter_subset_right
  have hmatch : restrictComplex I (A ∩ F) = restrictComplex (restrictComplex M F) (A ∩ F) := by
    calc
      _ = restrictComplex (restrictComplex I (frontier A)) (A ∩ F) :=
        (restrictComplex_nested_of_subset I hinc).symm
      _ = restrictComplex (middleInnerTrace M V r) (A ∩ F) := by rw [htrace]
      _ = restrictComplex M (A ∩ F) := middleInnerTrace_restrict M V r inter_subset_left
      _ = _ := (restrictComplex_nested_of_subset M inter_subset_right).symm
  exact complex_inter_of_common_restriction I (restrictComplex M F) hIA hLF hAF hFA hmatch hs ⟨ht, htF⟩

def innerBufferMiddleJoin (W V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {r : ℝ} (hr : 0 < r)
    (hAQ : r • convexHull ℝ (V : Set E) ⊆ convexHull ℝ (W : Set E))
    (I M : _root_.Geometry.SimplicialComplex ℝ E)
    (hIA : I.space ⊆ r • convexHull ℝ (V : Set E))
    (hMsub : ∀ t ∈ M.faces, ∃ F ∈ middleArrangementCells W V h0 r, (t : Set E) ⊆ F)
    (htrace : restrictComplex I (frontier (r • convexHull ℝ (V : Set E))) = middleInnerTrace M V r) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  compatibleUnionComplex I M (fun _ hs _ ht => innerBuffer_middle_cross W V h0 hr hAQ I M hIA hMsub htrace hs ht)

theorem body_inter_outer_frustum {P G : Set E} (h0 : (0 : E) ∈ interior P)
    (hG : G ∈ properSupportingFaces P) {b : ℝ} (hb : 1 ≤ b) :
    P ∩ radialFrustum 1 b G = G := by
  obtain ⟨l, _hl0, hlP, hlevel⟩ := exists_normalized_exposing_functional h0 hG.2.2 hG.1 hG.2.1
  apply Subset.antisymm
  · rintro z ⟨hzP, r, hr, x, hx, hrx⟩
    have hlx : l x = 1 := by rw [hlevel] at hx; exact hx.2
    have hlz : l z = r := by rw [← hrx, map_smul, hlx, smul_eq_mul, mul_one]
    have hr1 : r = 1 := le_antisymm (by rw [← hlz]; exact hlP z hzP) hr.1
    have hxz : x = z := by simpa only [hr1, one_smul] using hrx
    exact hxz ▸ hx
  · intro z hz
    exact ⟨hG.2.2.subset hz, 1, ⟨le_rfl, hb⟩, z, hz, one_smul ℝ z⟩

theorem body_outer_frustum_inter_isExposed {P G : Set E} (h0 : (0 : E) ∈ interior P)
    (hG : G ∈ properSupportingFaces P) {b : ℝ} (hb : 1 ≤ b) :
    IsExposed ℝ P (P ∩ radialFrustum 1 b G) ∧
      IsExposed ℝ (radialFrustum 1 b G) (P ∩ radialFrustum 1 b G) := by
  rw [body_inter_outer_frustum h0 hG hb]
  refine ⟨hG.2.2, ?_⟩
  simpa only [one_smul] using
    (proper_exposed_radialFrustum_ends_isExposed h0 hG.2.2 hG.1 hG.2.1 hb).1

theorem middle_outerBuffer_cross {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {b : ℝ} (hb : 1 ≤ b)
    (K O : _root_.Geometry.SimplicialComplex ℝ E) (hKP : K.space ⊆ P)
    (hOsub : ∀ t ∈ O.faces, ∃ G ∈ properSupportingFaces P, (t : Set E) ⊆ radialFrustum 1 b G)
    (hmatch : ∀ G ∈ properSupportingFaces P, restrictComplex K G = restrictComplex O G)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ O.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  obtain ⟨G, hG, htG⟩ := hOsub t ht
  let F := radialFrustum 1 b G
  have hFconv : Convex ℝ F := convex_radialFrustum (by norm_num) (hG.2.2.convex hP)
  have hOF : (restrictComplex O F).space ⊆ F :=
    (restrictComplex_space_subset_inter O hFconv).trans inter_subset_right
  have hfaces := body_outer_frustum_inter_isExposed h0 hG hb
  have hrestrict : restrictComplex K (P ∩ F) = restrictComplex (restrictComplex O F) (P ∩ F) := by
    calc
      _ = restrictComplex K G := congrArg (restrictComplex K) (body_inter_outer_frustum h0 hG hb)
      _ = restrictComplex O G := hmatch G hG
      _ = restrictComplex O (P ∩ F) :=
        congrArg (restrictComplex O) (body_inter_outer_frustum h0 hG hb).symm
      _ = _ := (restrictComplex_nested_of_subset O inter_subset_right).symm
  exact complex_inter_of_common_restriction K (restrictComplex O F) hKP hOF hfaces.1 hfaces.2
    hrestrict hs ⟨ht, htG⟩

def middleOuterBufferJoin {P : Set E} (hP : Convex ℝ P)
    (h0 : (0 : E) ∈ interior P) {b : ℝ} (hb : 1 ≤ b)
    (K O : _root_.Geometry.SimplicialComplex ℝ E) (hKP : K.space ⊆ P)
    (hOsub : ∀ t ∈ O.faces, ∃ G ∈ properSupportingFaces P, (t : Set E) ⊆ radialFrustum 1 b G)
    (hmatch : ∀ G ∈ properSupportingFaces P, restrictComplex K G = restrictComplex O G) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  compatibleUnionComplex K O (fun _ hs _ ht => middle_outerBuffer_cross hP h0 hb K O hKP hOsub hmatch hs ht)

/-- The closed inner band and middle region have exactly the intended union.
Containment is original body geometry, not a triangulation conclusion. -/
theorem inner_band_union_middle {P A Q : Set E} (hPA : P ⊆ A) (hAQ : A ⊆ Q) :
    (A \ interior P) ∪ (Q \ interior A) = Q \ interior P := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hAQ hx.1, hx.2⟩
    · exact ⟨hx.1, fun h => hx.2 (interior_mono hPA h)⟩
  · rintro ⟨hxQ, hxP⟩
    by_cases hxA : x ∈ interior A
    · exact Or.inl ⟨interior_subset hxA, hxP⟩
    · exact Or.inr ⟨hxQ, hxA⟩

end
end RitzMain.Geometry.Collar
