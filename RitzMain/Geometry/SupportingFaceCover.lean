import RitzMain.Geometry.ExposedFaceFrustum
import Mathlib.Analysis.LocallyConvex.Separation

/-!
The actual proper supporting faces cover a convex body's frontier. For a
finite vertex hull they form a finite family, because each supporting face is
the hull of the original vertices on it. Boundary coverage and finiteness are
proved outputs; no caller-supplied face-cover oracle is used.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual nonempty proper sets of maximizers, not desired collar data. -/
def properSupportingFaces (P : Set E) : Set (Set E) :=
  {G | G.Nonempty ∧ G ≠ P ∧ IsExposed ℝ P G}

theorem toExposed_ne_self_of_nonzero {P : Set E} (h0 : (0 : E) ∈ interior P)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) : l.toExposed P ≠ P := by
  intro heq
  have hzero : (0 : E) ∈ l.toExposed P := by rw [heq]; exact interior_subset h0
  have hsub : l '' interior P ⊆ Iic (0 : ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    change l y ≤ 0
    simpa only [map_zero] using hzero.2 y (interior_subset hy)
  have hbad : (0 : ℝ) ∈ interior (Iic (0 : ℝ)) :=
    (interior_maximal hsub ((l.isOpenMap_of_ne_zero hl) _ isOpen_interior)) ⟨0, h0, l.map_zero⟩
  exact (lt_irrefl (0 : ℝ)) (by simpa only [interior_Iic, mem_Iio] using hbad)

theorem exists_proper_supporting_face_of_mem_frontier {P : Set E}
    (hP : Convex ℝ P) (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P)
    {x : E} (hx : x ∈ frontier P) :
    ∃ G ∈ properSupportingFaces P, x ∈ G := by
  obtain ⟨l, hl0, hl⟩ := geometric_hahn_banach_of_nonempty_interior_point hP hx.2 ⟨0, h0⟩
  have hxP : x ∈ P := by simpa only [hclosed.closure_eq] using hx.1
  exact ⟨l.toExposed P, ⟨⟨x, hxP, hl⟩, toExposed_ne_self_of_nonzero h0 l hl0,
    ContinuousLinearMap.toExposed.isExposed (l := l) (A := P)⟩, hxP, hl⟩

theorem sUnion_properSupportingFaces_eq_frontier {P : Set E}
    (hP : Convex ℝ P) (hclosed : IsClosed P) (h0 : (0 : E) ∈ interior P) :
    ⋃₀ properSupportingFaces P = frontier P := by
  apply Subset.antisymm
  · rintro x ⟨G, hG, hx⟩
    exact proper_exposed_subset_frontier hG.2.2 hG.2.1 hx
  · intro x hx
    exact mem_sUnion.mpr (exists_proper_supporting_face_of_mem_frontier hP hclosed h0 hx)

/-- A supporting level cuts a convex hull exactly in the hull of the
original points on that level. No affine independence is required. -/
theorem convexHull_inter_supporting_level (S : Set E) (l : E →L[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ x ∈ S, l x ≤ c) :
    convexHull ℝ S ∩ {x | l x = c} = convexHull ℝ (S ∩ {x | l x = c}) := by
  let H := convexHull ℝ (S ∩ {x | l x = c})
  let T := {x : E | l x ≤ c ∧ (l x = c → x ∈ H)}
  have hT : Convex ℝ T := by
    intro x hx y hy u v hu hv huv
    change l (u • x + v • y) ≤ c ∧ (l (u • x + v • y) = c → u • x + v • y ∈ H)
    have hmap : l (u • x + v • y) = u * l x + v * l y := by simp
    have hcuv : (u + v) * c = c := by rw [huv, one_mul]
    have hle : l (u • x + v • y) ≤ c := by
      rw [hmap]
      nlinarith [hx.1, hy.1, mul_nonneg hu (sub_nonneg.mpr hx.1), mul_nonneg hv (sub_nonneg.mpr hy.1)]
    refine ⟨hle, ?_⟩
    intro heq
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      simpa only [hu0, hv1, zero_smul, one_smul, zero_add] using
        hy.2 (by simpa only [hu0, hv1, zero_smul, one_smul, zero_add] using heq)
    by_cases hv0 : v = 0
    · have hu1 : u = 1 := by linarith
      simpa only [hu1, hv0, zero_smul, one_smul, add_zero] using
        hx.2 (by simpa only [hu1, hv0, zero_smul, one_smul, add_zero] using heq)
    have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    rw [hmap] at heq
    have hxc : l x = c := by
      have hprod : u * (c - l x) = 0 := by
        nlinarith [mul_nonneg hu (sub_nonneg.mpr hx.1), mul_nonneg hv (sub_nonneg.mpr hy.1)]
      have hz : c - l x = 0 := (mul_eq_zero.mp hprod).resolve_left hup.ne'
      linarith
    have hyc : l y = c := by
      have hprod : v * (c - l y) = 0 := by
        nlinarith [mul_nonneg hu (sub_nonneg.mpr hx.1), mul_nonneg hv (sub_nonneg.mpr hy.1)]
      have hz : c - l y = 0 := (mul_eq_zero.mp hprod).resolve_left hvp.ne'
      linarith
    exact (convex_convexHull ℝ _) (hx.2 hxc) (hy.2 hyc) hu hv huv
  have hST : S ⊆ T := by
    intro x hx
    exact ⟨hbound x hx, fun hc => subset_convexHull ℝ _ ⟨hx, hc⟩⟩
  have hmin := convexHull_min hST hT
  have hlevel : Convex ℝ {x : E | l x = c} := by
    intro x hx y hy u v hu hv huv
    change l x = c at hx
    change l y = c at hy
    change l (u • x + v • y) = c
    simp only [map_add, map_smul, smul_eq_mul, hx, hy]
    rw [← add_mul, huv, one_mul]
  apply Subset.antisymm
  · rintro x ⟨hx, hc⟩
    exact (hmin hx).2 hc
  · apply convexHull_min _ ((convex_convexHull ℝ S).inter hlevel)
    exact fun x hx => ⟨subset_convexHull ℝ S hx.1, hx.2⟩

theorem exposed_face_eq_convexHull_vertices (V : Finset E) {G : Set E}
    (hG : IsExposed ℝ (convexHull ℝ (V : Set E)) G) :
    G = convexHull ℝ ((V : Set E) ∩ G) := by
  obtain rfl | hne := G.eq_empty_or_nonempty
  · simp
  obtain ⟨l, hl⟩ := hG hne
  obtain ⟨x, hx⟩ := hne
  have hxmax : x ∈ convexHull ℝ (V : Set E) ∧
      ∀ y ∈ convexHull ℝ (V : Set E), l y ≤ l x := by simpa only [hl, mem_setOf_eq] using hx
  have hchar : G = convexHull ℝ (V : Set E) ∩ {y | l y = l x} := by
    ext y
    constructor
    · intro hy
      have hymax : y ∈ convexHull ℝ (V : Set E) ∧
          ∀ z ∈ convexHull ℝ (V : Set E), l z ≤ l y := by simpa only [hl, mem_setOf_eq] using hy
      exact ⟨hymax.1, le_antisymm (hxmax.2 y hymax.1) (hymax.2 x hxmax.1)⟩
    · rintro ⟨hy, hly⟩
      rw [hl]
      exact ⟨hy, fun z hz => hly ▸ hxmax.2 z hz⟩
  have hcut := convexHull_inter_supporting_level (V : Set E) l (l x)
    (fun y hy => hxmax.2 y (subset_convexHull ℝ _ hy))
  have hsets : (V : Set E) ∩ {y | l y = l x} = (V : Set E) ∩ G := by
    rw [hchar]
    ext y
    simp only [mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, subset_convexHull ℝ _ h.1, h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  exact hchar.trans (hcut.trans (congrArg (convexHull ℝ) hsets))

theorem finite_properSupportingFaces (V : Finset E) :
    (properSupportingFaces (convexHull ℝ (V : Set E))).Finite := by
  classical
  have hfinite : ((fun W : Finset E => convexHull ℝ (W : Set E)) ''
      (V.powerset : Set (Finset E))).Finite := V.powerset.finite_toSet.image _
  apply hfinite.subset
  intro G hG
  let W := V.filter (fun x => x ∈ G)
  have hWV : W ⊆ V := Finset.filter_subset _ _
  have hcoe : (W : Set E) = (V : Set E) ∩ G := by ext x; simp [W]
  exact ⟨W, Finset.mem_powerset.mpr hWV, by
    change convexHull ℝ (W : Set E) = G
    rw [hcoe, ← exposed_face_eq_convexHull_vertices V hG.2.2]⟩

end RitzMain.Geometry.Collar
