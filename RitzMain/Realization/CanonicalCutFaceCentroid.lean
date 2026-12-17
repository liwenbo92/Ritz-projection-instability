import RitzMain.Realization.UniformCutFlagGeometry
import RitzMain.Geometry.RelativeSupportingFaces

/-!
The label centroids are intrinsic to their actual exposed faces. A minimal
label face is a singleton, so its point is an exposed vertex. Conversely a
singleton exposed face of a finite hull is one of its generating points.
The labelled points have no duplicates, so their centroid is canonical.
-/

noncomputable section
set_option autoImplicit false
open Set Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation (nodal nodal_vertex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d : ℕ}

private theorem exists_singleton_cutFaceLabels (σ : Fin (d + 1) → Bool)
    (l : CutVertexLabel (Fin (d + 1))) (hl : l ∈ cutFaceLabels σ Finset.univ false) :
    ∃ (I : Finset (Fin (d + 1))) (onCut : Bool), cutFaceLabels σ I onCut = {l} := by
  cases l with
  | inl i =>
    have hi := ((mem_cutFaceLabels_inl _ _ _ _).mp hl).2.1
    refine ⟨{i}, false, ?_⟩
    ext u
    cases u with
    | inl j =>
      simp only [mem_cutFaceLabels_inl, Finset.mem_singleton, Sum.inl.injEq, and_true]
      exact ⟨And.left, fun h => ⟨h, h.symm ▸ hi⟩⟩
    | inr jk =>
      obtain ⟨j, k⟩ := jk
      simp only [mem_cutFaceLabels_inr, Finset.mem_singleton, reduceCtorEq, iff_false]
      rintro ⟨⟨rfl, rfl⟩, _, hk⟩
      simp [hi] at hk
  | inr ij =>
    obtain ⟨i, j⟩ := ij
    obtain ⟨_, hi, hj⟩ := (mem_cutFaceLabels_inr _ _ _ _ _).mp hl
    refine ⟨{i, j}, true, ?_⟩
    ext u
    cases u with
    | inl k => simp
    | inr km =>
      obtain ⟨k, m⟩ := km
      simp only [mem_cutFaceLabels_inr, Finset.mem_insert, Finset.mem_singleton,
        Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hki | hkj, hmi | hmj⟩, hk, hm⟩
        · subst m; simp [hi] at hm
        · exact ⟨hki, hmj⟩
        · subst k; simp [hj] at hk
        · subst k; simp [hj] at hk
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hi, hj⟩

theorem cutLabelPoint_injOn_full_labels
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false) :
    Set.InjOn (cutLabelPoint b q) (cutFaceLabels σ Finset.univ false : Set (CutVertexLabel (Fin (d + 1)))) := by
  intro l hl k hk he
  obtain ⟨I, onCut, hI⟩ := exists_singleton_cutFaceLabels σ l hl
  have h := (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hn hp I onCut l hl).mpr
    (by rw [hI]; exact Finset.mem_singleton_self l)
  rw [he] at h
  have hk' := (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hn hp I onCut k hk).mp h
  rwa [hI, Finset.mem_singleton, eq_comm] at hk'

/-- This actual finite vertex set depends on the exposed face itself. -/
def cutFaceExposedVertices (G : Set E) : Set E := {x | IsExposed ℝ G {x}}

theorem cutFace_label_image_eq_exposed_vertices
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false)
    (I : Finset (Fin (d + 1))) (onCut : Bool) :
    cutLabelPoint b q '' (cutFaceLabels σ I onCut : Set (CutVertexLabel (Fin (d + 1)))) =
      cutFaceExposedVertices (labelledAffineCutFace b (nodal b q) I onCut) := by
  let G := labelledAffineCutFace b (nodal b q) I onCut
  let P := affineCutBody (basisCellVertices b) (nodal b q)
  let S := cutFaceLabels σ I onCut
  let p := cutLabelPoint (b : Fin (d + 1) → E) q
  let V := S.image p
  have hV : (V : Set E) = p '' (S : Set (CutVertexLabel (Fin (d + 1)))) := Finset.coe_image
  have hG : G = convexHull ℝ (V : Set E) :=
    (labelledAffineCutFace_eq_hull b σ q hn hp I onCut).trans (congrArg (convexHull ℝ) hV.symm)
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hlfull := cutFaceLabels_subset_full σ I onCut hl
    obtain ⟨J, onCut', hJ⟩ := exists_singleton_cutFaceLabels σ l hlfull
    have hpoint : labelledAffineCutFace b (nodal b q) J onCut' = {p l} := by
      rw [labelledAffineCutFace_eq_hull b σ q hn hp, hJ, Finset.coe_singleton, Set.image_singleton,
        convexHull_singleton]
    have hExp : IsExposed ℝ P {p l} := by
      rw [← hpoint]
      exact labelledAffineCutFace_isExposed b (nodal b q) J onCut'
    have hsub : G ⊆ P := fun _ hx => hx.1.1
    have hIn : p l ∈ G :=
      (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hn hp I onCut l hlfull).mpr hl
    have h := isExposed_inter_restrict hExp hsub
    rwa [Set.singleton_inter_of_mem hIn] at h
  · intro hx
    have hxExp : IsExposed ℝ G {x} := hx
    rw [hG] at hxExp
    have hS := exposed_face_eq_convexHull_vertices V hxExp
    rw [← hV]
    by_contra hNot
    rw [Set.inter_singleton_of_notMem hNot, convexHull_empty] at hS
    have hbad : x ∈ (∅ : Set E) := hS ▸ Set.mem_singleton x
    exact hbad

/-- Centroid of the exposed vertices of the physical face. Its use below is
always at an actual nonempty finite-vertex exposed face. -/
def canonicalCutFaceCentroid (G : Set E) : E :=
  if h : (cutFaceExposedVertices G).Finite then h.toFinset.centroid ℝ id else 0

theorem canonicalCutFaceCentroid_eq_label_centroid
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false)
    (I : Finset (Fin (d + 1))) (onCut : Bool) :
    canonicalCutFaceCentroid (labelledAffineCutFace b (nodal b q) I onCut) =
      (cutFaceLabels σ I onCut).centroid ℝ (cutLabelPoint b q) := by
  let G := labelledAffineCutFace b (nodal b q) I onCut
  let S := cutFaceLabels σ I onCut
  let p := cutLabelPoint (b : Fin (d + 1) → E) q
  have himage := cutFace_label_image_eq_exposed_vertices b σ q hn hp I onCut
  have hFin : (cutFaceExposedVertices G).Finite := himage ▸ S.finite_toSet.image p
  change canonicalCutFaceCentroid G = S.centroid ℝ p
  rw [canonicalCutFaceCentroid, dif_pos hFin]
  symm
  apply S.centroid_eq_of_inj_on_of_image_eq ℝ
  · intro i hi j hj he
    exact cutLabelPoint_injOn_full_labels b σ q hn hp
      (cutFaceLabels_subset_full σ I onCut hi) (cutFaceLabels_subset_full σ I onCut hj) he
  · intro i _ j _ he
    exact he
  · rw [Set.image_id, hFin.coe_toFinset]
    exact himage

/-- A flag of actual nonempty exposed faces produces a valid fixed label
flag and the same physical centroids. -/
theorem actual_exposed_cut_faceFlag_has_labels
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false)
    (G : Fin (d + 1) → Set E) (hStrict : StrictMono G) (hNe : ∀ j, (G j).Nonempty)
    (hEx : ∀ j, IsExposed ℝ (affineCutBody (basisCellVertices b) (nodal b q)) (G j)) :
    ∃ F : CutFaceFlag σ, ∀ j, G j = labelledAffineCutFace b (nodal b q) (F.val j).1 (F.val j).2 ∧
      canonicalCutFaceCentroid (G j) = cutFaceFlagPoints σ F b q j := by
  have hnz (i : Fin (d + 1)) : nodal b q (b i) ≠ 0 := by
    rw [nodal_vertex]
    cases hσ : σ i
    · exact ((hp i).mpr hσ).ne'
    · exact ((hn i).mpr hσ).ne
  choose I onCut hLabel using fun j => exposed_affineCutFace_exists_label b (nodal b q) hnz (hEx j) (hNe j)
  let S (j : Fin (d + 1)) := cutFaceLabels σ (I j) (onCut j)
  let p := cutLabelPoint (b : Fin (d + 1) → E) q
  have hHull (j : Fin (d + 1)) : G j = convexHull ℝ (p '' (S j : Set (CutVertexLabel (Fin (d + 1))))) :=
    (hLabel j).trans (labelledAffineCutFace_eq_hull b σ q hn hp (I j) (onCut j))
  have hLabelNe (j : Fin (d + 1)) : (S j).Nonempty := by
    by_contra hEmpty
    have he := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    have hbad : (G j).Nonempty := hNe j
    rw [hHull j, he, Finset.coe_empty, Set.image_empty, convexHull_empty] at hbad
    exact Set.not_nonempty_empty hbad
  have hStrictS : StrictMono S := by
    intro i j hij
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro l hl
      have hfull := cutFaceLabels_subset_full σ (I i) (onCut i) hl
      have hmem : p l ∈ G i := by
        rw [hLabel i]
        exact (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hn hp (I i) (onCut i) l hfull).mpr hl
      have hm := hStrict.monotone hij.le hmem
      rw [hLabel j] at hm
      exact (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hn hp (I j) (onCut j) l hfull).mp hm
    · intro he
      apply (hStrict hij).ne
      rw [hHull i, hHull j, he]
  let F : CutFaceFlag σ := ⟨fun j => (I j, onCut j), hLabelNe, hStrictS⟩
  refine ⟨F, fun j => ⟨hLabel j, ?_⟩⟩
  rw [hLabel j]
  exact canonicalCutFaceCentroid_eq_label_centroid b σ q hn hp (I j) (onCut j)

end RitzMain.Geometry.SmoothCut
