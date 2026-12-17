import RitzMain.Realization.CutSimplexFaces
import RitzMain.Realization.CutSimplexActiveFaces
import RitzMain.Geometry.AffineInterpolation

/-!
The finite combinatorial labels of a cut face stay fixed across all heights
with the same strict sign pattern. Each label is a retained vertex or a
negative-to-positive edge, and actual face membership is exactly membership
of that label in the fixed finite set.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation (nodal nodal_vertex)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `true` labels negative heights and `false` labels positive heights. -/
def cutSignBox {ι : Type*} (σ : ι → Bool) (δ B : ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ (fun i => if σ i then Icc (-B) (-δ) else Icc δ B)

theorem isCompact_cutSignBox {ι : Type*} (σ : ι → Bool) (δ B : ℝ) :
    IsCompact (cutSignBox σ δ B) := by
  apply isCompact_univ_pi
  intro i
  split_ifs <;> exact isCompact_Icc

theorem cutSignBox_strict_signs {ι : Type*} {σ : ι → Bool} {δ B : ℝ}
    (hδ : 0 < δ) {q : ι → ℝ} (hq : q ∈ cutSignBox σ δ B) (i : ι) :
    (q i < 0 ↔ σ i = true) ∧ (0 < q i ↔ σ i = false) := by
  have hi := hq i (mem_univ i)
  cases hs : σ i
  · have hi' : q i ∈ Icc δ B := by simpa only [hs, Bool.false_eq_true, if_false] using hi
    have hpos : 0 < q i := hδ.trans_le hi'.1
    simp [hpos, not_lt_of_ge hpos.le]
  · have hi' : q i ∈ Icc (-B) (-δ) := by simpa only [hs, if_true] using hi
    have hneg : q i < 0 := hi'.2.trans_lt (neg_lt_zero.mpr hδ)
    simp [hneg, not_lt_of_ge hneg.le]

/-- A label is a retained original vertex or an ordered opposite-sign edge. -/
abbrev CutVertexLabel (ι : Type*) := ι ⊕ (ι × ι)

def cutFaceLabels {ι : Type*} (σ : ι → Bool) (I : Finset ι) (onCut : Bool) :
    Finset (CutVertexLabel ι) :=
  (I.filter (fun i => σ i = true ∧ onCut = false)).disjSum
    ((I ×ˢ I).filter (fun p => σ p.1 = true ∧ σ p.2 = false))

def cutLabelPoint {ι : Type*} (p : ι → E) (q : ι → ℝ) : CutVertexLabel ι → E :=
  Sum.elim p (fun ij => (q ij.2 / (q ij.2 - q ij.1)) • p ij.1 +
    ((-q ij.1) / (q ij.2 - q ij.1)) • p ij.2)

@[simp] theorem mem_cutFaceLabels_inl {ι : Type*} (σ : ι → Bool) (I : Finset ι) (onCut : Bool) (i : ι) :
    Sum.inl i ∈ cutFaceLabels σ I onCut ↔ i ∈ I ∧ σ i = true ∧ onCut = false := by
  simp [cutFaceLabels]

@[simp] theorem mem_cutFaceLabels_inr {ι : Type*} (σ : ι → Bool) (I : Finset ι) (onCut : Bool) (i j : ι) :
    Sum.inr (i, j) ∈ cutFaceLabels σ I onCut ↔
      (i ∈ I ∧ j ∈ I) ∧ σ i = true ∧ σ j = false := by
  simp [cutFaceLabels, and_assoc]

theorem cutFaceLabels_subset_full {ι : Type*} [Fintype ι] (σ : ι → Bool) (I : Finset ι) (onCut : Bool) :
    cutFaceLabels σ I onCut ⊆ cutFaceLabels σ Finset.univ false := by
  rintro (i | ⟨i, j⟩) hi
  · exact (mem_cutFaceLabels_inl _ _ _ _).mpr
      ⟨Finset.mem_univ _, ((mem_cutFaceLabels_inl _ _ _ _).mp hi).2.1, rfl⟩
  · exact (mem_cutFaceLabels_inr _ _ _ _ _).mpr
      ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, ((mem_cutFaceLabels_inr _ _ _ _ _).mp hi).2⟩

variable {d : ℕ}

/-- A face label selects its permitted original simplex coordinates and
whether the cutting level must be active. -/
def labelledAffineCutFace (b : AffineBasis (Fin (d + 1)) ℝ E) (h : E →ᵃ[ℝ] ℝ)
    (I : Finset (Fin (d + 1))) (onCut : Bool) : Set E :=
  (affineCutBody (basisCellVertices b) h ∩ convexHull ℝ (b '' (I : Set (Fin (d + 1))))) ∩
    {x | onCut = true → h x = 0}

private theorem affine_cut_level_isExposed [FiniteDimensional ℝ E]
    (P : Set E) (h : E →ᵃ[ℝ] ℝ) (hP : ∀ x ∈ P, h x ≤ 0) :
    IsExposed ℝ P {x ∈ P | h x = 0} := by
  let L := h.linear.toContinuousLinearMap
  have hform (x : E) : h x = L x + h 0 := congrFun h.decomp x
  have hUpper (x : E) (hx : x ∈ P) : L x ≤ -h 0 := by linarith [hP x hx, hform x]
  have hset : {x ∈ P | L x = -h 0} = {x ∈ P | h x = 0} := by
    ext x
    simp only [mem_setOf_eq, hform x]
    exact and_congr_right' (by constructor <;> intro he <;> linarith)
  rw [← hset]
  exact isExposed_level_of_le P L _ hUpper

theorem labelledAffineCutFace_isExposed
    (b : AffineBasis (Fin (d + 1)) ℝ E) (h : E →ᵃ[ℝ] ℝ)
    (I : Finset (Fin (d + 1))) (onCut : Bool) :
    IsExposed ℝ (affineCutBody (basisCellVertices b) h) (labelledAffineCutFace b h I onCut) := by
  letI : FiniteDimensional ℝ E := b.finiteDimensional
  let P := affineCutBody (basisCellVertices b) h
  let T := convexHull ℝ (b '' (I : Set (Fin (d + 1))))
  have hsub : P ⊆ convexHull ℝ (range b) := by
    rw [← coe_basisCellVertices]
    exact inter_subset_left
  have hF : IsExposed ℝ P (P ∩ T) := by
    have h := isExposed_inter_restrict (simplex_vertex_face_isExposed b (I : Set (Fin (d + 1)))) hsub
    rwa [inter_comm] at h
  cases onCut
  · simpa only [labelledAffineCutFace, Bool.false_eq_true, false_implies, setOf_true, inter_univ] using hF
  · have hL := affine_cut_level_isExposed P h (fun _ hx => hx.2)
    have heq : labelledAffineCutFace b h I true = (P ∩ T) ∩ {x ∈ P | h x = 0} := by
      ext x
      simp only [labelledAffineCutFace, mem_inter_iff, mem_setOf_eq, true_implies]
      change ((x ∈ P ∧ x ∈ T) ∧ h x = 0) ↔ (x ∈ P ∧ x ∈ T) ∧ x ∈ P ∧ h x = 0
      tauto
    rw [heq]
    exact hF.inter hL

private theorem basis_vertex_mem_hull_iff
    (b : AffineBasis (Fin (d + 1)) ℝ E) (I : Set (Fin (d + 1))) (i : Fin (d + 1)) :
    b i ∈ convexHull ℝ (b '' I) ↔ i ∈ I := by
  constructor
  · intro hx
    by_contra hi
    have hz := coord_eq_zero_on_vertex_face b I hx hi
    rw [b.coord_apply_eq] at hz
    exact one_ne_zero hz
  · exact fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

/-- Membership in a physical cut face is exactly its fixed label condition. -/
theorem cutLabelPoint_mem_labelledAffineCutFace_iff
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hneg : ∀ i, q i < 0 ↔ σ i = true) (hpos : ∀ i, 0 < q i ↔ σ i = false)
    (I : Finset (Fin (d + 1))) (onCut : Bool)
    (l : CutVertexLabel (Fin (d + 1))) (hl : l ∈ cutFaceLabels σ Finset.univ false) :
    cutLabelPoint b q l ∈ labelledAffineCutFace b (nodal b q) I onCut ↔
      l ∈ cutFaceLabels σ I onCut := by
  cases l with
  | inl i =>
    have hσ := ((mem_cutFaceLabels_inl _ _ _ _).mp hl).2.1
    have hhi : nodal b q (b i) < 0 := by rw [nodal_vertex]; exact (hneg i).mpr hσ
    have hbody : b i ∈ affineCutBody (basisCellVertices b) (nodal b q) := by
      refine ⟨subset_convexHull ℝ _ ?_, hhi.le⟩
      rw [coe_basisCellVertices]
      exact mem_range_self i
    change ((b i ∈ affineCutBody (basisCellVertices b) (nodal b q) ∧
      b i ∈ convexHull ℝ (b '' (I : Set (Fin (d + 1))))) ∧
        (onCut = true → nodal b q (b i) = 0)) ↔ Sum.inl i ∈ cutFaceLabels σ I onCut
    cases onCut
    · simp [hbody, basis_vertex_mem_hull_iff, hσ]
    · constructor
      · intro hx
        exact (hhi.ne (hx.2 rfl)).elim
      · intro hx
        cases ((mem_cutFaceLabels_inl _ _ _ _).mp hx).2.2
  | inr ij =>
    rcases ij with ⟨i, j⟩
    obtain ⟨_, hσi, hσj⟩ := (mem_cutFaceLabels_inr _ _ _ _ _).mp hl
    let h := nodal b q
    have hi : h (b i) < 0 := (nodal_vertex b q i).symm ▸ (hneg i).mpr hσi
    have hj : 0 < h (b j) := (nodal_vertex b q j).symm ▸ (hpos j).mpr hσj
    have hlPoint : cutLabelPoint b q (Sum.inr (i, j)) = affineCutCrossing h (b i) (b j) := by
      simp only [cutLabelPoint, Sum.elim_inr, affineCutCrossing, h, nodal_vertex]
    have hb (k : Fin (d + 1)) : b k ∈ basisCellVertices b := by
      change b k ∈ (basisCellVertices b : Set E)
      rw [coe_basisCellVertices]
      exact mem_range_self k
    have hbody : affineCutCrossing h (b i) (b j) ∈ affineCutBody (basisCellVertices b) h :=
      affineCutVertices_subset_body _ h ((mem_affineCutVertices_iff _ h _).mpr
        (Or.inr ⟨b i, hb i, b j, hb j, hi, hj, rfl⟩))
    have hzero := affineCutCrossing_level h hi hj
    rw [hlPoint]
    change ((affineCutCrossing h (b i) (b j) ∈ affineCutBody (basisCellVertices b) h ∧
      affineCutCrossing h (b i) (b j) ∈ convexHull ℝ (b '' (I : Set (Fin (d + 1))))) ∧
        (onCut = true → h (affineCutCrossing h (b i) (b j)) = 0)) ↔
      Sum.inr (i, j) ∈ cutFaceLabels σ I onCut
    rw [affineCutCrossing_mem_vertex_face_iff b _ h hi hj]
    simp [hbody, hzero, hσi, hσj]

private theorem cut_vertices_eq_full_label_image
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hneg : ∀ i, q i < 0 ↔ σ i = true) (hpos : ∀ i, 0 < q i ↔ σ i = false) :
    (affineCutVertices (basisCellVertices b) (nodal b q) : Set E) =
      cutLabelPoint b q '' (cutFaceLabels σ Finset.univ false : Set (CutVertexLabel (Fin (d + 1)))) := by
  let h := nodal b q
  let V := basisCellVertices b
  have hb (v : E) (hv : v ∈ V) : ∃ i, b i = v := by
    change v ∈ (basisCellVertices b : Set E) at hv
    rw [coe_basisCellVertices] at hv
    exact hv
  have hb' (i : Fin (d + 1)) : b i ∈ V := by
    change b i ∈ (basisCellVertices b : Set E)
    rw [coe_basisCellVertices]
    exact mem_range_self i
  have heq (i j : Fin (d + 1)) :
      cutLabelPoint b q (Sum.inr (i, j)) = affineCutCrossing h (b i) (b j) := by
    simp only [cutLabelPoint, Sum.elim_inr, affineCutCrossing, h, nodal_vertex]
  ext x
  constructor
  · intro hx
    rcases (mem_affineCutVertices_iff V h x).mp hx with
        ⟨hx, hnx⟩ | ⟨u, hu, v, hv, hnu, hpv, rfl⟩
    · obtain ⟨i, rfl⟩ := hb x hx
      have hi : q i < 0 := by simpa only [h, nodal_vertex] using hnx
      exact ⟨Sum.inl i, (mem_cutFaceLabels_inl _ _ _ _).mpr
        ⟨Finset.mem_univ _, (hneg i).mp hi, rfl⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hb u hu
      obtain ⟨j, rfl⟩ := hb v hv
      have hi : q i < 0 := by simpa only [h, nodal_vertex] using hnu
      have hj : 0 < q j := by simpa only [h, nodal_vertex] using hpv
      exact ⟨Sum.inr (i, j), (mem_cutFaceLabels_inr _ _ _ _ _).mpr
        ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, (hneg i).mp hi, (hpos j).mp hj⟩, heq i j⟩
  · rintro ⟨(i | ⟨i, j⟩), hl, rfl⟩
    · have hi := (hneg i).mpr ((mem_cutFaceLabels_inl _ _ _ _).mp hl).2.1
      exact (mem_affineCutVertices_iff V h _).mpr
        (Or.inl ⟨hb' i, by change nodal b q (b i) < 0; rw [nodal_vertex]; exact hi⟩)
    · obtain ⟨_, hi, hj⟩ := (mem_cutFaceLabels_inr _ _ _ _ _).mp hl
      exact (mem_affineCutVertices_iff V h _).mpr
        (Or.inr ⟨b i, hb' i, b j, hb' j, by simpa only [h, nodal_vertex] using (hneg i).mpr hi,
          by simpa only [h, nodal_vertex] using (hpos j).mpr hj, (heq i j).symm⟩)

/-- The physical face is the hull of exactly its fixed label images. -/
theorem labelledAffineCutFace_eq_hull
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hneg : ∀ i, q i < 0 ↔ σ i = true) (hpos : ∀ i, 0 < q i ↔ σ i = false)
    (I : Finset (Fin (d + 1))) (onCut : Bool) :
    labelledAffineCutFace b (nodal b q) I onCut =
      convexHull ℝ (cutLabelPoint b q '' (cutFaceLabels σ I onCut : Set (CutVertexLabel (Fin (d + 1))))) := by
  let h := nodal b q
  let V := basisCellVertices b
  let W := affineCutVertices V h
  have hStrict (v : E) (hv : v ∈ V) : h v ≠ 0 := by
    change v ∈ (basisCellVertices b : Set E) at hv
    rw [coe_basisCellVertices] at hv
    obtain ⟨i, rfl⟩ := hv
    change nodal b q (b i) ≠ 0
    rw [nodal_vertex]
    cases hi : σ i
    · exact ((hpos i).mpr hi).ne'
    · exact ((hneg i).mpr hi).ne
  have hG : IsExposed ℝ (convexHull ℝ (W : Set E)) (labelledAffineCutFace b h I onCut) := by
    rw [convexHull_affineCutVertices V h hStrict]
    exact labelledAffineCutFace_isExposed b h I onCut
  rw [exposed_face_eq_convexHull_vertices W hG, cut_vertices_eq_full_label_image b σ q hneg hpos]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, hx⟩
    exact ⟨l, (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hneg hpos I onCut l hl).mp hx, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    have hfull := cutFaceLabels_subset_full σ I onCut hl
    exact ⟨⟨l, hfull, rfl⟩,
      (cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hneg hpos I onCut l hfull).mpr hl⟩

/-- Every nonempty physical exposed face is realized by some such labels. -/
theorem exposed_affineCutFace_exists_label
    (b : AffineBasis (Fin (d + 1)) ℝ E) (h : E →ᵃ[ℝ] ℝ)
    (hnz : ∀ i, h (b i) ≠ 0) {G : Set E}
    (hG : IsExposed ℝ (affineCutBody (basisCellVertices b) h) G) (hGne : G.Nonempty) :
    ∃ (I : Finset (Fin (d + 1))) (onCut : Bool), G = labelledAffineCutFace b h I onCut := by
  obtain ⟨W, _, _, _, hAct⟩ := affineCutBody_exposed_face_active_coordinates b h hnz hG hGne
  let z := W.centroid ℝ id
  let I := Finset.univ.filter (fun i => b.coord i z ≠ 0)
  let onCut := decide (h z = 0)
  refine ⟨I, onCut, hAct.trans ?_⟩
  ext x
  change (x ∈ affineCutBody (basisCellVertices b) h ∧
      (∀ i, b.coord i z = 0 → b.coord i x = 0) ∧ (h z = 0 → h x = 0)) ↔
    ((x ∈ affineCutBody (basisCellVertices b) h ∧
      x ∈ convexHull ℝ (b '' (I : Set (Fin (d + 1))))) ∧ (onCut = true → h x = 0))
  rw [mem_vertex_face_iff]
  have hknown (hx : x ∈ affineCutBody (basisCellVertices b) h) : x ∈ convexHull ℝ (range b) := by
    rw [← coe_basisCellVertices]
    exact hx.1
  have hi (i : Fin (d + 1)) : i ∉ (I : Set (Fin (d + 1))) ↔ b.coord i z = 0 := by simp [I]
  have hz : onCut = true ↔ h z = 0 := by simp [onCut]
  constructor
  · rintro ⟨hx, hCoord, hCut⟩
    exact ⟨⟨hx, hknown hx, fun i hin => hCoord i ((hi i).mp hin)⟩, fun he => hCut (hz.mp he)⟩
  · rintro ⟨⟨hx, _, hCoord⟩, hCut⟩
    exact ⟨hx, fun i he => hCoord i ((hi i).mpr he), fun he => hCut (hz.mpr he)⟩

end RitzMain.Geometry.SmoothCut
