import RitzMain.Realization.AffineCutBarycentric
import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Geometry.FaceClosedPolytopalCover

/-!
Opposite-sign crossings lie strictly on their original edges. A genuine
shared original vertex face therefore receives the same cut vertices from
either side, and the common clipped body is exposed in both clipped cells.
-/

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem affineCutCrossing_coeff_lower (h : E → ℝ) {u v : E} (hu : h u < 0) (hv : 0 < h v)
    {δ B : ℝ} (hδ : 0 < δ) (huδ : δ ≤ |h u|) (hvδ : δ ≤ |h v|)
    (huB : |h u| ≤ B) (hvB : |h v| ≤ B) :
    0 < δ / (2 * B) ∧ δ / (2 * B) ≤ h v / (h v - h u) ∧
      δ / (2 * B) ≤ (-h u) / (h v - h u) := by
  rw [abs_of_neg hu] at huδ huB
  rw [abs_of_pos hv] at hvδ hvB
  have hd : 0 < h v - h u := by linarith
  have hdB : h v - h u ≤ 2 * B := by linarith
  have hl : δ / (2 * B) ≤ δ / (h v - h u) := div_le_div_of_nonneg_left hδ.le hd hdB
  exact ⟨div_pos hδ (hd.trans_le hdB),
    hl.trans (div_le_div_of_nonneg_right hvδ hd.le), hl.trans (div_le_div_of_nonneg_right huδ hd.le)⟩

variable {d : ℕ}

/-- The coefficients at the two endpoints are both positive and all other
barycentric coordinates vanish. This determines every original face trace. -/
theorem affineCutCrossing_mem_vertex_face_iff
    (b : AffineBasis (Fin (d + 1)) ℝ E) (I : Set (Fin (d + 1)))
    (h : E → ℝ) {i j : Fin (d + 1)} (hi : h (b i) < 0) (hj : 0 < h (b j)) :
    affineCutCrossing h (b i) (b j) ∈ convexHull ℝ (b '' I) ↔ i ∈ I ∧ j ∈ I := by
  have hij : i ≠ j := by rintro rfl; exact (lt_asymm hi hj)
  have hgap : 0 < h (b j) - h (b i) := by linarith
  have hformula (k : Fin (d + 1)) :
      b.coord k (affineCutCrossing h (b i) (b j)) =
      (h (b j) / (h (b j) - h (b i))) * b.coord k (b i) +
        ((-h (b i)) / (h (b j) - h (b i))) * b.coord k (b j) := by
    rw [affineCutCrossing_eq_lineMap h hi hj, (b.coord k).apply_lineMap,
      AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    have heq : 1 - (-h (b i)) / (h (b j) - h (b i)) =
        h (b j) / (h (b j) - h (b i)) := by linarith [affineCutCrossing_coeff_sum h hi hj]
    rw [heq]
  constructor
  · intro hx
    constructor
    · by_contra hni
      have hz := coord_eq_zero_on_vertex_face b I hx hni
      rw [hformula, b.coord_apply_eq, b.coord_apply_ne hij, mul_one, mul_zero, add_zero] at hz
      exact (div_pos hj hgap).ne' hz
    · by_contra hnj
      have hz := coord_eq_zero_on_vertex_face b I hx hnj
      rw [hformula, b.coord_apply_eq, b.coord_apply_ne (Ne.symm hij), mul_one, mul_zero, zero_add] at hz
      exact (div_pos (neg_pos.mpr hi) hgap).ne' hz
  · rintro ⟨hiI, hjI⟩
    exact (convex_convexHull ℝ (b '' I)).segment_subset
      (subset_convexHull ℝ _ ⟨i, hiI, rfl⟩) (subset_convexHull ℝ _ ⟨j, hjI, rfl⟩)
      (openSegment_subset_segment ℝ _ _ (affineCutCrossing_mem_openSegment h hi hj))

private theorem basis_vertex_mem_vertex_face_iff
    (b : AffineBasis (Fin (d + 1)) ℝ E) (I : Set (Fin (d + 1))) (i : Fin (d + 1)) :
    b i ∈ convexHull ℝ (b '' I) ↔ i ∈ I := by
  constructor
  · intro h
    by_contra hi
    have hz := coord_eq_zero_on_vertex_face b I h hi
    rw [b.coord_apply_eq] at hz
    exact one_ne_zero hz
  · intro hi
    exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

theorem affineCutVertices_restrict_vertex_face
    (b : AffineBasis (Fin (d + 1)) ℝ E) (S : Finset E) (hS : S ⊆ basisCellVertices b)
    (h : E → ℝ) :
    (affineCutVertices (basisCellVertices b) h).filter
        (fun x => x ∈ convexHull ℝ (S : Set E)) = affineCutVertices S h := by
  let I : Set (Fin (d + 1)) := {i | b i ∈ S}
  have hI : b '' I = (S : Set E) := simplex_finset_vertex_face_image b S hS
  have hb (v : E) (hv : v ∈ basisCellVertices b) : ∃ i, b i = v := by
    change v ∈ (basisCellVertices b : Set E) at hv
    rw [coe_basisCellVertices] at hv
    exact hv
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hxS⟩
    rw [← hI] at hxS
    apply (mem_affineCutVertices_iff S h x).mpr
    rcases (mem_affineCutVertices_iff (basisCellVertices b) h x).mp hx with
        ⟨hx, hn⟩ | ⟨u, hu, v, hv, hun, hvp, rfl⟩
    · obtain ⟨i, rfl⟩ := hb x hx
      exact Or.inl ⟨(basis_vertex_mem_vertex_face_iff b I i).mp hxS, hn⟩
    · obtain ⟨i, rfl⟩ := hb u hu
      obtain ⟨j, rfl⟩ := hb v hv
      have hEnds := (affineCutCrossing_mem_vertex_face_iff b I h hun hvp).mp hxS
      exact Or.inr ⟨b i, hEnds.1, b j, hEnds.2, hun, hvp, rfl⟩
  · intro hx
    have hbody (u : E) (hu : u ∈ S) : u ∈ convexHull ℝ (S : Set E) := subset_convexHull ℝ _ hu
    rcases (mem_affineCutVertices_iff S h x).mp hx with
        ⟨hx, hn⟩ | ⟨u, hu, v, hv, hun, hvp, rfl⟩
    · exact ⟨(mem_affineCutVertices_iff _ h x).mpr (Or.inl ⟨hS hx, hn⟩), hbody x hx⟩
    · refine ⟨(mem_affineCutVertices_iff _ h _).mpr
          (Or.inr ⟨u, hS hu, v, hS hv, hun, hvp, rfl⟩), ?_⟩
      exact (convex_convexHull ℝ _).segment_subset (hbody u hu) (hbody v hv)
        (openSegment_subset_segment ℝ _ _ (affineCutCrossing_mem_openSegment h hun hvp))

theorem affineCutVertices_eq_of_eqOn (S : Finset E) {h g : E → ℝ}
    (hS : ∀ x ∈ S, h x = g x) : affineCutVertices S h = affineCutVertices S g := by
  have hdir {f k : E → ℝ} (hfk : ∀ x ∈ S, f x = k x) :
      affineCutVertices S f ⊆ affineCutVertices S k := by
    intro x hx
    apply (mem_affineCutVertices_iff S k x).mpr
    rcases (mem_affineCutVertices_iff S f x).mp hx with
      ⟨hx, hn⟩ | ⟨u, hu, v, hv, hun, hvp, rfl⟩
    · exact Or.inl ⟨hx, hfk x hx ▸ hn⟩
    · refine Or.inr ⟨u, hu, v, hv, hfk u hu ▸ hun, hfk v hv ▸ hvp, ?_⟩
      simp only [affineCutCrossing, hfk u hu, hfk v hv]
  exact Finset.Subset.antisymm (hdir hS) (hdir fun x hx => (hS x hx).symm)

theorem affine_eqOn_hull_of_eqOn_vertices (S : Finset E) {h g : E →ᵃ[ℝ] ℝ}
    (hS : ∀ x ∈ S, h x = g x) : EqOn h g (convexHull ℝ (S : Set E)) :=
  (AffineMap.eqOn_affineSpan (show EqOn h g (S : Set E) from hS)).mono (convexHull_subset_affineSpan _)

theorem affineCutBody_restrict_vertex_face (V S : Finset E) (hS : S ⊆ V) (h : E →ᵃ[ℝ] ℝ) :
    affineCutBody V h ∩ convexHull ℝ (S : Set E) = affineCutBody S h := by
  ext x
  have hsub : convexHull ℝ (S : Set E) ⊆ convexHull ℝ (V : Set E) := convexHull_mono hS
  constructor
  · exact fun hx => ⟨hx.2, hx.1.2⟩
  · exact fun hx => ⟨⟨hsub hx.1, hx.2⟩, hx.1⟩

/-- The exact intersection after clipping comes from the actual original
shared face and equality of the assigned heights on its vertices. -/
theorem affineCutBody_inter_of_shared_face
    (K : _root_.Geometry.SimplicialComplex ℝ E) {V W : Finset E}
    (hV : V ∈ K.faces) (hW : W ∈ K.faces) (h g : E →ᵃ[ℝ] ℝ)
    (hAgree : ∀ x ∈ V ∩ W, h x = g x) :
    affineCutBody V h ∩ affineCutBody W g = affineCutBody (V ∩ W) h := by
  have heq : convexHull ℝ (V : Set E) ∩ convexHull ℝ (W : Set E) =
      convexHull ℝ ((V ∩ W : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.convexHull_inter_convexHull hV hW
  have hfun := affine_eqOn_hull_of_eqOn_vertices (V ∩ W) hAgree
  ext x
  constructor
  · rintro ⟨hxV, hxW⟩
    exact ⟨heq ▸ ⟨hxV.1, hxW.1⟩, hxV.2⟩
  · intro hx
    have hxVW : x ∈ convexHull ℝ (V : Set E) ∩ convexHull ℝ (W : Set E) := heq.symm ▸ hx.1
    have hxneg : g x ≤ 0 := (hfun hx.1) ▸ hx.2
    exact ⟨⟨hxVW.1, hx.2⟩, ⟨hxVW.2, hxneg⟩⟩

/-- The pairwise shared clipped face is exposed from both actual top cells.
Their exact cut vertex traces are identical on the original shared hull. -/
theorem actual_affineCut_simplex_compatibility
    (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b c : AffineBasis (Fin (d + 1)) ℝ E)
    (hb : basisCellVertices b ∈ K.faces) (hc : basisCellVertices c ∈ K.faces)
    (h g : E →ᵃ[ℝ] ℝ) (hAgree : ∀ x ∈ basisCellVertices b ∩ basisCellVertices c, h x = g x) :
    let V := basisCellVertices b
    let W := basisCellVertices c
    let S := V ∩ W
    let F := convexHull ℝ (S : Set E)
    affineCutBody V h ∩ affineCutBody W g = affineCutBody S h ∧
      IsExposed ℝ (affineCutBody V h) (affineCutBody V h ∩ affineCutBody W g) ∧
      IsExposed ℝ (affineCutBody W g) (affineCutBody V h ∩ affineCutBody W g) ∧
      (affineCutVertices V h).filter (fun x => x ∈ F) = affineCutVertices S h ∧
      (affineCutVertices W g).filter (fun x => x ∈ F) = affineCutVertices S h := by
  dsimp only
  let V := basisCellVertices b
  let W := basisCellVertices c
  let S := V ∩ W
  let F := convexHull ℝ (S : Set E)
  have hsV : S ⊆ V := Finset.inter_subset_left
  have hsW : S ⊆ W := Finset.inter_subset_right
  have htr := affineCutBody_inter_of_shared_face K hb hc h g hAgree
  have hside (f : E →ᵃ[ℝ] ℝ) (a : AffineBasis (Fin (d + 1)) ℝ E) (hs : S ⊆ basisCellVertices a) :
      IsExposed ℝ (affineCutBody (basisCellVertices a) f) (affineCutBody S f) := by
    have hF := simplex_finset_vertex_face_isExposed a S hs
    have hsub : affineCutBody (basisCellVertices a) f ⊆ convexHull ℝ (range a) := by
      rw [← coe_basisCellVertices]
      exact inter_subset_left
    have hre := isExposed_inter_restrict hF hsub
    rw [inter_comm, affineCutBody_restrict_vertex_face _ S hs f] at hre
    exact hre
  have hbody : affineCutBody S h = affineCutBody S g := by
    ext x
    have he := affine_eqOn_hull_of_eqOn_vertices S hAgree
    change (x ∈ F ∧ h x ≤ 0) ↔ (x ∈ F ∧ g x ≤ 0)
    exact ⟨fun hx => ⟨hx.1, he hx.1 ▸ hx.2⟩, fun hx => ⟨hx.1, (he hx.1).symm ▸ hx.2⟩⟩
  rw [htr]
  refine ⟨rfl, hside h b hsV, ?_, affineCutVertices_restrict_vertex_face b S hsV h,
    (affineCutVertices_restrict_vertex_face c S hsW g).trans (affineCutVertices_eq_of_eqOn S hAgree).symm⟩
  change IsExposed ℝ (affineCutBody W g) (affineCutBody S h)
  rw [hbody]
  exact hside g c hsW

end RitzMain.Geometry.SmoothCut
