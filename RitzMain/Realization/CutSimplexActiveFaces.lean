import RitzMain.Realization.AffineCutBarycentric
import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Geometry.FaceClosedPolytopalCover
import Mathlib.Topology.Order.LeftRight

/-!
Classification of nonempty exposed faces by their active inequalities.
For the clipped simplex these are precisely its omitted barycentric
coordinates and the optional active clipping level. The witness is the
actual centroid of a finite vertex set of the face.
-/

noncomputable section
set_option autoImplicit false
open Set Finset Filter
open scoped BigOperators Classical Topology

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affine_centroid_eq_sum (W : Finset E) (hW : W.Nonempty) (ℓ : E →ᵃ[ℝ] ℝ) :
    ℓ (W.centroid ℝ id) = ∑ v ∈ W, W.centroidWeights ℝ v * ℓ v := by
  have hsum := W.sum_centroidWeights_eq_one_of_nonempty ℝ hW
  rw [Finset.centroid_def, W.map_affineCombination _ _ hsum ℓ,
    W.affineCombination_eq_linear_combination _ _ hsum]
  rfl

private theorem centroid_level_implies_constant_on_hull
    (W : Finset E) (hW : W.Nonempty) (ℓ : E →ᵃ[ℝ] ℝ) (c : ℝ)
    (hBound : ∀ v ∈ W, ℓ v ≤ c) (hActive : ℓ (W.centroid ℝ id) = c) :
    ∀ x ∈ convexHull ℝ (W : Set E), ℓ x = c := by
  have hsum := W.sum_centroidWeights_eq_one_of_nonempty ℝ hW
  have hp (v : E) : 0 < W.centroidWeights ℝ v := by
    rw [Finset.centroidWeights_apply]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hW))
  have hzero : ∑ v ∈ W, W.centroidWeights ℝ v * (c - ℓ v) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
      ← affine_centroid_eq_sum W hW ℓ, hActive, sub_self]
  have hWlevel (v : E) (hv : v ∈ W) : ℓ v = c := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u hu => mul_nonneg (hp u).le (sub_nonneg.mpr (hBound u hu)))).mp hzero v hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hp v).ne') |>.symm
  have heq : EqOn ℓ (AffineMap.const ℝ E c) (W : Set E) := hWlevel
  exact (AffineMap.eqOn_affineSpan heq).mono (convexHull_subset_affineSpan _)

/-- A nonempty exposed face of a finite vertex hull specified by finitely
many affine inequalities is the intersection of the levels active at a
centroid of that face. For the converse inclusion, extend the segment from
the candidate point through the centroid inside every inactive inequality. -/
theorem exposed_face_eq_active_affine_levels {ι : Type*} [Finite ι]
    (P : Set E) (V : Finset E) (hP : convexHull ℝ (V : Set E) = P)
    (ℓ : ι → E →ᵃ[ℝ] ℝ) (c : ι → ℝ) (hineq : P = {x | ∀ i, ℓ i x ≤ c i})
    {G : Set E} (hG : IsExposed ℝ P G) (hGne : G.Nonempty) :
    ∃ (W : Finset E) (_hW : W.Nonempty), convexHull ℝ (W : Set E) = G ∧
      W.centroid ℝ id ∈ G ∧
      G = {x ∈ P | ∀ i, ℓ i (W.centroid ℝ id) = c i → ℓ i x = c i} := by
  obtain ⟨W, hWgen⟩ := exposed_face_finite_vertex_hull ⟨V, hP⟩ hG
  have hW : W.Nonempty := by
    by_contra hw
    rw [Finset.not_nonempty_iff_eq_empty.mp hw] at hWgen
    have he : G = ∅ := by simpa using hWgen.symm
    rw [he] at hGne
    exact Set.not_nonempty_empty hGne
  let z := W.centroid ℝ id
  have hzG : z ∈ G := hWgen ▸ W.centroid_mem_convexHull (R := ℝ) hW
  have hBound (x : E) (hx : x ∈ P) (i : ι) : ℓ i x ≤ c i := by rw [hineq] at hx; exact hx i
  have hzP : z ∈ P := hG.subset hzG
  refine ⟨W, hW, hWgen, hzG, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hG.subset hx, fun i hi => ?_⟩
    have hxW : x ∈ convexHull ℝ (W : Set E) := hWgen.symm ▸ hx
    exact centroid_level_implies_constant_on_hull W hW (ℓ i) (c i)
      (fun v hv => hBound v (hG.subset (hWgen ▸ subset_convexHull ℝ _ hv)) i) hi x hxW
  · rintro ⟨hxP, hxActive⟩
    let y : ℝ → E := AffineMap.lineMap z x
    have hy (i : ι) (t : ℝ) : ℓ i (y t) = (1 - t) * ℓ i z + t * ℓ i x := by
      rw [show y t = AffineMap.lineMap z x t from rfl, (ℓ i).apply_lineMap,
        AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    have hNear (i : ι) : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ i (y t) ≤ c i := by
      by_cases hi : ℓ i z = c i
      · exact Eventually.of_forall fun t => by
          rw [hy, hi, hxActive i hi]
          nlinarith
      · have hstrict : ℓ i z < c i := (hBound z hzP i).lt_of_ne hi
        have hcont : Continuous (fun t : ℝ => (1 - t) * ℓ i z + t * ℓ i x) := by fun_prop
        have h0 : (1 - (0 : ℝ)) * ℓ i z + 0 * ℓ i x < c i := by simpa using hstrict
        filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const h0] with t ht
        rw [hy]
        exact ht.le
    obtain ⟨t, ht, hyt⟩ := (Filter.eventually_all.mpr hNear).exists_lt
    have hytP : y t ∈ P := hineq.symm ▸ hyt
    obtain ⟨L, hLevel, hL⟩ := exposing_functional_level_at hG hzG
    have hytL := hL (y t) hytP
    have hlinear : L (y t) = (1 - t) * L z + t * L x := by
      simp only [y, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
    rw [hlinear] at hytL
    have hxeq : L x = L z := by
      apply le_antisymm (hL x hxP)
      by_contra! hlt
      have hprod := mul_pos_of_neg_of_neg ht (sub_neg.mpr hlt)
      nlinarith only [hytL, hprod]
    rw [hLevel]
    exact ⟨hxP, hxeq⟩

variable {d : ℕ}

/-- In a genuine clipped simplex the only necessary constraints defining a
nonempty exposed face are its zero coordinates and, when active, its cut. -/
theorem affineCutBody_exposed_face_active_coordinates
    (b : AffineBasis (Fin (d + 1)) ℝ E) (h : E →ᵃ[ℝ] ℝ)
    (hnz : ∀ i, h (b i) ≠ 0) {G : Set E}
    (hG : IsExposed ℝ (affineCutBody (basisCellVertices b) h) G) (hGne : G.Nonempty) :
    ∃ (W : Finset E) (_hW : W.Nonempty), convexHull ℝ (W : Set E) = G ∧
      W.centroid ℝ id ∈ G ∧
      G = {x ∈ affineCutBody (basisCellVertices b) h |
        (∀ i, b.coord i (W.centroid ℝ id) = 0 → b.coord i x = 0) ∧
          (h (W.centroid ℝ id) = 0 → h x = 0)} := by
  let V := basisCellVertices b
  let P := affineCutBody V h
  let ℓ : Option (Fin (d + 1)) → E →ᵃ[ℝ] ℝ := fun i => i.elim h (fun j => -b.coord j)
  have hnzV (v : E) (hv : v ∈ V) : h v ≠ 0 := by
    change v ∈ (basisCellVertices b : Set E) at hv
    rw [coe_basisCellVertices] at hv
    obtain ⟨i, rfl⟩ := hv
    exact hnz i
  have hineq : P = {x | ∀ i, ℓ i x ≤ (0 : ℝ)} := by
    ext x
    change x ∈ affineCutBody (basisCellVertices b) h ↔ _
    rw [affineCutBody, coe_basisCellVertices, b.convexHull_eq_nonneg_coord]
    simp only [mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨hcoord, hlevel⟩ (_ | i)
      · exact hlevel
      · exact neg_nonpos.mpr (hcoord i)
    · intro hx
      exact ⟨fun i => neg_nonpos.mp (hx (some i)), hx none⟩
  obtain ⟨W, hW, hWgen, hzG, hAct⟩ := exposed_face_eq_active_affine_levels P
    (affineCutVertices V h) (convexHull_affineCutVertices V h hnzV) ℓ (fun _ => 0) hineq hG hGne
  refine ⟨W, hW, hWgen, hzG, hAct.trans ?_⟩
  ext x
  simp only [mem_setOf_eq]
  apply and_congr_right'
  constructor
  · intro hx
    exact ⟨fun i hi => neg_eq_zero.mp (hx (some i) (neg_eq_zero.mpr hi)), hx none⟩
  · rintro ⟨hcoord, hheight⟩ (_ | i)
    · exact hheight
    · exact fun hi => neg_eq_zero.mpr (hcoord i (neg_eq_zero.mp hi))

end RitzMain.Geometry.SmoothCut
