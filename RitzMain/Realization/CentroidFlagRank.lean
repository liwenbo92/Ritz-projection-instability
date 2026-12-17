import RitzMain.Realization.CutFaceLabels
import Mathlib.Data.Finset.Max

/-!
A strict chain of fixed face labels gives an affinely independent tuple of
actual face centroids. A supporting functional for the preceding face is
strict at the next centroid, since a positive centroid weight lies off the
preceding face. The largest nonzero coefficient excludes an affine relation.
-/

noncomputable section
set_option autoImplicit false
open Set Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation (nodal)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cutCentroid_eq_weighted_sum {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (p : ι → E) :
    S.centroid ℝ p = ∑ i ∈ S, S.centroidWeights ℝ i • p i := by
  rw [Finset.centroid_def, S.affineCombination_eq_linear_combination _ _
    (S.sum_centroidWeights_eq_one_of_nonempty ℝ hS)]

private theorem cutCentroid_mem_image_hull {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (p : ι → E) :
    S.centroid ℝ p ∈ convexHull ℝ (p '' (S : Set ι)) := by
  rw [cutCentroid_eq_weighted_sum S hS p]
  apply (convex_convexHull ℝ (p '' (S : Set ι))).sum_mem
  · exact fun _ _ => inv_nonneg.mpr (by positivity)
  · exact S.sum_centroidWeights_eq_one_of_nonempty ℝ hS
  · exact fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩

private theorem cutCentroid_linear_lt_of_exists {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (p : ι → E) (L : E →L[ℝ] ℝ) (a : ℝ)
    (hUpper : ∀ i ∈ S, L (p i) ≤ a) (hStrict : ∃ i ∈ S, L (p i) < a) :
    L (S.centroid ℝ p) < a := by
  have hp (i : ι) : 0 < S.centroidWeights ℝ i := by
    rw [Finset.centroidWeights_apply]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hS))
  rw [cutCentroid_eq_weighted_sum S hS, map_sum]
  simp only [map_smul, smul_eq_mul]
  calc
    _ < ∑ i ∈ S, S.centroidWeights ℝ i * a := by
      apply Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hUpper i hi) (hp i).le)
      obtain ⟨i, hi, hia⟩ := hStrict
      exact ⟨i, hi, mul_lt_mul_of_pos_left hia (hp i)⟩
    _ = a := by rw [← Finset.sum_mul, S.sum_centroidWeights_eq_one_of_nonempty ℝ hS, one_mul]

/-- If a functional is constant on all predecessors and separates the next
point, a maximal nonzero weight rules out every affine dependence. -/
theorem affineIndependent_of_predecessor_separation {n : ℕ} (p : Fin n → E)
    (hsep : ∀ j, ∃ (L : E →L[ℝ] ℝ) (a : ℝ),
      (∀ i < j, L (p i) = a) ∧ L (p j) ≠ a) : AffineIndependent ℝ p := by
  apply affineIndependent_iff.mpr
  intro S w hw0 hwP j hj
  by_contra hnj
  let T := S.filter (fun i => w i ≠ 0)
  have hT : T.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hnj⟩⟩
  let k := T.max' hT
  have hk : k ∈ T := Finset.max'_mem T hT
  have hkw : w k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hkS : k ∈ S := (Finset.mem_filter.mp hk).1
  obtain ⟨L, a, hprev, hnext⟩ := hsep k
  have hlin : ∑ i ∈ S, w i * L (p i) = 0 := by
    have h := congrArg L hwP
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h
  have hsum : ∑ i ∈ S, w i * (L (p i) - a) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw0, zero_mul, sub_zero, hlin]
  have hterm (i : Fin n) (hiS : i ∈ S) (hik : i ≠ k) : w i * (L (p i) - a) = 0 := by
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hiS, hi⟩
      have hlt : i < k := (Finset.le_max' T i hiT).lt_of_ne hik
      rw [hprev i hlt, sub_self, mul_zero]
  rw [Finset.sum_eq_single k hterm (fun hn => (hn hkS).elim)] at hsum
  exact hnext (sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hkw))

/-- A full flag is a finite tuple of face labels with nonempty strictly
nested actual label sets. Its validity depends only on the sign pattern. -/
def CutFaceFlag {d : ℕ} (σ : Fin (d + 1) → Bool) :=
  {F : Fin (d + 1) → Finset (Fin (d + 1)) × Bool //
    (∀ j, (cutFaceLabels σ (F j).1 (F j).2).Nonempty) ∧
      StrictMono (fun j => cutFaceLabels σ (F j).1 (F j).2)}

instance instFiniteCutFaceFlag {d : ℕ} (σ : Fin (d + 1) → Bool) : Finite (CutFaceFlag σ) := by
  unfold CutFaceFlag
  infer_instance

def cutFaceFlagPoints {d : ℕ} (σ : Fin (d + 1) → Bool) (F : CutFaceFlag σ)
    (p : Fin (d + 1) → E) (q : Fin (d + 1) → ℝ) (j : Fin (d + 1)) : E :=
  (cutFaceLabels σ (F.val j).1 (F.val j).2).centroid ℝ (cutLabelPoint p q)

variable {d : ℕ}

theorem cutFaceFlagPoints_mem_original_hull
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false)
    (F : CutFaceFlag σ) (j : Fin (d + 1)) : cutFaceFlagPoints σ F b q j ∈ convexHull ℝ (range b) := by
  have hc : cutFaceFlagPoints σ F b q j ∈ labelledAffineCutFace b (nodal b q) (F.val j).1 (F.val j).2 := by
    rw [labelledAffineCutFace_eq_hull b σ q hn hp]
    exact cutCentroid_mem_image_hull _ (F.property.1 j) _
  rw [← coe_basisCellVertices]
  exact hc.1.1.1

/-- For any strict sign pattern and actual simplex, every full labelled
face flag gives a full affine-independent physical centroid simplex. -/
theorem cutFaceFlagPoints_affineIndependent
    (b : AffineBasis (Fin (d + 1)) ℝ E) (σ : Fin (d + 1) → Bool) (q : Fin (d + 1) → ℝ)
    (hn : ∀ i, q i < 0 ↔ σ i = true) (hp : ∀ i, 0 < q i ↔ σ i = false)
    (F : CutFaceFlag σ) : AffineIndependent ℝ (cutFaceFlagPoints σ F b q) := by
  let h := nodal b q
  let P := affineCutBody (basisCellVertices b) h
  let G (j : Fin (d + 1)) := labelledAffineCutFace b h (F.val j).1 (F.val j).2
  let S (j : Fin (d + 1)) := cutFaceLabels σ (F.val j).1 (F.val j).2
  let p := cutLabelPoint (b : Fin (d + 1) → E) q
  let x := cutFaceFlagPoints σ F b q
  have hG (j : Fin (d + 1)) : G j = convexHull ℝ (p '' (S j : Set (CutVertexLabel (Fin (d + 1))))) :=
    labelledAffineCutFace_eq_hull b σ q hn hp (F.val j).1 (F.val j).2
  have hMem (j : Fin (d + 1)) : x j ∈ G j := by
    rw [hG j]
    exact cutCentroid_mem_image_hull _ (F.property.1 j) _
  have hsub (i j : Fin (d + 1)) (hij : i ≤ j) : G i ⊆ G j := by
    rw [hG i, hG j]
    exact convexHull_mono (Set.image_mono (F.property.2.monotone hij))
  have hLabel (j : Fin (d + 1)) (l : CutVertexLabel (Fin (d + 1)))
      (hl : l ∈ cutFaceLabels σ Finset.univ false) : p l ∈ G j ↔ l ∈ S j :=
    cutLabelPoint_mem_labelledAffineCutFace_iff b σ q hn hp (F.val j).1 (F.val j).2 l hl
  apply affineIndependent_of_predecessor_separation x
  intro j
  by_cases hj0 : j = 0
  · subst j
    exact ⟨0, 1, fun i hi => (Fin.not_lt_zero i hi).elim, zero_ne_one⟩
  · have hjv : j.val ≠ 0 := fun hval => hj0 (Fin.ext (by simpa using hval))
    let k : Fin (d + 1) := ⟨j.val - 1, by omega⟩
    have hkj : k < j := by change j.val - 1 < j.val; omega
    have hpred (i : Fin (d + 1)) (hij : i < j) : i ≤ k := by
      change i.val ≤ j.val - 1
      exact Nat.le_pred_of_lt hij
    have hExp : IsExposed ℝ P (G k) := labelledAffineCutFace_isExposed b h (F.val k).1 (F.val k).2
    have hPk : G j ⊆ P := fun _ hu => hu.1.1
    have hFace : IsExposed ℝ (G j) (G k) := by
      have h := isExposed_inter_restrict hExp hPk
      rwa [Set.inter_eq_left.mpr (hsub k j hkj.le)] at h
    obtain ⟨L, hLevel, hUpper⟩ := exposing_functional_level_at hFace (hMem k)
    have hPPoint (l : CutVertexLabel (Fin (d + 1))) (hl : l ∈ S j) : p l ∈ G j := by
      rw [hG j]
      exact subset_convexHull ℝ _ ⟨l, hl, rfl⟩
    obtain ⟨l, hl, hDel⟩ := Finset.ssubset_iff_exists_subset_erase.mp (F.property.2 hkj)
    have hln : l ∉ S k := fun h => (Finset.mem_erase.mp (hDel h)).1 rfl
    have hlfull := cutFaceLabels_subset_full σ (F.val j).1 (F.val j).2 hl
    have hOff : p l ∉ G k := fun hx => hln ((hLabel k l hlfull).mp hx)
    have hlt : L (p l) < L (x k) := by
      refine (hUpper (p l) (hPPoint l hl)).lt_of_ne ?_
      intro he
      apply hOff
      rw [hLevel]
      exact ⟨hPPoint l hl, he⟩
    refine ⟨L, L (x k), ?_, ?_⟩
    · intro i hi
      have hiF := hsub i k (hpred i hi) (hMem i)
      rw [hLevel] at hiF
      exact hiF.2
    · exact (cutCentroid_linear_lt_of_exists (S j) (F.property.1 j) p L (L (x k))
        (fun u hu => hUpper (p u) (hPPoint u hu)) ⟨l, hl, hlt⟩).ne

end RitzMain.Geometry.SmoothCut
