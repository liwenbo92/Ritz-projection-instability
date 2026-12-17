import RitzMain.Geometry.NormalizedHostCompactness
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-!
Exact clipping of a finite affine vertex hull with strict nonzero vertex
heights. The proof transports positive height mass to the opposite-sign
vertices, using nonnegative weights on the actual edge crossings.
-/

noncomputable section
set_option autoImplicit false
open Set Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.Collar (finite_hull_mem_iff_weights)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual cut point on the edge from a negative to a positive vertex. -/
def affineCutCrossing (h : E → ℝ) (u v : E) : E :=
  (h v / (h v - h u)) • u + ((-h u) / (h v - h u)) • v

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem affineCutCrossing_coeff_sum (h : E → ℝ) {u v : E} (hu : h u < 0) (hv : 0 < h v) :
    h v / (h v - h u) + (-h u) / (h v - h u) = 1 := by
  rw [← add_div]
  exact div_self (by linarith)

theorem affineCutCrossing_eq_lineMap (h : E → ℝ) {u v : E} (hu : h u < 0) (hv : 0 < h v) :
    affineCutCrossing h u v = AffineMap.lineMap u v ((-h u) / (h v - h u)) := by
  rw [affineCutCrossing, AffineMap.lineMap_apply_module]
  have hcoef : h v / (h v - h u) = 1 - (-h u) / (h v - h u) := by
    linarith [affineCutCrossing_coeff_sum h hu hv]
  rw [← hcoef]

theorem affineCutCrossing_mem_openSegment (h : E → ℝ) {u v : E} (hu : h u < 0) (hv : 0 < h v) :
    affineCutCrossing h u v ∈ openSegment ℝ u v := by
  refine ⟨h v / (h v - h u), (-h u) / (h v - h u), ?_, ?_,
    affineCutCrossing_coeff_sum h hu hv, rfl⟩
  · exact div_pos hv (by linarith)
  · exact div_pos (by linarith) (by linarith)

theorem affineCutCrossing_level (h : E →ᵃ[ℝ] ℝ) {u v : E} (hu : h u < 0) (hv : 0 < h v) :
    h (affineCutCrossing h u v) = 0 := by
  rw [affineCutCrossing_eq_lineMap h hu hv, h.apply_lineMap, AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  field_simp [show h v - h u ≠ 0 by linarith]
  ring

theorem affineCutCrossing_unique (h : E →ᵃ[ℝ] ℝ) {u v : E} (hu : h u < 0) (hv : 0 < h v) :
    segment ℝ u v ∩ {x | h x = 0} = {affineCutCrossing h u v} := by
  ext x
  constructor
  · rintro ⟨hx, hzero⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, _, rfl⟩ := hx
    change h (AffineMap.lineMap u v t) = 0 at hzero
    rw [h.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul] at hzero
    have ht : t = (-h u) / (h v - h u) := by
      apply (eq_div_iff (show h v - h u ≠ 0 by linarith)).mpr
      nlinarith only [hzero]
    rw [ht, ← affineCutCrossing_eq_lineMap h hu hv]
    exact mem_singleton _
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    exact ⟨openSegment_subset_segment ℝ u v (affineCutCrossing_mem_openSegment h hu hv),
      affineCutCrossing_level h hu hv⟩

/-- The retained vertices and the actual crossings of opposite-sign edges. -/
def affineCutVertices (V : Finset E) (h : E → ℝ) : Finset E :=
  V.filter (fun v => h v < 0) ∪
    (((V ×ˢ V).filter (fun p => h p.1 < 0 ∧ 0 < h p.2)).image
      (fun p => affineCutCrossing h p.1 p.2))

theorem mem_affineCutVertices_iff (V : Finset E) (h : E → ℝ) (x : E) :
    x ∈ affineCutVertices V h ↔ (x ∈ V ∧ h x < 0) ∨
      ∃ u ∈ V, ∃ v ∈ V, h u < 0 ∧ 0 < h v ∧ affineCutCrossing h u v = x := by
  simp only [affineCutVertices, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  constructor
  · rintro (h | ⟨u, v, ⟨⟨hu, hv⟩, hneg, hpos⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, v, hv, hneg, hpos, rfl⟩
  · rintro (h | ⟨u, hu, v, hv, hneg, hpos, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, v, ⟨⟨hu, hv⟩, hneg, hpos⟩, rfl⟩

def affineCutBody (V : Finset E) (h : E →ᵃ[ℝ] ℝ) : Set E :=
  convexHull ℝ (V : Set E) ∩ {x | h x ≤ 0}

theorem affineCutVertices_subset_body (V : Finset E) (h : E →ᵃ[ℝ] ℝ) :
    (affineCutVertices V h : Set E) ⊆ affineCutBody V h := by
  intro x hx
  rcases (mem_affineCutVertices_iff V h x).mp hx with ⟨hx, hneg⟩ | ⟨u, hu, v, hv, hneg, hpos, rfl⟩
  · exact ⟨subset_convexHull ℝ _ hx, hneg.le⟩
  · refine ⟨?_, (affineCutCrossing_level h hneg hpos).le⟩
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hv) (openSegment_subset_segment ℝ u v
        (affineCutCrossing_mem_openSegment h hneg hpos))

private theorem split_weighted_sum {ι F : Type*} [AddCommGroup F] [Module ℝ F]
    (N P : Finset ι) (w h : ι → ℝ) (f : ι → F)
    (hgap : ∀ i ∈ N, ∀ j ∈ P, h j - h i ≠ 0)
    {D U : ℝ} (hD : D = ∑ i ∈ N, w i * (-h i)) (hU : U = ∑ j ∈ P, w j * h j)
    (hD0 : D ≠ 0) :
    (∑ i ∈ N, (w i * (1 - U / D)) • f i) +
      (∑ i ∈ N, ∑ j ∈ P, (w i * w j * (h j - h i) / D) •
        ((h j / (h j - h i)) • f i + ((-h i) / (h j - h i)) • f j)) =
      (∑ i ∈ N, w i • f i) + (∑ j ∈ P, w j • f j) := by
  have hterm (i : ι) (hi : i ∈ N) (j : ι) (hj : j ∈ P) :
      (w i * w j * (h j - h i) / D) •
        ((h j / (h j - h i)) • f i + ((-h i) / (h j - h i)) • f j) =
      ((w i / D) * (w j * h j)) • f i + ((w j / D) * (w i * (-h i))) • f j := by
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      field_simp [hgap i hi j hj, hD0]
    · congr 1
      field_simp [hgap i hi j hj, hD0]
  have hsum : (∑ i ∈ N, ∑ j ∈ P, (w i * w j * (h j - h i) / D) •
        ((h j / (h j - h i)) • f i + ((-h i) / (h j - h i)) • f j)) =
      (∑ i ∈ N, ((w i / D) * U) • f i) + (∑ j ∈ P, ((w j / D) * D) • f j) := by
    calc
      _ = (∑ i ∈ N, ∑ j ∈ P, ((w i / D) * (w j * h j)) • f i) +
          (∑ i ∈ N, ∑ j ∈ P, ((w j / D) * (w i * (-h i))) • f j) := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hterm i hi j hj))
      _ = _ := by
        rw [Finset.sum_comm (s := N) (t := P)
          (f := fun i j => ((w j / D) * (w i * (-h i))) • f j)]
        congr 1
        · refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.sum_smul, ← Finset.mul_sum, ← hU]
        · refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.sum_smul, ← Finset.mul_sum, ← hD]
  rw [hsum, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← add_smul]
    congr 1
    ring
  · exact Finset.sum_congr rfl (fun j _ => by rw [div_mul_cancel₀ _ hD0])

set_option maxHeartbeats 600000 in
theorem convexHull_affineCutVertices (V : Finset E) (h : E →ᵃ[ℝ] ℝ)
    (hnz : ∀ v ∈ V, h v ≠ 0) : convexHull ℝ (affineCutVertices V h : Set E) = affineCutBody V h := by
  apply Set.Subset.antisymm
  · apply convexHull_min (affineCutVertices_subset_body V h)
    exact (convex_convexHull ℝ _).inter ((convex_Iic (0 : ℝ)).affine_preimage h)
  · rintro x ⟨hx, hxneg⟩
    change h x ≤ 0 at hxneg
    let v : V → E := Subtype.val
    have hv : range v = (V : Set E) := by
      ext y
      simp [v]
    rw [← hv, finite_hull_mem_iff_weights v x] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    let N : Finset V := Finset.univ.filter (fun i => h (v i) < 0)
    let P : Finset V := Finset.univ.filter (fun i => 0 < h (v i))
    have hN (i : V) : i ∈ N ↔ h (v i) < 0 := by simp [N]
    have hP (i : V) : i ∈ P ↔ 0 < h (v i) := by simp [P]
    have hdis : Disjoint N P := Finset.disjoint_left.mpr fun i hi hj =>
      (lt_asymm ((hN i).mp hi) ((hP i).mp hj))
    have hcov : N ∪ P = Finset.univ := by
      ext i
      simp only [Finset.mem_union, hN, hP, Finset.mem_univ, iff_true]
      exact (lt_or_gt_of_ne (hnz (v i) i.property))
    let D : ℝ := ∑ i ∈ N, w i * (-h (v i))
    let U : ℝ := ∑ j ∈ P, w j * h (v j)
    have hU0 : 0 ≤ U := Finset.sum_nonneg (fun j hj => mul_nonneg (hw0 j) ((hP j).mp hj).le)
    have hD0 : 0 ≤ D := Finset.sum_nonneg (fun i hi => mul_nonneg (hw0 i) (by linarith [(hN i).mp hi]))
    have hheight : h x = (∑ i, w i * h (v i)) := by
      rw [← hwx, ← Finset.univ.affineCombination_eq_linear_combination v w hw1,
        Finset.univ.map_affineCombination _ _ hw1 h,
        Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
      rfl
    have hUle : U ≤ D := by
      have heq : h x = -D + U := by
        rw [hheight, ← hcov, Finset.sum_union hdis]
        simp only [D, U, mul_neg, Finset.sum_neg_distrib, neg_neg]
      linarith
    have hDpos : 0 < D := by
      by_contra hnot
      have hDz : D = 0 := le_antisymm (le_of_not_gt hnot) hD0
      have hUz : U = 0 := le_antisymm (hUle.trans hDz.le) hU0
      have hW (i : V) : w i = 0 := by
        rcases lt_or_gt_of_ne (hnz (v i) i.property) with hi | hi
        · have hsingle : w i * (-h (v i)) ≤ D := Finset.single_le_sum (f := fun k : V => w k * (-h (v k)))
            (fun k hk => mul_nonneg (hw0 k) (by linarith [(hN k).mp hk])) ((hN i).mpr hi)
          exact (mul_eq_zero.mp (le_antisymm (hsingle.trans hDz.le)
            (mul_nonneg (hw0 i) (by linarith)))).resolve_right (by linarith)
        · have hsingle : w i * h (v i) ≤ U := Finset.single_le_sum
            (fun k hk => mul_nonneg (hw0 k) ((hP k).mp hk).le) ((hP i).mpr hi)
          exact (mul_eq_zero.mp (le_antisymm (hsingle.trans hUz.le)
            (mul_nonneg (hw0 i) hi.le))).resolve_right hi.ne'
      simp [hW] at hw1
    let a : V → ℝ := fun i => w i * (1 - U / D)
    let m : V × V → ℝ := fun p => w p.1 * w p.2 * (h (v p.2) - h (v p.1)) / D
    let z : V ⊕ (V × V) → E := Sum.elim v (fun p => affineCutCrossing h (v p.1) (v p.2))
    let weights : V ⊕ (V × V) → ℝ := Sum.elim a m
    let T := N.disjSum (N ×ˢ P)
    have hgap (i : V) (hi : i ∈ N) (j : V) (hj : j ∈ P) : h (v j) - h (v i) ≠ 0 :=
      ne_of_gt (by linarith [(hN i).mp hi, (hP j).mp hj])
    have hM (i : V) (hi : i ∈ N) (j : V) (hj : j ∈ P) : 0 ≤ m (i, j) :=
      div_nonneg (mul_nonneg (mul_nonneg (hw0 i) (hw0 j))
        (by linarith [(hN i).mp hi, (hP j).mp hj])) hDpos.le
    have hW0 (k : V ⊕ (V × V)) (hk : k ∈ T) : 0 ≤ weights k := by
      cases k with
      | inl i => exact mul_nonneg (hw0 i) (sub_nonneg.mpr ((div_le_iff₀ hDpos).mpr (by simpa using hUle)))
      | inr p =>
        have hnp : p.1 ∈ N ∧ p.2 ∈ P := by simpa [T] using hk
        exact hM p.1 hnp.1 p.2 hnp.2
    have hz (k : V ⊕ (V × V)) (hk : k ∈ T) :
        z k ∈ (affineCutVertices V h : Set E) := by
      apply (mem_affineCutVertices_iff V h _).mpr
      cases k with
      | inl i =>
        have hi : i ∈ N := by simpa [T] using hk
        exact Or.inl ⟨i.property, (hN i).mp hi⟩
      | inr p =>
        have hnp : p.1 ∈ N ∧ p.2 ∈ P := by simpa [T] using hk
        exact Or.inr ⟨v p.1, p.1.property, v p.2, p.2.property, (hN _).mp hnp.1, (hP _).mp hnp.2, rfl⟩
    have hW1 : ∑ k ∈ T, weights k = 1 := by
      have hs := split_weighted_sum N P w (fun i => h (v i)) (fun _ => (1 : ℝ)) hgap rfl rfl hDpos.ne'
      simp only [smul_eq_mul, mul_one] at hs
      calc
        _ = (∑ i ∈ N, a i) + ∑ i ∈ N, ∑ j ∈ P, m (i, j) := by
          simp [T, weights, Finset.sum_product]
        _ = (∑ i ∈ N, w i) + (∑ j ∈ P, w j) := by
          refine (Eq.trans ?_ hs)
          apply congrArg ((∑ i ∈ N, a i) + ·)
          exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            change m (i, j) = m (i, j) * _
            rw [affineCutCrossing_coeff_sum h ((hN i).mp hi) ((hP j).mp hj), mul_one]
        _ = 1 := by rw [← Finset.sum_union hdis, hcov, hw1]
    have hWx : ∑ k ∈ T, weights k • z k = x := by
      calc
        _ = (∑ i ∈ N, a i • v i) + ∑ i ∈ N, ∑ j ∈ P, m (i, j) • affineCutCrossing h (v i) (v j) := by
          simp [T, z, weights, Finset.sum_product]
        _ = (∑ i ∈ N, w i • v i) + (∑ j ∈ P, w j • v j) :=
          split_weighted_sum N P w (fun i => h (v i)) v hgap rfl rfl hDpos.ne'
        _ = x := by rw [← Finset.sum_union hdis, hcov, hwx]
    exact hWx ▸ (convex_convexHull ℝ (affineCutVertices V h : Set E)).sum_mem hW0 hW1
      (fun k hk => subset_convexHull ℝ _ (hz k hk))

end RitzMain.Geometry.SmoothCut
