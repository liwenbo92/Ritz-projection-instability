import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
Actual finite vertices for a closed-halfspace cut of a finite convex hull.
The cut vertices are original vertices below the cut together with all
strict low/high pair crossings. Compact convex separation and a finite
scalar multiplier argument prove that these generate the entire cut.
Empty cuts, lower-dimensional cuts and arbitrary real coordinates are included.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual intersection of a strict low/high segment with the cut level.
The expression is total; the crossing hypotheses are used by its theorems. -/
def halfspaceCrossingPoint (l : E →L[ℝ] ℝ) (c : ℝ) (u v : E) : E :=
  ((l v - c) / (l v - l u)) • u + ((c - l u) / (l v - l u)) • v

theorem halfspaceCrossingPoint_mem_convexHull (V : Finset E) (l : E →L[ℝ] ℝ) (c : ℝ)
    {u v : E} (hu : u ∈ V) (hv : v ∈ V) (hlu : l u < c) (hlv : c < l v) :
    halfspaceCrossingPoint l c u v ∈ convexHull ℝ (V : Set E) := by
  have hd : 0 < l v - l u := by linarith
  have hab : (l v - c) / (l v - l u) + (c - l u) / (l v - l u) = 1 := by
    field_simp [ne_of_gt hd]
    ring
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
    (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le) hab

theorem halfspaceCrossingPoint_level (l : E →L[ℝ] ℝ) (c : ℝ) {u v : E}
    (hlu : l u < c) (hlv : c < l v) : l (halfspaceCrossingPoint l c u v) = c := by
  have hd : l v - l u ≠ 0 := ne_of_gt (by linarith : 0 < l v - l u)
  simp only [halfspaceCrossingPoint, map_add, map_smul, smul_eq_mul]
  field_simp [hd]
  ring

/-- This finite set is constructed from the actual original vertices and
actual edge crossings. No supplied clipping or finite-hull witness is used. -/
def halfspaceCutVertices (V : Finset E) (l : E →L[ℝ] ℝ) (c : ℝ) : Finset E :=
  V.filter (fun v => l v ≤ c) ∪
    (((V ×ˢ V).filter (fun p => l p.1 < c ∧ c < l p.2)).image
      (fun p => halfspaceCrossingPoint l c p.1 p.2))

theorem halfspaceCutVertices_subset (V : Finset E) (l : E →L[ℝ] ℝ) (c : ℝ) :
    (halfspaceCutVertices V l c : Set E) ⊆
      convexHull ℝ (V : Set E) ∩ {x | l x ≤ c} := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨hxV, hxl⟩ := Finset.mem_filter.mp hx
    exact ⟨subset_convexHull ℝ _ hxV, hxl⟩
  · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨huvV, hlu, hlv⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huvV
    exact ⟨halfspaceCrossingPoint_mem_convexHull V l c hu hv hlu hlv,
      (halfspaceCrossingPoint_level l c hlu hlv).le⟩

/-- Bounds at the actual inside vertices and crossing points produce one
nonnegative halfspace multiplier valid on every original vertex. -/
theorem exists_nonneg_cut_multiplier (V : Finset E) (l L : E →L[ℝ] ℝ) (c e : ℝ)
    (hinside : ∀ v ∈ V, l v ≤ c → L v ≤ e)
    (hcross : ∀ u ∈ V, l u < c → ∀ v ∈ V, c < l v →
      L (halfspaceCrossingPoint l c u v) ≤ e) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ v ∈ V, L v - e ≤ t * (l v - c) := by
  let A := V.filter (fun v => l v < c)
  by_cases hA : A.Nonempty
  · obtain ⟨u, huA, hmin⟩ := A.exists_min_image (fun v => (e - L v) / (c - l v)) hA
    obtain ⟨hu, hlu⟩ := Finset.mem_filter.mp huA
    let t := (e - L u) / (c - l u)
    have hdu : 0 < c - l u := by linarith
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hinside u hu hlu.le)) hdu.le
    have hteq : t * (c - l u) = e - L u := by
      dsimp [t]
      exact div_mul_cancel₀ _ (ne_of_gt hdu)
    refine ⟨t, ht, ?_⟩
    intro v hv
    by_cases hlv : l v < c
    · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv, hlv⟩
      have hratio : t ≤ (e - L v) / (c - l v) := hmin v hvA
      have hmul := (le_div_iff₀ (by linarith : 0 < c - l v)).mp hratio
      nlinarith
    · by_cases hveq : l v = c
      · have hvL := hinside v hv hveq.le
        rw [hveq]
        nlinarith
      · have hvhigh : c < l v := lt_of_le_of_ne (le_of_not_gt hlv) (Ne.symm hveq)
        have hd : 0 < l v - l u := by linarith
        have hz := hcross u hu hlu v hv hvhigh
        have hzdiv : ((l v - c) * L u + (c - l u) * L v) / (l v - l u) ≤ e := by
          simpa only [halfspaceCrossingPoint, map_add, map_smul, smul_eq_mul,
            div_mul_eq_mul_div, ← add_div] using hz
        have hzmul := (div_le_iff₀ hd).mp hzdiv
        have hbound : (c - l u) * (L v - e) ≤ (l v - c) * (e - L u) := by
          nlinarith
        rw [← hteq] at hbound
        have hcancel : (c - l u) * (L v - e) ≤ (c - l u) * (t * (l v - c)) := by
          nlinarith [hbound]
        exact (mul_le_mul_iff_right₀ hdu).mp hcancel
  · let t : ℝ := ∑ v ∈ V, |(L v - e) / (l v - c)|
    have ht : 0 ≤ t := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨t, ht, ?_⟩
    intro v hv
    have hlv : c ≤ l v := by
      by_contra hnot
      have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv, by linarith⟩
      exact hA ⟨v, hvA⟩
    by_cases hveq : l v = c
    · have hvL := hinside v hv hveq.le
      rw [hveq]
      nlinarith
    · have hvhigh : 0 < l v - c := sub_pos.mpr (lt_of_le_of_ne hlv (Ne.symm hveq))
      have hsingle : |(L v - e) / (l v - c)| ≤ t := by
        dsimp [t]
        exact Finset.single_le_sum (fun w _ => abs_nonneg ((L w - e) / (l w - c))) hv
      have hratio : (L v - e) / (l v - c) ≤ t := (le_abs_self _).trans hsingle
      exact (div_le_iff₀ hvhigh).mp hratio

/-- Equality with the convex hull of the explicit finite set proves actual
closed-halfspace clipping, even for empty or lower-dimensional cuts. -/
theorem convexHull_halfspaceCutVertices (V : Finset E) (l : E →L[ℝ] ℝ) (c : ℝ) :
    convexHull ℝ (halfspaceCutVertices V l c : Set E) =
      convexHull ℝ (V : Set E) ∩ {x | l x ≤ c} := by
  apply Subset.antisymm
  · exact convexHull_min (halfspaceCutVertices_subset V l c)
      ((convex_convexHull ℝ _).inter ((convex_Iic c).linear_preimage l.toLinearMap))
  · rintro x ⟨hxV, hxl⟩
    by_contra hx
    obtain ⟨L, e, hsep, hxsep⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (halfspaceCutVertices V l c : Set E))
      ((halfspaceCutVertices V l c).finite_toSet.isCompact_convexHull ℝ).isClosed hx
    have hinside : ∀ v ∈ V, l v ≤ c → L v ≤ e := by
      intro v hv hlv
      apply (hsep v _).le
      exact subset_convexHull ℝ _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hlv⟩))
    have hcross : ∀ u ∈ V, l u < c → ∀ v ∈ V, c < l v →
        L (halfspaceCrossingPoint l c u v) ≤ e := by
      intro u hu hlu v hv hlv
      apply (hsep _ _).le
      apply subset_convexHull ℝ _
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hlu, hlv⟩, rfl⟩
    obtain ⟨t, ht, hbound⟩ := exists_nonneg_cut_multiplier V l L c e hinside hcross
    let R : E →L[ℝ] ℝ := L - t • l
    have hR : convexHull ℝ (V : Set E) ⊆ {y | R y ≤ e - t * c} := by
      apply convexHull_min _ ((convex_Iic (e - t * c)).linear_preimage R.toLinearMap)
      intro v hv
      change L v - t * l v ≤ e - t * c
      nlinarith [hbound v hv]
    have hxR := hR hxV
    change L x - t * l x ≤ e - t * c at hxR
    have htl := mul_le_mul_of_nonneg_left hxl ht
    linarith

theorem exists_finite_convexHull_inter_halfspace (V : Finset E) (l : E →L[ℝ] ℝ) (c : ℝ) :
    ∃ W : Finset E, convexHull ℝ (W : Set E) =
      convexHull ℝ (V : Set E) ∩ {x | l x ≤ c} :=
  ⟨halfspaceCutVertices V l c, convexHull_halfspaceCutVertices V l c⟩

theorem finite_vertex_hull_inter_halfspace {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (l : E →L[ℝ] ℝ) (c : ℝ) :
    ∃ W : Finset E, convexHull ℝ (W : Set E) = P ∩ {x | l x ≤ c} := by
  obtain ⟨V, rfl⟩ := hpoly
  exact exists_finite_convexHull_inter_halfspace V l c

end
end RitzMain.Geometry.Collar
