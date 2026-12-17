import RitzMain.Realization.ActualCutFlagGeometry
import RitzMain.Geometry.PhysicalSimilarityInradius

/-!
The actual normalized Euclidean host family supplies the compactness input
from physical diameter and inradius bounds. Positive similarities transfer
those output bounds back to physical scale.
-/

noncomputable section
set_option autoImplicit false
open Set Metric Finset
open scoped BigOperators Classical

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation (nodal)

abbrev CutEuclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem exists_uniform_centered_actual_cut_centroid_geometry
    (d : ℕ) [NeZero d] (Bdiam r₀ δ Bheight : ℝ) (hBdiam : 0 < Bdiam) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδB : δ ≤ Bheight) :
    ∃ r : ℝ, 0 < r ∧
      ∀ b : AffineBasis (Fin (d + 1)) ℝ (CutEuclidean d),
        (∑ i, b i) = 0 → diam (convexHull ℝ (range b)) ≤ Bdiam →
          r₀ ≤ physicalInradius (convexHull ℝ (range b)) →
          CutTupleGeometry r (2 * Bdiam) (b : Fin (d + 1) → CutEuclidean d) ∧
          ∀ q : Fin (d + 1) → ℝ,
            ((∀ i, δ ≤ |q i| ∧ |q i| ≤ Bheight) ∨ (∀ i, q i < 0)) →
            ∀ G : Fin (d + 1) → Set (CutEuclidean d), StrictMono G → (∀ j, (G j).Nonempty) →
              (∀ j, IsExposed ℝ (affineCutBody (basisCellVertices b) (nodal b q)) (G j)) →
              CutTupleGeometry r (2 * Bdiam) (fun j => canonicalCutFaceCentroid (G j)) := by
  let τ := r₀ / (2 * (d + 1 : ℝ))
  let K := centeredBallHostFamily d Bdiam τ
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hKdiam : ∀ p ∈ K, diam (convexHull ℝ (range p)) ≤ 2 * Bdiam := by
    intro p hp
    have hV : range p ⊆ closedBall (0 : CutEuclidean d) Bdiam := by
      rintro _ ⟨i, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact (norm_le_pi_norm p i).trans hp.2.1
    have h := Metric.diam_mono (convexHull_min hV (convex_closedBall _ _))
      (isBounded_closedBall (x := (0 : CutEuclidean d)) (r := Bdiam))
    simpa only [Metric.diam_closedBall_eq _ hBdiam.le] using h
  obtain ⟨r, hr, hUncut, hFlags⟩ := exists_uniform_actual_cut_centroid_geometry
    (E := CutEuclidean d) finrank_euclideanSpace_fin K (isCompact_centeredBallHostFamily d Bdiam τ)
    (fun p hp => centeredBallHostFamily_affineIndependent d Bdiam τ hτ hp)
    (2 * Bdiam) (by positivity) hKdiam δ Bheight hδ hδB
  refine ⟨r, hr, fun b hCenter hDiam hRadius => ?_⟩
  have hb : (b : Fin (d + 1) → CutEuclidean d) ∈ K :=
    controlled_host_mem_centeredBallHostFamily Bdiam r₀ hr₀ b hCenter hDiam hRadius
  exact ⟨hUncut b hb, hFlags b hb⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Literal scaling of the physical diameter and inradius from a normalized
flag hull, with the same shape constant. -/
theorem cutTupleGeometry_similarity_bounds {d : ℕ} (p : Fin (d + 1) → E) {r B : ℝ}
    (hr : 0 < r) (hp : CutTupleGeometry r B p) (c : E) (H : ℝ) (hH : 0 < H) :
    let S := (fun x : E => c + H • x) '' convexHull ℝ (range p)
    (2 * r) * H ≤ diam S ∧ diam S ≤ B * H ∧ r * H ≤ physicalInradius S ∧
      diam S / physicalInradius S ≤ B / r := by
  dsimp only
  let T := convexHull ℝ (range p)
  have hne : T.Nonempty := ⟨p 0, subset_convexHull ℝ _ (mem_range_self 0)⟩
  have hbounded : Bornology.IsBounded T := ((finite_range p).isCompact_convexHull ℝ).isBounded
  have hpos : 0 < physicalInradius T := hr.trans_le hp.2.2.2.1
  have hratio := (physical_shape_ratio_similarity hne hbounded hpos c H hH).2
  refine ⟨?_, ?_, ?_, hratio.le.trans hp.2.2.2.2⟩
  · rw [diam_similarity T c H hH, mul_comm (2 * r) H]
    exact mul_le_mul_of_nonneg_left hp.2.1 hH.le
  · rw [diam_similarity T c H hH, mul_comm B H]
    exact mul_le_mul_of_nonneg_left hp.2.2.1 hH.le
  · rw [physicalInradius_similarity hne hbounded c H hH, mul_comm r H]
    exact mul_le_mul_of_nonneg_left hp.2.2.2.1 hH.le

end RitzMain.Geometry.SmoothCut
