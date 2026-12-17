import RitzMain.Realization.CutSimilarityCovariance
import RitzPk.Completion.Geometry.PersistentReferenceReservoir

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.SmoothCut Set

variable {d : ℕ}

theorem translated_hull (B C : AffineBasis (Fin (d+1)) ℝ (E d))
    (x : E d) (k : ℕ) (h : ∀ i, B i = x + dyadic k • C i) :
    affineBasisHull B = (fun y => x + dyadic k • y) '' affineBasisHull C := by
  let f := cutPhysicalSimilarity x (dyadic k) (dyadic_pos k)
  have he : (B : Fin (d+1) → E d) = f ∘ C := by
    funext i
    exact (h i).trans (cutPhysicalSimilarity_apply _ _ _ _).symm
  have hf : (fun y => x + dyadic k • y) = (f.toAffineMap : E d → E d) := by
    funext y
    exact (cutPhysicalSimilarity_apply _ _ _ y).symm
  unfold affineBasisHull
  rw [hf,he,Set.range_comp,f.toAffineMap.image_convexHull] <;> rfl

end RitzPk.Completion.Public.PolynomialHistory.Twin
