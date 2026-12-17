import RitzMain.Realization.StageLiteralComparison
import RitzMain.Geometry.SimilarityBoundaryTransport

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set RitzMain.Geometry RitzMain.Geometry.Collar
open scoped Pointwise

variable {m : ℕ}

def physicalPlacedStageComplex
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1)))
    (c : E (m + 1)) (H : ℝ) (hH : 0 < H) :
    _root_.Geometry.SimplicialComplex ℝ (E (m + 1)) :=
  simplicialComplexAffineImage K (physicalSectionScaleAffine c H)
    (physicalSectionScale_injective c hH.ne')

theorem physicalPlacedStageComplex_faces
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1)))
    (c : E (m + 1)) (H : ℝ) (hH : 0 < H) :
    (physicalPlacedStageComplex K c H hH).faces = placedStageFaceSet c H hH K := by
  letI : DecidableEq (E (m + 1)) := Classical.decEq _
  rw [physicalPlacedStageComplex, simplicialComplexAffineImage_faces, placedStageFaceSet]
  congr 1
  funext s
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_map]
  rfl

theorem physicalPlacedStageComplex_space
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1)))
    (c : E (m + 1)) (H : ℝ) (hH : 0 < H) :
    (physicalPlacedStageComplex K c H hH).space = physicalSectionScale c H '' K.space := by
  rw [physicalPlacedStageComplex, simplicialComplexAffineImage_space]
  rfl

theorem physicalPlacedStageComplex_restrict
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1)))
    (c : E (m + 1)) (H : ℝ) (hH : 0 < H) (S : Set (E (m + 1))) :
    restrictComplex (physicalPlacedStageComplex K c H hH) (physicalSectionScale c H '' S) =
      physicalPlacedStageComplex (restrictComplex K S) c H hH :=
  simplicialComplexAffineImage_restrict_image K (physicalSectionScaleAffine c H)
    (physicalSectionScale_injective c hH.ne') S

theorem physicalSectionScale_image_interior (c : E (m + 1)) (H : ℝ) (hH : 0 < H)
    (S : Set (E (m + 1))) :
    physicalSectionScale c H '' interior S = interior (physicalSectionScale c H '' S) :=
  ((Homeomorph.smulOfNeZero H hH.ne').trans (Homeomorph.addLeft c)).image_interior S

end RitzMain.Analysis.Sobolev
