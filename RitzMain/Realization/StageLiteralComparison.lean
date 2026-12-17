import RitzMain.Realization.PhysicalPrototypePlacementFromFaces

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set
variable {m : ℕ}
open scoped Matrix Pointwise

def placedStageFaceSet
    (c : E (m + 1)) (H : ℝ) (hH : 0 < H)
    (K : _root_.Geometry.SimplicialComplex ℝ (E (m + 1))) : Set (Finset (E (m + 1))) :=
  Finset.map (physicalSectionScaleEmbedding c H hH) '' K.faces

end RitzMain.Analysis.Sobolev
