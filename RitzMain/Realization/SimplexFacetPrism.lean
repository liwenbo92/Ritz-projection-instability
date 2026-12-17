import RitzMain.Realization.OrthogonalFacetChart
import RitzMain.Interface.Facet.UnitFacetSlab
import RitzMain.Realization.LocalFacetSimilarity

/-! Reverse the unit normal in a facet chart. -/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set

variable {m : ℕ}

def flipFacetNormal (e : FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1)) :
    FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1) :=
  (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (FacetBase m)) (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)).trans e

end RitzMain.Analysis.Sobolev
