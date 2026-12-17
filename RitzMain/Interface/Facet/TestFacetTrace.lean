import RitzMain.Analysis.H01Energy
import RitzMain.Interface.Facet.UnitFacetSlab
import RitzMain.Interface.Facet.FacetSimilarity
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory
open scoped Distributions ENNReal

variable {m : ℕ}

def facetParam (e : FacetAmbient m ≃ₗᵢ[ℝ] E (m + 1)) (c : E (m + 1)) (H : ℝ)
    (y : FacetBase m) : E (m + 1) :=
  c + e (H • WithLp.toLp 2 (y, (0 : ℝ)))

end RitzMain.Analysis.Sobolev
