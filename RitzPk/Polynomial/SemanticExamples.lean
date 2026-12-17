import RitzPk.Polynomial.AffineSubstitution
import Mathlib.LinearAlgebra.AffineSpace.Basis

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev AffineMap
open scoped BigOperators
variable {d : ℕ}

theorem affineMap_mem_totalDegree_one (a : E d →ᵃ[ℝ] ℝ) :
    (a : E d → ℝ) ∈ totalDegreeSpace d 1 := by
  have he : (a : E d → ℝ) = fun x => a 0 + a.linear.toContinuousLinearMap x := by
    funext x
    change a x = a 0 + a.linear x
    simpa only [Pi.add_apply, add_comm] using congrFun a.decomp x
  rw [he]
  exact affine_mem_totalDegree_one _ _

end RitzPk
