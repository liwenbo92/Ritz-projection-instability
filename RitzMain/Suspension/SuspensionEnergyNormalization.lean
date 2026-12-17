import RitzMain.Analysis.UpperConeEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Join

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis
open Set MeasureTheory

def coneFinOneToReal : ConeBase 1 ≃ₗᵢ[ℝ] ℝ :=
  { (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ) with
    norm_map' := by
      intro x
      change ‖x 0‖ = ‖x‖
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.sqrt_sq_eq_abs] }

end RitzMain.Analysis
