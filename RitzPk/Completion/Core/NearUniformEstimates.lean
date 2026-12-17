import RitzPk.Completion.Core.AvailableScaleBudgets
import Mathlib.Data.Nat.Find

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.NearUniform
open Filter Set RitzMain.Analysis.ScaleSelection AvailableScales
open scoped Topology

theorem dyadic_eq_exp₂ (m : ℕ) : dyadic m = exp₂ (-(m : ℝ)) :=
  (exp₂_neg_nat m).symm

end RitzPk.Completion.NearUniform
