import RitzPk.Completion.Planar.Controls

/-!
# Polarization from one attained fibre

The comparison trajectory need not minimize. The complete value lower bound
and admissibility for both signs of a scalar variation identify the mixed
coefficient at one attained path. This is the variational step used in the
planar mixed-row proof, separated from stable-path reconstruction and from
the actual time-integral evaluation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev

section Abstract
variable {H X : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup X] [Module ℝ X]

/-- A quadratic action dominating the value on every legal vector agrees
with the value in every mixed pairing based at an attained vector.
No positive definiteness, finite dimension or attainment on the second
fibre is required. The scalar argument is the existing exact variation
lemma, applied to the difference of the two actions. -/
theorem attained_fibre_pairing (A : RealAction H) (P : RealAction X)
    (hA : actionSymmetric A) (hP : actionSymmetric P) (R : H →ₗ[ℝ] X)
    (hlower : ∀ z, P (R z) (R z) ≤ A z z) (u : H)
    (hattained : A u u = P (R u) (R u)) (y : H) :
    A u y = P (R u) (R y) := by
  apply sub_eq_zero.mp
  apply variation_linear_zero (sub_nonneg.mpr (hlower y))
  intro t
  have h := hlower (u+t • y)
  rw [map_add, map_smul, action_expand P hP, action_expand A hA, hattained] at h
  nlinarith

end Abstract

variable {k : ℕ} {alpha : ℝ}

theorem FullBellmanValue.pairing_of_legal_variations (hk : 0 < k)
    (V : FullBellmanValue (alpha := alpha) hk)
    (U Y : FullTrajectory (alpha := alpha) hk)
    (hattained : U.cost hk = V.P (U.state 0) (U.state 0))
    (mixedCost : ℝ) (variation : ℝ → FullTrajectory (alpha := alpha) hk)
    (initial : ∀ t, (variation t).state 0 = U.state 0+t • Y.state 0)
    (quadraticCost : ∀ t, (variation t).cost hk =
      U.cost hk+2*t*mixedCost+t^2*Y.cost hk) :
    V.P (U.state 0) (Y.state 0) = mixedCost := by
  have hsecond : 0 ≤ Y.cost hk-V.P (Y.state 0) (Y.state 0) :=
    sub_nonneg.mpr (V.lower_bound Y)
  have hfirst : mixedCost-V.P (U.state 0) (Y.state 0) = 0 := by
    apply variation_linear_zero hsecond
    intro t
    have h := V.lower_bound (variation t)
    rw [initial, quadraticCost, action_expand V.P V.symmetric, hattained] at h
    nlinarith
  exact (sub_eq_zero.mp hfirst).symm

end RitzPk.Completion.Planar
