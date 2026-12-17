import RitzPk.CuspClearance

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzPk.Cusp Set Metric
open scoped Classical

theorem G13_power_cusp (n : ℕ) (p : ℝ) (hp : 1 < p) :
    PowerInteriorThickness (radial n p hp) p ∧
    (∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      (deepInterior (radial n p hp : Set (E (n+2))) t).Nonempty ∧
      t^(1/p) ≤ thicknessGauge (radial n p hp) t ∧
      thicknessGauge (radial n p hp) t ≤ C*t^(1/p)) ∧
    ¬ Nonempty (CoarseBoundaryInnerMeshes (radial n p hp)) ∧
    SharpInnerInstability (radial n p hp) (by omega) (1/p) :=
  ⟨radial_thickness n hp,radial_gauge n hp,radial_no_coarse n hp,
    strongInstabilityPowerCusp n p hp⟩

end RitzPk.Completion.Public
