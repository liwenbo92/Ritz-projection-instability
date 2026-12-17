import RitzPk.Analysis.InnerPkRitz

/-! Fixed physical and legally transported inputs on a common ambient
space. The geometry work must later construct the transported H01 datum;
this module makes no assertion that an arbitrary map transports H01. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ}

section
variable (D B : TopologicalSpace.Opens (E d)) (hDB : D ≤ B) (V : Submodule ℝ (H01 D))
  [FiniteDimensional ℝ V] (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))

/-- The actual ambient projector, also usable when the ambient set is
unbounded. Strong H1 convergence on a bounded B is a separate conclusion. -/
abbrev ambientTrialRitz : H01 B →L[ℝ] H01 B := innerFiniteTrialRitz D B hDB V hd hD

theorem ambientTrialRitz_on_stage_input (u : H01 D) :
    ambientTrialRitz D B hDB V hd hD (H01_inclusion hDB u) =
      H01_inclusion hDB (finiteTrialRitz D V hd hD u) := by
  rw [innerFiniteTrialRitz_apply, H01_inclusion_gradient] <;> rfl

/-- Compare a legal stage datum with the fixed zero-extended original
physical input. There is no domain inclusion premise D ⊆ Ω. -/
theorem ambientTrialRitz_transport_comparison (Ω : TopologicalSpace.Opens (E d)) (hΩB : Ω ≤ B)
    (u : H01 Ω) (uJ : H01 D) (v : extendedTrial D B hDB V) :
    ‖H01_gradient B (ambientTrialRitz D B hDB V hd hD (H01_inclusion hDB uJ) -
      H01_inclusion hΩB u)‖ ≤
    ‖H01_gradient B (H01_inclusion hDB uJ - H01_inclusion hΩB u)‖ +
      ‖H01_gradient B (H01_inclusion hΩB u - (v : H01 B))‖ :=
  innerFiniteTrialRitz_comparison D B hDB V hd hD _ _ v

/-- Fixed physical input on a possibly two-sided moving stage. -/
theorem ambientTrialRitz_fixed_comparison (Ω : TopologicalSpace.Opens (E d)) (hΩB : Ω ≤ B)
    (u : H01 Ω) (v : extendedTrial D B hDB V) :
    ‖H01_gradient B (H01_inclusion hΩB u -
      ambientTrialRitz D B hDB V hd hD (H01_inclusion hΩB u))‖ ≤
      ‖H01_gradient B (H01_inclusion hΩB u - (v : H01 B))‖ :=
  innerFiniteTrialRitz_best_approximation D B hDB V hd hD _ v

end
end RitzPk
