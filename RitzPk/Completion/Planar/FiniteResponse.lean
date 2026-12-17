import RitzPk.Completion.Core.DiscreteSupersolution
import RitzPk.Completion.Planar.BellmanBase

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The stationary fixed-response identity and full-fibre Pythagoras
identify the existing physical residual, with its literal u/epsilon
factor. No limiting residual or comparison polynomial is substituted. -/
theorem finiteResidual_eq_loaded_gap (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    R.finiteResidual hk x U = (p.u/p.epsilon)*
      (R.response k hk).loaded (R.response k hk).stationaryResponse.S
        (U-R.normalizedMinimizer hk x) (U-R.normalizedMinimizer hk x) := by
  have hgap := (R.response k hk).loaded_eq_response_add_gap
    (R.response k hk).stationaryResponse.S (R.response k hk).stationaryResponse.symm
    (R.response k hk).stationaryResponse.psd (R.normalizedRoot hk x) U hU
  rw [(R.response k hk).stationaryResponse.fixed] at hgap
  change (R.response k hk).loaded (R.response k hk).stationaryResponse.S U U =
    (R.response k hk).stationaryResponse.S (R.normalizedRoot hk x) (R.normalizedRoot hk x)+
      (R.response k hk).loaded (R.response k hk).stationaryResponse.S
        (U-R.normalizedMinimizer hk x) (U-R.normalizedMinimizer hk x) at hgap
  unfold finiteResidual
  rw [hgap,add_sub_cancel_left]

/-- A zero residual on the exact fibre leaves no additional kernel mode
after the existing physical constant gauge has been fixed. -/
theorem finiteResidual_eq_zero_iff (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k)
    (hU : (R.response k hk).root U=R.normalizedRoot hk x) :
    R.finiteResidual hk x U=0 ↔ U=R.normalizedMinimizer hk x := by
  rw [R.finiteResidual_eq_loaded_gap hk x U hU]
  constructor
  · intro he
    have hz := (mul_eq_zero.mp he).resolve_left
      (ne_of_gt (div_pos R.positive.u_pos R.positive.epsilon_pos))
    by_contra hne
    exact (ne_of_gt ((R.response k hk).loaded_positive
      (R.response k hk).stationaryResponse.S (R.response k hk).stationaryResponse.psd
      _ (sub_ne_zero.mpr hne))) hz
  · rintro rfl
    simp only [sub_self,map_zero,LinearMap.zero_apply,mul_zero]

end PhysicalModel

/-- Multiply the unchanged strict-response contract by its positive u
and apply the exact inverse trace normalization on every full state. -/
theorem PreparedPhysicalCaps.strict_response_normalized (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk) (j : ℕ) (x : PlanarState k alpha) :
    (C.sequence.parameters j).u*
      ((C.sequence.model j).response k hk).response
        ((C.sequence.model j).denormalizedCap hk C.V)
        ((C.sequence.model j).denormalizedCap_nonnegative hk C.V C.nonnegative)
        ((C.sequence.model j).normalizedRoot hk x) ((C.sequence.model j).normalizedRoot hk x) ≤
      C.V x x-(C.sequence.parameters j).epsilon*C.margin*stateSq x := by
  let R := C.sequence.model j
  have hu : 0 < (C.sequence.parameters j).u := R.positive.u_pos
  have h := mul_le_mul_of_nonneg_left
    (C.strict_response j (R.normalizedRoot hk x)) hu.le
  rw [mul_sub,R.normalize_denormalizedCap hk C.V x x,
    R.normalizedTrace_normalizedRoot hk x] at h
  have hcancel : (C.sequence.parameters j).u*
      (((C.sequence.parameters j).epsilon/(C.sequence.parameters j).u)*C.margin*stateSq x) =
        (C.sequence.parameters j).epsilon*C.margin*stateSq x := by
    field_simp [ne_of_gt hu] <;> ring
  rw [hcancel] at h
  exact h

/-- At each actual index, response positivity provides an explicit
coercive lower comparison for V on the entire state coefficient square. -/
theorem PreparedPhysicalCaps.comparison_coercive_at (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk) (j : ℕ) (x : PlanarState k alpha) :
    (C.sequence.parameters j).epsilon*C.margin*stateSq x ≤ C.V x x := by
  have h := C.strict_response_normalized hk j x
  have hp := ((C.sequence.model j).response k hk).response_psd
    ((C.sequence.model j).denormalizedCap hk C.V)
    ((C.sequence.model j).denormalizedCap_nonnegative hk C.V C.nonnegative)
    ((C.sequence.model j).normalizedRoot hk x)
  have hn := mul_nonneg (C.sequence.model j).positive.u_pos.le hp
  linarith only [h,hn]

/-- A PSD comparison form with a surviving full-state kernel cannot
satisfy the original strict-response contract. A single actual index
already yields this necessary positivity condition. -/
theorem PreparedPhysicalCaps.comparison_positive (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk) : actionPositive C.V := by
  intro x hx
  exact (mul_pos (mul_pos (C.sequence.model 0).positive.epsilon_pos C.margin_pos)
    (stateSq_positive x hx)).trans_le (C.comparison_coercive_at hk 0 x)

end RitzPk.Completion.Planar
