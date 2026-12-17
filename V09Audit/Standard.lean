import RitzPk.CatalogV9Power
import RitzPk.HostV9Metric

noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open Completion Completion.Public RitzMain.Analysis.Sobolev RitzMain.Geometry
open Resolution.V09

theorem standard_catalogue {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    (hd : 2 ≤ d) (R : ℕ → FixedRealization D) (A : AffineBasis (Fin (d+1)) ℝ (E d))
    (href : ∀ j i, ((R j).mesh.T i).refCell = affineBasisHull A)
    {L : ℝ} (hm : ∀ j, (R j).mesh.MetricBounds L) :
    ∃ B : MappedCatalogue D, B.realization = R ∧ B.GloballyNormalized := by
  letI : NeZero d := ⟨by omega⟩
  have hL := (hm 0).1
  have hp := ref_pos A
  exact ⟨⟨R,2*L^2*refShape A,by positivity,fun j i =>
    host_shape (by omega) hL A (R j) i (href j i) ((hm j).2 i)⟩,
    rfl,L,hL,hm⟩

theorem length_units {a μ H Λ ν : ℝ} (ha : 0 < a) (hm : 0 < μ) (hH : 0 < H) :
    |(1 + |Real.log (a*μ)|) - (1 + |Real.log μ|)| ≤ |Real.log a| ∧
    (a^(1-ν)*Λ*(a*H)^ν ≤ a*μ ↔ Λ*H^ν ≤ μ) := by
  constructor
  · rw [Real.log_mul ha.ne' hm.ne',add_sub_add_left_eq_sub]
    exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [add_sub_cancel_right])
  rw [Real.mul_rpow ha.le hH.le,show a^(1-ν)*Λ*(a^ν*H^ν) =
    a^(1-ν)*a^ν*(Λ*H^ν) by ring,← Real.rpow_add ha,sub_add_cancel,Real.rpow_one,
    mul_le_mul_iff_right₀ ha]
end RitzPk.V09Audit
end
