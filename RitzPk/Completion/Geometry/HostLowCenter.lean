import RitzPk.Completion.Geometry.HostOscillationIntegrability
import RitzPk.Completion.Geometry.HostOpenGeometry
import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

variable {d : ℕ}

theorem lowOscillation_average_bound (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (center : E d)
    {R r η : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    (hlow : rawInverseOscillation T center R r≤η^2) :
    (⨍ x in ball center R,inverseCenterOscillation T r x)≤
      η^2/(volume (ball center R)).toReal := by
  have hi := (inverseCenterOscillation_inner_integral_le T hL center hR hr hinside).trans hlow
  rw [setAverage_eq,smul_eq_mul]
  rw [div_eq_mul_inv,mul_comm (η^2)]
  exact mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- The good set has positive physical measure before any derivative
is selected. In particular, an exceptional derivative set cannot exhaust it. -/
theorem lowOscillation_good_centers_pos (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (center : E d)
    {R r η : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    (hlow : rawInverseOscillation T center R r≤η^2) :
    0<volume {x : E d | x∈ball center R ∧
      inverseCenterOscillation T r x≤η^2/(volume (ball center R)).toReal} := by
  have hpos : volume (ball center R)≠0 :=
    (isOpen_ball.measure_pos volume ⟨center,mem_ball_self hR⟩).ne'
  have hi : IntegrableOn (inverseCenterOscillation T r) (ball center R) volume :=
    (inverseCenterOscillation_integrable T hL center hR hr hinside).mono_set
      (ball_subset_ball (by linarith : R≤2*R))
  have hgood := measure_le_setAverage_pos hpos isBounded_ball.measure_lt_top.ne hi
  apply lt_of_lt_of_le hgood
  apply measure_mono
  intro x hx
  exact ⟨hx.1,hx.2.trans (lowOscillation_average_bound T hL center hR hr hinside hlow)⟩

/-- A true derivative and its true inverse are selected at the same
actual low-oscillation center. The full coordinate sum is retained. -/
theorem exists_lowOscillation_derivative_center (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (hG : MapsTo T.inverse (interior T.cell) (interior T.refCell))
    (center : E d) {R r η : ℝ} (hR : 0<R) (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    (hlow : rawInverseOscillation T center R r≤η^2) :
    ∃ x∈ball center R, ∃ A : E d ≃L[ℝ] E d,
      T.inverse x∈interior T.refCell ∧ T.forward (T.inverse x)=x ∧
      HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
      HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
      ‖A.toContinuousLinearMap‖≤L ∧ ‖A.symm.toContinuousLinearMap‖≤L ∧
      (volume (ball (0:E d) r)).toReal⁻¹ *
        (∫ y in ball x r, ∑ i : Fin d,
          ‖(fderiv ℝ T.inverse y-A.symm.toContinuousLinearMap) (standardCoordinateVector i)‖^2)
        ≤η^2/(volume (ball center R)).toReal := by
  have hB : ball center R⊆interior T.cell :=
    (ball_subset_ball (by linarith : R≤2*R+r)).trans hinside
  have hi : IntegrableOn (inverseCenterOscillation T r) (ball center R) volume :=
    (inverseCenterOscillation_integrable T hL center hR hr hinside).mono_set
      (ball_subset_ball (by linarith : R≤2*R))
  let μ : Measure (E d) := volume.restrict (ball center R)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have hμ : μ≠0 := by
    intro hz
    have h := congrArg (fun m : Measure (E d) => m univ) hz
    have hp := isOpen_ball.measure_pos volume ⟨center,mem_ball_self hR⟩
    simp [μ] at h
    exact hp.ne' h
  let P : E d → Prop := fun x => x∈ball center R ∧
    ∃ A : E d ≃L[ℝ] E d,
      HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
      HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
      ‖A.toContinuousLinearMap‖≤L ∧ ‖A.symm.toContinuousLinearMap‖≤L
  have hP : ∀ᵐ x ∂μ,P x := by
    have hg := (closedCell_ae_inverse_derivative T hL hG).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hB))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,hg] with x hx hdx
    exact ⟨hx,hdx⟩
  obtain ⟨x,hxNot,havg⟩ := exists_notMem_null_le_average hμ hi (ae_iff.mp hP)
  have hxP : P x := by simpa only [mem_setOf_eq,not_not] using hxNot
  obtain ⟨hx,A,hAF,hAG,hAn,hAinv⟩ := hxP
  refine ⟨x,hx,A,hG (hB hx),T.rightInverse (interior_subset (hB hx)),hAF,hAG,hAn,hAinv,?_⟩
  have hlocal : inverseCenterOscillation T r x≤η^2/(volume (ball center R)).toReal :=
    havg.trans (lowOscillation_average_bound T hL center hR hr hinside hlow)
  rw [inverseCenterOscillation_physical_ball T r x,hAG.fderiv] at hlocal
  exact hlocal

/-- Actual reference frontier points map to actual physical frontier
points using the original inverse-interior property, not an ambient extension. -/
theorem forward_reference_frontier (T : MappedCell d)
    (hG : MapsTo T.inverse (interior T.cell) (interior T.refCell))
    {q : E d} (hq : q∈frontier T.refCell) : T.forward q∈frontier T.cell := by
  have hqr : q∈T.refCell := (chart_ref_compact T).isClosed.closure_eq ▸ hq.1
  rw [frontier,T.compactCell.isClosed.closure_eq]
  refine ⟨T.mapsForward hqr,?_⟩
  intro hqi
  have hp := hG hqi
  rw [T.leftInverse hqr] at hp
  exact hq.2 hp

/-- The selected inverse point has a genuine fixed reference inball.
The conservative radius R/L suffices for later insertions with r≤R/4. -/
theorem lowCenter_reference_clearance (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (hG : MapsTo T.inverse (interior T.cell) (interior T.refCell))
    (center : E d) {R : ℝ} (hR : 0<R)
    (hB4 : ball center (4*R)⊆interior T.cell)
    {x : E d} (hx : x∈ball center R) :
    closedBall (T.inverse x) (R/L)⊆interior T.refCell := by
  have hxInt : x∈interior T.cell := hB4 ((ball_subset_ball (by linarith)) hx)
  have hp : T.inverse x∈interior T.refCell := hG hxInt
  have hfront (q : E d) (hq : q∈frontier T.refCell) :
      3*R/L≤dist q (T.inverse x) := by
    have hqPhys := forward_reference_frontier T hG hq
    have hfar : 4*R≤dist (T.forward q) center := by
      apply le_of_not_gt
      intro hlt
      exact hqPhys.2 (hB4 hlt)
    have htri := dist_triangle (T.forward q) x center
    have hqr : q∈T.refCell := (chart_ref_compact T).isClosed.closure_eq ▸ hq.1
    have hLip := (hL.2 q hqr (T.inverse x) (interior_subset hp)).2
    rw [T.rightInverse (interior_subset hxInt)] at hLip
    change dist x center<R at hx
    apply (div_le_iff₀ hL.1).mpr
    nlinarith
  have hcover : ball (T.inverse x) (3*R/L)⊆interior T.refCell ∪ T.refCellᶜ := by
    intro q hq
    by_cases hqr : q∈T.refCell
    · left
      by_contra hqi
      have hqf : q∈frontier T.refCell := by
        rw [frontier,(chart_ref_compact T).isClosed.closure_eq]
        exact ⟨hqr,hqi⟩
      exact (not_lt_of_ge (hfront q hqf)) hq
    · exact Or.inr hqr
  have hdisj : Disjoint (interior T.refCell) T.refCellᶜ :=
    Set.disjoint_left.mpr (fun _ hq hqc => hqc (interior_subset hq))
  have hsub : ball (T.inverse x) (3*R/L)⊆interior T.refCell :=
    IsPreconnected.subset_left_of_subset_union isOpen_interior
      (chart_ref_compact T).isClosed.isOpen_compl hdisj hcover
      ⟨T.inverse x,mem_ball_self (div_pos (by positivity : 0<3*R) hL.1),hp⟩
      (convex_ball _ _).isPreconnected
  exact fun q hq => hsub (mem_ball.mpr ((mem_closedBall.mp hq).trans_lt
    ((div_lt_div_iff_of_pos_right hL.1).mpr (by linarith))))

end RitzPk.Completion.Geometry.Host
