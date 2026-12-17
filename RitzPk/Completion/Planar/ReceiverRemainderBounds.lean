import RitzPk.Completion.Planar.ReceiverSatelliteSplit
import RitzPk.Completion.Planar.ReceiverBoundaryTracking
import RitzPk.Completion.Planar.ReceiverBoundaryControl

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

/-- The entire actual receiver remainder after the complete loaded
solve, divided by the original final width. Constants precede every
later model, stationary load and complete input state. -/
theorem satelliteCornerRemainder_divided_ordered (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : Positive alpha q)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧ delta ≤ q.epsilon ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          stateSq (p.epsilon⁻¹ • R.satelliteCornerRemainder hk hsg x) ≤
            p.epsilon*C*R.normalizedCurrentControlSize hk x := by
  obtain ⟨A,hA,delta,hd,hd6,hdq,hboundary⟩ :=
    normalizedMinimizer_receiver_boundary_sum_ordered hk strip q hq hqsg
  obtain ⟨B,hB,hreceiver⟩ :=
    receiver_innerState_boundary_final_width_scaled hk q hq.epsilon_pos hqsg
  obtain ⟨D,hD,hscale⟩ := stateSq_linear_bound
    (shortScale (k := k) (alpha := alpha) q.u)
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hBA : 1 ≤ B*A := by
    simpa only [one_mul] using mul_le_mul hB hA zero_le_one hB0
  have hC : 1 ≤ D*B*A := by
    simpa only [one_mul,mul_assoc] using mul_le_mul hD hBA zero_le_one hD0
  refine ⟨D*B*A,hC,delta,hd,hd6,hdq,?_⟩
  intro p R hsg hu heta hzeta heps he x
  let U := receiverCornerRemainder hk hsg
    (R.receiverRestriction k (R.normalizedMinimizer hk x))
  let z := receiverInnerState hk hsg (receiverFibreProjection hk hsg
    (R.receiverStationaryLoad hk) (R.receiverStationaryLoad_nonnegative hk) U)
  have hinner : stateSq (p.epsilon⁻¹ • z) ≤
      B*∑ e : Fin 4, coefficientSq
        (p.epsilon⁻¹ • receiverExteriorTrace k alpha p U e) :=
    hreceiver p R.positive.epsilon_pos (heps.trans_le hdq) hu heta hzeta hsg
      (R.receiverStationaryLoad hk) (R.receiverStationaryLoad_symmetric hk)
      (R.receiverStationaryLoad_nonnegative hk) U p.epsilon⁻¹
  have houter := hboundary p R hsg hu heta hzeta heps he x
  have hnormalized : stateSq (shortScale p.u (p.epsilon⁻¹ • z)) ≤
      D*stateSq (p.epsilon⁻¹ • z) := by
    rw [hu]
    exact hscale _
  change stateSq (p.epsilon⁻¹ • shortScale p.u z) ≤ _
  rw [← map_smul]
  calc
    _ ≤ D*stateSq (p.epsilon⁻¹ • z) := hnormalized
    _ ≤ D*(B*∑ e : Fin 4, coefficientSq
        (p.epsilon⁻¹ • receiverExteriorTrace k alpha p U e)) :=
      mul_le_mul_of_nonneg_left hinner hD0
    _ ≤ D*(B*(p.epsilon*A*R.normalizedCurrentControlSize hk x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left houter hB0) hD0
    _ = p.epsilon*(D*B*A)*R.normalizedCurrentControlSize hk x := by ring

/-- A final-width radius is chosen from the earlier geometry and a
requested positive tolerance. The positive signed reference, when one
exists, is selected before any later model or stationary load. If there
is no such reference, a later model satisfying the premises is itself
impossible. The full control-size factor is not silently discarded. -/
theorem satelliteCornerRemainder_divided_final_threshold (hk : 0 < k)
    (strip : FullStripLift k) (u eta zeta tau : ℝ) (htau : 0 < tau) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1/6 ∧
      ∀ (p : Parameters) (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.u=u → p.eta=eta → p.zeta=zeta → p.epsilon < delta →
        ∀ (he : p.epsilon ≤ 1/4) (x : PlanarState k alpha),
          stateSq (p.epsilon⁻¹ • R.satelliteCornerRemainder hk hsg x) ≤
            tau*R.normalizedCurrentControlSize hk x := by
  classical
  by_cases hex : ∃ q : Parameters, q.u=u ∧ q.eta=eta ∧ q.zeta=zeta ∧
      Positive alpha q ∧ FullSigns alpha q.u q.eta q.zeta q.epsilon
  · obtain ⟨q,hqu,hqeta,hqzeta,hq,hqsg⟩ := hex
    obtain ⟨C,hC,delta,hd,hd6,hdq,hbound⟩ :=
      satelliteCornerRemainder_divided_ordered hk strip q hq hqsg
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
    refine ⟨min delta (tau/C),lt_min hd (div_pos htau hC0),
      (min_le_left _ _).trans hd6,?_⟩
    intro p R hsg hpu hpeta hpzeta heps he x
    have hwidth : p.epsilon < delta := heps.trans_le (min_le_left _ _)
    have hpay : p.epsilon*C ≤ tau :=
      ((lt_div_iff₀ hC0).mp (heps.trans_le (min_le_right _ _))).le
    exact (hbound p R hsg (hpu.trans hqu.symm) (hpeta.trans hqeta.symm)
      (hpzeta.trans hqzeta.symm) hwidth he x).trans
        (mul_le_mul_of_nonneg_right hpay (R.normalizedCurrentControlSize_nonnegative hk x))
  · refine ⟨1/6,by norm_num,le_rfl,?_⟩
    intro p R hsg hpu hpeta hpzeta
    exact (hex ⟨p,hpu,hpeta,hpzeta,R.positive,hsg⟩).elim

end RitzPk.Completion.Planar
