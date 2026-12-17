import RitzPk.Completion.Geometry.HostLowMetricEstimate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

variable {d : ℕ}

/-- A genuine same-center normalized coefficient at every actual low
radius. All geometry and both derivatives refer to the literal original
maps. The input moment is the previously proved integrable product
moment, not an assumed metric-error conclusion. -/
theorem exists_normalized_lowMetric (Q : Set (E d)) (hQ : IsCompact Q)
    (L R RQ C₀ : ℝ) (hL : 1≤L) (hR : 0<R) (hRQ : 0<RQ) (hC₀ : 0<C₀)
    (hQball : Q⊆ball (0:E d) RQ) (hlarge : L^2*RQ≤C₀) :
    ∃ C : ℝ, 0<C ∧ ∀ T : MappedCell d, ClosedCellBiLipschitz T L →
      MapsTo T.forward (interior T.refCell) (interior T.cell) →
      MapsTo T.inverse (interior T.cell) (interior T.refCell) →
      ∀ center : E d, ball center (4*R)⊆interior T.cell →
      ∀ r : ℝ, ∀ hr : 0<r, r≤R/4 → ∀ η : ℝ, 0≤η →
      rawInverseOscillation T center R r≤η^2 →
      ∃ x∈ball center R, ∃ A : E d ≃L[ℝ] E d,
        T.inverse x∈interior T.refCell ∧ T.forward (T.inverse x)=x ∧
        HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
        HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖≤L ∧ ‖A.symm.toContinuousLinearMap‖≤L ∧
        closedBall (T.inverse x) (R/L)⊆interior T.refCell ∧
        lowAffineInsertion (T.inverse x) A (r/C₀) (div_pos hr hC₀) '' Q⊆interior T.refCell ∧
        T.forward '' (lowAffineInsertion (T.inverse x) A (r/C₀) (div_pos hr hC₀) '' Q)
          ⊆ball x r ∧
        ∃ hB : MemLp (fun ξ => lowMetricField T (T.inverse x) A (r/C₀)
            (div_pos hr hC₀) ξ-ContinuousLinearMap.id ℝ (E d)) 2 (volume.restrict Q),
          ‖hB.toLp (fun ξ => lowMetricField T (T.inverse x) A (r/C₀)
            (div_pos hr hC₀) ξ-ContinuousLinearMap.id ℝ (E d))‖≤C*η := by
  obtain ⟨C,hC,hmetric⟩ := exists_lowMetric_L2_bound (d:=d) L R C₀ hL hR hC₀
  refine ⟨C,hC,?_⟩
  intro T hT hF hG center hB4 r hr hrR η hη hlow
  have hinside : ball center (2*R+r)⊆interior T.cell :=
    (ball_subset_ball (by linarith : 2*R+r≤4*R)).trans hB4
  obtain ⟨x,hx,A,hp,hFx,hDF,hDG,hA,hAi,hmoment⟩ :=
    exists_lowOscillation_derivative_center T hT hG center hR hr hinside hlow
  have hclear := lowCenter_reference_clearance T hT hG center hR hB4 hx
  have hsmall := (lowAffineInsertion_scale_bounds hT.1 hRQ hC₀ hr hlarge).2
  obtain ⟨hpatch,hphysical⟩ := lowAffineInsertion_image_bounds T hT (T.inverse x) A hAi
    hRQ hR (div_pos hr hC₀) (by linarith : r≤R) hQball hclear hsmall
  have himage : T.forward '' (lowAffineInsertion (T.inverse x) A (r/C₀)
      (div_pos hr hC₀) '' Q)⊆ball x r := by
    rw [Set.image_image]
    simpa only [hFx] using! hphysical
  have hball : ball x r⊆interior T.cell := by
    intro y hy
    apply hB4
    change dist y center<4*R
    have htri := dist_triangle y x center
    change dist y x<r at hy
    change dist x center<R at hx
    linarith
  refine ⟨x,hx,A,hp,hFx,hDF,hDG,hA,hAi,hclear,hpatch,himage,?_⟩
  exact hmetric T hT hF hG center x (T.inverse x) A hA hAi r hr
    (r/C₀) (div_pos hr hC₀) (div_mul_cancel₀ r hC₀.ne') η hη Q hQ
    hpatch himage hball hmoment

end RitzPk.Completion.Geometry.Host
