import RitzPk.Completion.Geometry.HostLowMetricSelection
import RitzPk.Completion.Geometry.HostCanonicalMetricSignal
import RitzPk.Completion.Geometry.HostCanonicalMetricReaction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped ENNReal Topology

variable {d : ℕ}

/-- The same literal low patch supplies a robust canonical signal and
the full original matched-polynomial reaction, with uniform constants.
No trace restriction is imposed on the polynomial probe. -/
theorem exists_canonical_lowMetric_data (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (hQ : IsCompact (closure (Q : Set (E d))))
    (L R RQ C₀ s₀ Cm Cz Cw Cr κ : ℝ)
    (hL : 1≤L) (hR : 0<R) (hRQ : 0<RQ) (hC₀ : 0<C₀)
    (hs₀ : 0<s₀) (hCm : 0<Cm) (hCz : 0≤Cz) (hCw : 0≤Cw)
    (hCr : 0<Cr) (hκ : 0<κ)
    (hQball : closure (Q : Set (E d))⊆ball (0:E d) RQ)
    (hlarge : L^2*RQ≤C₀) :
    ∃ ε δ Creact : ℝ, 0<ε ∧ 0<δ ∧ 0<Creact ∧
      ∀ T : MappedCell d, ClosedCellBiLipschitz T L →
      MapsTo T.forward (interior T.refCell) (interior T.cell) →
      MapsTo T.inverse (interior T.cell) (interior T.refCell) →
      ∀ center : E d, ball center (4*R)⊆interior T.cell →
      ∀ r : ℝ, ∀ hr : 0<r, r≤R/4 →
      ∀ h s : ℝ, ∀ I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ,
      rawInverseOscillation T center R r≤(ε*h)^2 →
      ∃ x∈ball center R, ∃ A : E d ≃L[ℝ] E d,
        T.inverse x∈interior T.refCell ∧ T.forward (T.inverse x)=x ∧
        HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
        HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖≤L ∧ ‖A.symm.toContinuousLinearMap‖≤L ∧
        closedBall (T.inverse x) (R/L)⊆interior T.refCell ∧
        lowAffineInsertion (T.inverse x) A (r/C₀) (div_pos hr hC₀) ''
          closure (Q : Set (E d))⊆interior T.refCell ∧
        T.forward '' (lowAffineInsertion (T.inverse x) A (r/C₀) (div_pos hr hC₀) ''
          closure (Q : Set (E d)))⊆ball x r ∧
        ∃ hB : MemLp (fun ξ => lowMetricField T (T.inverse x) A (r/C₀)
            (div_pos hr hC₀) ξ-ContinuousLinearMap.id ℝ (E d)) 2
            (volume.restrict (Q : Set (E d))),
          ‖hB.toLp (fun ξ => lowMetricField T (T.inverse x) A (r/C₀)
            (div_pos hr hC₀) ξ-ContinuousLinearMap.id ℝ (E d))‖≤δ*h ∧
          IntegrableOn (fun ξ => inner ℝ
            (lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀) ξ
              (H01_gradient Q (H01_test Q I.w) ξ)) (H01_gradient Q I.z ξ))
            (Q : Set (E d)) volume ∧
          3*s/4≤(∫ ξ in (Q : Set (E d)), inner ℝ
            (lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀) ξ
              (H01_gradient Q (H01_test Q I.w) ξ)) (H01_gradient Q I.z ξ)) ∧
          ∀ (p : matchedLocalPk (fun _ : simplicialTopCells I.mesh.complex => k)
              (simplicialTopCellHull I.mesh.complex)) (M : ℝ), 0≤M →
            (∀ i ξ, ξ∈simplicialTopCellHull I.mesh.complex i → |(p.val i).val ξ|≤M) →
            IntegrableOn (fun ξ => inner ℝ
              (lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀) ξ
                (canonicalCellGradient I.mesh p ξ)) (H01_gradient Q I.z ξ))
              (Q : Set (E d)) volume ∧
            |∫ ξ in (Q : Set (E d)), inner ℝ
              (lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀) ξ
                (canonicalCellGradient I.mesh p ξ)) (H01_gradient Q I.z ξ)|≤Creact*M := by
  obtain ⟨δ,hδ,hsignal⟩ := exists_canonical_metric_tolerance s₀ Cw Cz hs₀ hCw hCz
  obtain ⟨Cinv,hCinv,hreaction⟩ :=
    exists_canonical_metric_reaction_bound d k hk Cm κ hCm hκ
  obtain ⟨Cmetric,hCmetric,hmetric⟩ :=
    exists_normalized_lowMetric (closure (Q : Set (E d))) hQ
      L R RQ C₀ hL hR hRQ hC₀ hQball hlarge
  let ε : ℝ := δ/(Cmetric+1)
  let Creact : ℝ := Cr+Cinv*δ*Cz
  have hε : 0<ε := by dsimp [ε]; positivity
  have hCreact : 0<Creact :=
    lt_of_lt_of_le hCr (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hCinv.le hδ.le) hCz))
  have hbudget : Cmetric*ε≤δ := by
    calc
      Cmetric*ε≤(Cmetric+1)*ε :=
        mul_le_mul_of_nonneg_right (by linarith) hε.le
      _=δ := by dsimp [ε]; field_simp [show Cmetric+1≠0 by positivity]
  refine ⟨ε,δ,Creact,hε,hδ,hCreact,?_⟩
  intro T hT hF hG center hB4 r hr hrR h s I hlow
  obtain ⟨x,hx,A,hp,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysical,hBclosed,herrorClosed⟩ :=
    hmetric T hT hF hG center hB4 r hr hrR (ε*h)
      (mul_nonneg hε.le I.hPos.le) hlow
  let B : E d → E d →L[ℝ] E d :=
    lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀)
  have hμ : volume.restrict (Q : Set (E d))≤
      volume.restrict (closure (Q : Set (E d))) :=
    Measure.restrict_mono_set volume subset_closure
  have hB : MemLp (fun ξ => B ξ-ContinuousLinearMap.id ℝ (E d)) 2
      (volume.restrict (Q : Set (E d))) := MemLp.mono_measure hμ hBclosed
  have hnorm : ‖hB.toLp (fun ξ => B ξ-ContinuousLinearMap.id ℝ (E d))‖≤
      ‖hBclosed.toLp (fun ξ => B ξ-ContinuousLinearMap.id ℝ (E d))‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    exact ENNReal.toReal_mono hBclosed.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ hμ)
  have herror : ‖hB.toLp (fun ξ => B ξ-ContinuousLinearMap.id ℝ (E d))‖≤δ*h := by
    calc
      _≤Cmetric*(ε*h) := hnorm.trans herrorClosed
      _=(Cmetric*ε)*h := by ring
      _≤δ*h := mul_le_mul_of_nonneg_right hbudget I.hPos.le
  obtain ⟨hsi,hs⟩ := hsignal d k Q h s Cm Cr κ I B hB herror
  refine ⟨x,hx,A,hp,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysical,hB,herror,hsi,hs,?_⟩
  intro p M hM hpM
  exact hreaction Q h s s₀ Cz Cw Cr I B hB δ hδ.le herror p M hM hpM

end RitzPk.Completion.Geometry.Host
