import RitzPk.Completion.Geometry.HostCanonicalRepresentatives
import RitzPk.Completion.Geometry.HostInsertedPairing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d k : ℕ} {Q : TopologicalSpace.Opens (E d)}
variable {h s s₀ Cm Cz Cw Cr κ : ℝ}

/-- Actual fields and exact normalized physical signal, built from the
same canonical input. The whole dual remains a complete matched field
on the original canonical mesh; physical mesh membership is separate. -/
theorem exists_inserted_canonical_pairing (hd : 2≤d)
    (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
    (T : MappedCell d) {L : ℝ} (hL : 1≤L) (hT : ClosedCellBiLipschitz T L)
    (hConvex : Convex ℝ T.refCell)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (a : E d) (A : E d ≃L[ℝ] E d) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) (σ : ℝ) (hσ : 0<σ)
    (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    ∃ (CzLip : ℝ≥0) (g : E d → ℝ)
      (p : matchedLocalPk (fun _ : simplicialTopCells I.mesh.complex => k)
        (simplicialTopCellHull I.mesh.complex)),
      LipschitzWith CzLip g ∧ HasCompactSupport g ∧ tsupport g⊆closure (Q : Set (E d)) ∧
      (H01_value Q (I.z : H01 Q) : E d → ℝ) =ᵐ[volume] g ∧
      (H01_gradient Q (I.z : H01 Q) : E d → E d) =ᵐ[volume] gradient g ∧
      (∀ i, EqOn g (p.val i).val (simplicialTopCellHull I.mesh.complex i)) ∧
      ∃ W Z : H01 Ω,
        (H01_value Ω W : E d → ℝ) =ᵐ[volume]
          compactChartPush T (affineCompactPull a A σ hσ I.w) ∧
        (H01_value Ω Z : E d → ℝ) =ᵐ[volume]
          (fun x => (σ^(d-2))⁻¹*compactChartPush T (affineCompactPull a A σ hσ g) x) ∧
        (H01_gradient Ω W : E d → E d) =ᵐ[volume.restrict (interior T.cell)]
          (fun x => σ⁻¹ • (fderiv ℝ T.inverse x).adjoint
            (A.toContinuousLinearMap.adjoint
              (gradient I.w ((lowAffineInsertion a A σ hσ).symm (T.inverse x))))) ∧
        (H01_gradient Ω Z : E d → E d) =ᵐ[volume.restrict (interior T.cell)]
          (fun x => (σ^(d-2))⁻¹ • (σ⁻¹ • (fderiv ℝ T.inverse x).adjoint
            (A.toContinuousLinearMap.adjoint
              (gradient g ((lowAffineInsertion a A σ hσ).symm (T.inverse x)))))) ∧
        IntegrableOn (fun ξ => inner ℝ
          (lowMetricField T a A σ hσ ξ (H01_gradient Q (H01_test Q I.w) ξ))
          (H01_gradient Q I.z ξ)) (Q : Set (E d)) volume ∧
        H01_dirichlet Ω W Z=
          (∫ ξ in (Q : Set (E d)), inner ℝ
            (lowMetricField T a A σ hσ ξ (H01_gradient Q (H01_test Q I.w) ξ))
            (H01_gradient Q I.z ξ)) ∧
        ∀ x, |compactChartPush T (affineCompactPull a A σ hσ I.w) x|≤1 := by
  obtain ⟨CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch⟩ :=
    exists_fullPk_compactRepresentative I.mesh I.bounded I.z
  obtain ⟨CwLip,hw⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    I.w.hasCompactSupport I.w.contDiff (by simp)
  have hwin : tsupport (I.w : E d → ℝ)⊆closure (Q : Set (E d)) :=
    I.w.tsupport_subset.trans subset_closure
  let W := insertedChartH01 T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport hwin Ω hΩ
  let Z₀ := insertedChartH01 T hT hF a A σ hσ hpatch hg hgs hgin Ω hΩ
  let Z : H01 Ω := (σ^(d-2))⁻¹ • Z₀
  have hvZ₀ : (H01_value Ω Z₀ : E d → ℝ) =ᵐ[volume]
      compactChartPush T (affineCompactPull a A σ hσ g) :=
    insertedChartH01_value_ae T hT hF a A σ hσ hpatch hg hgs hgin Ω hΩ
  have hgZ₀ := insertedChartH01_gradient_ae T hT hF a A σ hσ hpatch hg hgs hgin Ω hΩ
  have hwgrad : (H01_gradient Q (H01_test Q I.w) : E d → E d) =ᵐ[volume] gradient I.w :=
    testGradientL2_ae Q I.w
  have hmetricEq :
      (fun ξ => inner ℝ (lowMetricField T a A σ hσ ξ
        (H01_gradient Q (H01_test Q I.w) ξ)) (H01_gradient Q I.z ξ))
        =ᵐ[volume.restrict (Q : Set (E d))]
      (fun ξ => inner ℝ (lowMetricField T a A σ hσ ξ (gradient I.w ξ)) (gradient g ξ)) := by
    filter_upwards [ae_restrict_of_ae hwgrad,ae_restrict_of_ae hgradient] with ξ hξ hζ
    rw [hξ,hζ]
  have hintegrable := inserted_metric_pair_integrable T hL hT hF a A hA hAi σ hσ Q
    I.bounded.isCompact_closure hpatch hw hg I.w.hasCompactSupport hgs
  have hpair := insertedChartH01_dirichlet_normalized hd T hL hT hConvex hF a A hA hAi
    σ hσ Q I.bounded.isCompact_closure hpatch hw hg I.w.hasCompactSupport hgs
    I.w.tsupport_subset hgin Ω hΩ
  refine ⟨CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch,W,Z,?_,?_,?_,?_,?_,?_,?_⟩
  · exact insertedChartH01_value_ae T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport hwin Ω hΩ
  · dsimp only [Z]
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (σ^(d-2))⁻¹ (H01_value Ω Z₀),hvZ₀] with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  · exact insertedChartH01_gradient_ae T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport hwin Ω hΩ
  · dsimp only [Z]
    rw [map_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (σ^(d-2))⁻¹ (H01_gradient Ω Z₀)),hgZ₀]
      with x hx hy
    rw [hx,Pi.smul_apply,hy]
  · exact hintegrable.congr hmetricEq.symm
  · exact hpair.trans (integral_congr_ae hmetricEq.symm)
  · intro x
    exact compactChartPush_abs_le T _ zero_le_one
      (fun y => canonical_source_abs_le I ((lowAffineInsertion a A σ hσ).symm y)) x

end RitzPk.Completion.Geometry.Host
