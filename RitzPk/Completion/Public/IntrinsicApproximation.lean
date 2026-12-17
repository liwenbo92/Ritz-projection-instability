import RitzPk.Completion.Public.IntrinsicNodalError

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Classical NNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem affineInterior_test_approximation (κ : ℝ) (hκ : 0 < κ)
    (B : AffineInteriorFamily Ω κ) (φ : TestFunction Ω ℝ ⊤)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∃ v : ((B.mesh J).pkStage 1).V,
      ‖H01_test Ω φ-(show H01 Ω from v.val)‖ < ε := by
  obtain ⟨δ,hδ,hK,hKΩ⟩ := compact_test_support_enlargement Ω φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ) ⊆ K := self_subset_cthickening _
  have htestOrder : ContDiff ℝ 2 (φ : E d → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    htestOrder.fderiv_right (by norm_num)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hD one_ne_zero
  let Γ : ℝ≥0 := ⟨κ,hκ.le⟩
  let H (J : ℕ) : ℝ≥0 := ⟨max (B.mesh J).maxDiameter 0,le_max_right _ _⟩
  have hH : Tendsto (fun J => (H J : ℝ)) atTop (𝓝 0) := by
    simpa only [H,max_self] using! B.fine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have herr : Tendsto (fun J =>
      ((C : ℝ)*(H J : ℝ)^2+((d+1 : ℕ) : ℝ)*κ*(C : ℝ)*(H J : ℝ))*
        ‖compactIndicatorL2 K hK‖) atTop (𝓝 0) := by
    have hv := (hH.pow 2).const_mul (C : ℝ)
    have hg := hH.const_mul (((d+1 : ℕ) : ℝ)*κ*(C : ℝ))
    simpa only [zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_add,zero_mul] using
      (hv.add hg).mul_const ‖compactIndicatorL2 K hK‖
  filter_upwards [B.eventuallyAffine K hK hKΩ,
    B.fine.eventually (gt_mem_nhds hδ),herr.eventually (gt_mem_nhds hε)]
    with J hnear hsmall herror
  have hdiam : ∀ i, Metric.diam ((B.mesh J).T i).cell ≤ (H J : ℝ) := by
    intro i
    exact (IntrinsicHost.cell_diameter_le_maximum (B.mesh J) i).trans (le_max_left _ _)
  have hstar : ∀ (i : Fin (B.mesh J).n)
      (ha : (B.mesh J).WholeMapAffine i) (j : Fin (d+1)),
      φ (AvailableHost.physicalBasis (B.mesh J) i ha j) ≠ 0 →
        ((B.mesh J).T i).cell ⊆ K :=
    IntrinsicNodal.active_cell_subset_thickening (B.mesh J) (φ : E d → ℝ) hsmall.le
  obtain ⟨u,hu⟩ := IntrinsicNodal.H01_interpolation_error (B.mesh J) (B.faceToFace J)
    φ hC (show (B.mesh J).ShapeBound Γ from B.shape J) hdiam K hK hKΩ hφK hnear hstar
  exact ⟨u,hu.trans_lt herror⟩

/-- Original I-AFFINE-INTERIOR-DENSITY interface, with every stated
hypothesis retained. The proof constructs actual all-later approximants;
it makes no density inference from fineness alone. -/
theorem affineInterior_P1_approximation_from_nodal (hd : 2 ≤ d) (κ : ℝ) (hκ : 0 < κ)
    (B : AffineInteriorFamily Ω κ) : MeshApproximation B.mesh (fun _ _ => 1) := by
  exact allLater_H01Approximation_of_tests Ω (fun J => ((B.mesh J).pkStage 1).V)
    (affineInterior_test_approximation κ hκ B)

end RitzPk.Completion.Public
