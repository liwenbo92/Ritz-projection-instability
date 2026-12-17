import RitzPk.Completion.Geometry.HostCompactTransport
import RitzPk.Completion.Geometry.HostLowNormalization

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

theorem lowAffineInsertion_symm_apply (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (y : E d) :
    (lowAffineInsertion p A σ hσ).symm y=σ⁻¹ • A (y-p) := by
  apply (lowAffineInsertion p A σ hσ).injective
  simp only [AffineEquiv.apply_symm_apply,lowAffineInsertion_apply,map_smul,
    A.symm_apply_apply,smul_smul,mul_inv_cancel₀ hσ.ne',one_smul]
  abel

theorem lowAffineInsertion_lipschitz (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) :
    LipschitzWith (‖σ‖₊*‖A.symm.toContinuousLinearMap‖₊)
      (lowAffineInsertion p A σ hσ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : lowAffineInsertion p A σ hσ x-lowAffineInsertion p A σ hσ y=
      σ • A.symm (x-y) := by
    simp only [lowAffineInsertion_apply,map_sub,smul_sub]
    abel
  rw [dist_eq_norm,he,norm_smul]
  simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_assoc] using!
    mul_le_mul_of_nonneg_left (A.symm.toContinuousLinearMap.le_opNorm (x-y)) (norm_nonneg σ)

theorem lowAffineInsertion_symm_lipschitz (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) :
    LipschitzWith (‖σ⁻¹‖₊*‖A.toContinuousLinearMap‖₊)
      (lowAffineInsertion p A σ hσ).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have he : (lowAffineInsertion p A σ hσ).symm x-
      (lowAffineInsertion p A σ hσ).symm y=σ⁻¹ • A (x-y) := by
    simp only [lowAffineInsertion_symm_apply,← smul_sub,← map_sub,sub_sub_sub_cancel_right]
  rw [dist_eq_norm,he,norm_smul]
  simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_assoc] using!
    mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm (x-y)) (norm_nonneg σ⁻¹)

theorem lowAffineInsertion_symm_hasFDerivAt (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (y : E d) :
    HasFDerivAt (lowAffineInsertion p A σ hσ).symm
      (σ⁻¹ • A.toContinuousLinearMap) y := by
  have hl : HasFDerivAt (fun z => A (z-p)) A.toContinuousLinearMap y := by
    simpa only [id_eq,Function.comp_def,ContinuousLinearMap.comp_id] using!
      A.toContinuousLinearMap.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
  change HasFDerivAt (fun z => (lowAffineInsertion p A σ hσ).symm z) _ y
  simpa only [lowAffineInsertion_symm_apply] using! hl.const_smul σ⁻¹

/-- The actual forward affine map transports the exceptional set for
composition with its inverse. No measure-preservation factor is assumed. -/
theorem lowAffineInsertion_ae_inverse (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {P : E d → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ y ∂volume, P ((lowAffineInsertion p A σ hσ).symm y) := by
  let N := {x : E d | ¬ P x}
  have hN : volume N=0 := by simpa only [N] using ae_iff.mp hP
  have hi : volume (lowAffineInsertion p A σ hσ '' N)=0 :=
    lipschitzOn_image_null (lowAffineInsertion_lipschitz p A σ hσ).lipschitzOnWith hN
  apply ae_iff.mpr
  apply measure_mono_null _ hi
  intro y hy
  exact ⟨(lowAffineInsertion p A σ hσ).symm y,hy,
    (lowAffineInsertion p A σ hσ).apply_symm_apply y⟩

def affineCompactPull (p : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    (f : E d → ℝ) : E d → ℝ :=
  f ∘ (lowAffineInsertion p A σ hσ).symm

theorem affineCompactPull_on_insertion (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (f : E d → ℝ) (ξ : E d) :
    affineCompactPull p A σ hσ f (lowAffineInsertion p A σ hσ ξ)=f ξ := by
  simp only [affineCompactPull,Function.comp_apply,AffineEquiv.symm_apply_apply]

theorem affineCompactPull_lipschitz (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    LipschitzWith (C*(‖σ⁻¹‖₊*‖A.toContinuousLinearMap‖₊))
      (affineCompactPull p A σ hσ f) :=
  hf.comp (lowAffineInsertion_symm_lipschitz p A σ hσ)

theorem affineCompactPull_support (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (f : E d → ℝ) :
    tsupport (affineCompactPull p A σ hσ f)⊆
      lowAffineInsertion p A σ hσ '' tsupport f := by
  intro y hy
  have hpre := tsupport_comp_subset_preimage f
    (lowAffineInsertion p A σ hσ).symm.toAffineMap.continuous_of_finiteDimensional hy
  exact ⟨(lowAffineInsertion p A σ hσ).symm y,hpre,
    (lowAffineInsertion p A σ hσ).apply_symm_apply y⟩

theorem affineCompactPull_compact (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {f : E d → ℝ} (hs : HasCompactSupport f) :
    HasCompactSupport (affineCompactPull p A σ hσ f) :=
  hs.comp_homeomorph (lowAffineInsertion p A σ hσ).toHomeomorphOfFiniteDimensional.symm

/-- Both the actual inverse matrix and inverse length scale appear in
the gradient. The exceptional set is transported by the preceding
literal affine null-set argument. -/
theorem affineCompactPull_gradient_ae (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    gradient (affineCompactPull p A σ hσ f) =ᵐ[volume]
      (fun y => σ⁻¹ • A.toContinuousLinearMap.adjoint
        (gradient f ((lowAffineInsertion p A σ hσ).symm y))) := by
  filter_upwards [lowAffineInsertion_ae_inverse p A σ hσ
    (hf.ae_differentiableAt (μ := volume))] with y hy
  have hderiv := hy.hasFDerivAt.comp y (lowAffineInsertion_symm_hasFDerivAt p A σ hσ y)
  apply ext_inner_right ℝ
  intro v
  unfold affineCompactPull
  rw [inner_gradient_left,hderiv.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,map_smul,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,smul_eq_mul]

theorem affineCompactPull_inside (T : MappedCell d) (p : E d)
    (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ) {Q : Set (E d)}
    (hpatch : lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell)
    {f : E d → ℝ} (hs : tsupport f⊆Q) :
    tsupport (affineCompactPull p A σ hσ f)⊆interior T.refCell :=
  (affineCompactPull_support p A σ hσ f).trans ((image_mono hs).trans hpatch)

/-- The actual physical field after both affine insertion and the
literal original inverse chart. This is an H01 constructor, not a
completed-mesh or polynomial-membership assertion. -/
def insertedChartH01 (T : MappedCell d) {L : ℝ} (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    {Q : Set (E d)} (hpatch : lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell)
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hin : tsupport f⊆Q)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) : H01 Ω :=
  compactChartH01 T hT hF (affineCompactPull_lipschitz p A σ hσ hf)
    (affineCompactPull_compact p A σ hσ hs) (affineCompactPull_inside T p A σ hσ hpatch hin)
    Ω hΩ

theorem insertedChartH01_value_ae (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    {Q : Set (E d)} (hpatch : lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell)
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hin : tsupport f⊆Q)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    (H01_value Ω (insertedChartH01 T hT hF p A σ hσ hpatch hf hs hin Ω hΩ) : E d → ℝ)
      =ᵐ[volume] compactChartPush T (affineCompactPull p A σ hσ f) :=
  compactChartH01_value_ae T hT hF (affineCompactPull_lipschitz p A σ hσ hf)
    (affineCompactPull_compact p A σ hσ hs) (affineCompactPull_inside T p A σ hσ hpatch hin)
    Ω hΩ

/-- The complete true physical gradient after both actual maps. -/
theorem insertedChartH01_gradient_ae (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    {Q : Set (E d)} (hpatch : lowAffineInsertion p A σ hσ '' Q⊆interior T.refCell)
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hin : tsupport f⊆Q)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    (H01_gradient Ω (insertedChartH01 T hT hF p A σ hσ hpatch hf hs hin Ω hΩ) : E d → E d)
      =ᵐ[volume.restrict (interior T.cell)]
        (fun x => σ⁻¹ • (fderiv ℝ T.inverse x).adjoint
          (A.toContinuousLinearMap.adjoint
            (gradient f ((lowAffineInsertion p A σ hσ).symm (T.inverse x))))) := by
  have hphysical := compactChartH01_gradient_ae T hT hF
    (affineCompactPull_lipschitz p A σ hσ hf) (affineCompactPull_compact p A σ hσ hs)
    (affineCompactPull_inside T p A σ hσ hpatch hin) Ω hΩ
  have hpull := (closedCell_ae_inverse T hT (ae_restrict_of_ae
    (affineCompactPull_gradient_ae p A σ hσ hf))).filter_mono
      (ae_mono (Measure.restrict_mono_set volume interior_subset))
  filter_upwards [hphysical,hpull] with x hx hy
  unfold insertedChartH01
  erw [hx,hy,map_smul]

end RitzPk.Completion.Geometry.Host
