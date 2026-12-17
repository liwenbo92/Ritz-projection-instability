import RitzPk.Completion.Geometry.HostCompactPairing
import RitzPk.Completion.Geometry.HostAffineCompactTransport
import RitzPk.Completion.Geometry.HostLowMetricIntegral
import RitzPk.Completion.Geometry.HostPairingPerturbation

/-!
# Exact physical pairing after the actual normalized insertion

The nonlinear chart and affine insertion are the literal maps already
constructed. The determinant and two inverse-length factors give the
physical factor sigma^(d-2); no determinant is silently normalized to
one. Both physical H01 fields retain their actual global gradients.

The coefficient pairing is genuinely integrable. Scaling the entire
actual physical dual by the inverse power cancels the physical factor.
The original HostCompletion imposes no uniform norm bound on this dual.

These are analytic pairing identities. They do not supply a completed
mapped mesh, full-Pk membership or arbitrary free-probe pullback.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

/-- The actual inverse affine image transports a null set when an AE
statement is pulled through the forward insertion. -/
theorem lowAffineInsertion_ae_forward (p : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) {P : E d → Prop} (hP : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ ξ ∂volume, P (lowAffineInsertion p A σ hσ ξ) := by
  let N := {y : E d | ¬ P y}
  have hN : volume N=0 := by simpa only [N] using ae_iff.mp hP
  have hi : volume ((lowAffineInsertion p A σ hσ).symm '' N)=0 :=
    lipschitzOn_image_null (lowAffineInsertion_symm_lipschitz p A σ hσ).lipschitzOnWith hN
  apply ae_iff.mpr
  apply measure_mono_null _ hi
  intro ξ hξ
  exact ⟨lowAffineInsertion p A σ hσ ξ,hξ,
    (lowAffineInsertion p A σ hσ).symm_apply_apply ξ⟩

theorem adjoint_comp_apply (A B : E d →L[ℝ] E d) (u : E d) :
    (A.comp B).adjoint u=B.adjoint (A.adjoint u) := by
  apply ext_inner_right ℝ
  intro v
  simp only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]

theorem coefficientFromFactors_pairing_left (M K : E d →L[ℝ] E d) (u v : E d) :
    inner ℝ (coefficientFromFactors M K u) v=
      |M.det| * inner ℝ (K.adjoint u) (K.adjoint v) := by
  calc
    _ = inner ℝ v (coefficientFromFactors M K u) := real_inner_comm _ _
    _ = |M.det| * inner ℝ (K.adjoint v) (K.adjoint u) := coefficientFromFactors_pairing M K v u
    _ = _ := congrArg (fun r : ℝ => |M.det| * r) (real_inner_comm _ _)

/-- Actual affine Jacobian times both inverse-length factors. The
matrix D is the actual forward derivative in the application; this
algebraic identity does not replace it by an assumed normalized matrix. -/
theorem lowAffineInsertion_pair_factor (hd : 2≤d) (A : E d ≃L[ℝ] E d)
    {σ : ℝ} (hσ : 0<σ) (D : E d →L[ℝ] E d) :
    |(σ • A.symm.toContinuousLinearMap).det| * |D.det| * σ⁻¹*σ⁻¹=
      σ^(d-2)*|(D.comp A.symm.toContinuousLinearMap).det| := by
  have hJ : |(σ • A.symm.toContinuousLinearMap).det|=
      σ^d*|A.symm.toContinuousLinearMap.det| := by
    change |(σ • A.symm.toContinuousLinearMap.toLinearMap).det|=_
    rw [LinearMap.det_smul,finrank_euclideanSpace_fin,abs_mul,
      abs_of_pos (pow_pos hσ d)]
  have hDA : |(D.comp A.symm.toContinuousLinearMap).det|=
      |D.det| * |A.symm.toContinuousLinearMap.det| := by
    change |(D.toLinearMap.comp A.symm.toContinuousLinearMap.toLinearMap).det|=_
    rw [LinearMap.det_comp,abs_mul]
  have hp : σ^d=σ^(d-2)*σ^2 := by
    rw [← pow_add,Nat.sub_add_cancel hd]
  rw [hJ,hDA,hp]
  field_simp [hσ.ne']
  <;> ring

/-- The full actual coefficient identity, including both gradient
pullbacks. No small-error or harmonic-mode projection occurs here. -/
theorem inserted_referenceCompactPair_ae (hd : 2≤d) (T : MappedCell d)
    (p : E d) (A : E d ≃L[ℝ] E d) (σ : ℝ) (hσ : 0<σ)
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g) :
    ∀ᵐ ξ ∂volume,
      |(σ • A.symm.toContinuousLinearMap).det| *
        referenceCompactPair T (affineCompactPull p A σ hσ f)
          (affineCompactPull p A σ hσ g) (lowAffineInsertion p A σ hσ ξ)=
      σ^(d-2)*inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ)) (gradient g ξ) := by
  have hfAE := lowAffineInsertion_ae_forward p A σ hσ
    (affineCompactPull_gradient_ae p A σ hσ hf)
  have hgAE := lowAffineInsertion_ae_forward p A σ hσ
    (affineCompactPull_gradient_ae p A σ hσ hg)
  filter_upwards [hfAE,hgAE] with ξ hfy hgy
  simp only [AffineEquiv.symm_apply_apply] at hfy hgy
  have hcoefficient :
      inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ)) (gradient g ξ)=
      |((fderiv ℝ T.forward (lowAffineInsertion p A σ hσ ξ)).comp
        A.symm.toContinuousLinearMap).det| *
        inner ℝ
          ((fderiv ℝ T.inverse (T.forward (lowAffineInsertion p A σ hσ ξ))).adjoint
            (A.toContinuousLinearMap.adjoint (gradient f ξ)))
          ((fderiv ℝ T.inverse (T.forward (lowAffineInsertion p A σ hσ ξ))).adjoint
            (A.toContinuousLinearMap.adjoint (gradient g ξ))) := by
    rw [lowMetricField,lowReferenceMetric,coefficientFromFactors_pairing_left]
    simp only [lowForwardFactor,lowInverseFactor,adjoint_comp_apply]
  rw [hcoefficient]
  simp only [referenceCompactPair,chartAdjointGradient,hfy,hgy,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  have hfactor := lowAffineInsertion_pair_factor hd A hσ
    (fderiv ℝ T.forward (lowAffineInsertion p A σ hσ ξ))
  calc
    _=(|(σ • A.symm.toContinuousLinearMap).det| *
        |(fderiv ℝ T.forward (lowAffineInsertion p A σ hσ ξ)).det| * σ⁻¹*σ⁻¹)*
        inner ℝ
          ((fderiv ℝ T.inverse (T.forward (lowAffineInsertion p A σ hσ ξ))).adjoint
            (A.toContinuousLinearMap.adjoint (gradient f ξ)))
          ((fderiv ℝ T.inverse (T.forward (lowAffineInsertion p A σ hσ ξ))).adjoint
            (A.toContinuousLinearMap.adjoint (gradient g ξ))) := by ring
    _=_ := by rw [hfactor]; ring

/-- Genuine integrability on the canonical open domain follows from
the actual coefficient field on its compact closure and the actual
compact Lipschitz gradients. No totalized integral is used as a bound. -/
theorem inserted_metric_pair_integrable (T : MappedCell d) {L : ℝ}
    (hL : 1≤L) (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) (σ : ℝ) (hσ : 0<σ)
    (Q : TopologicalSpace.Opens (E d)) (hQ : IsCompact (closure (Q : Set (E d))))
    (hpatch : lowAffineInsertion p A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g) :
    IntegrableOn (fun ξ => inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ))
      (gradient g ξ)) (Q : Set (E d)) volume := by
  have hB := MemLp.mono_measure
    (Measure.restrict_mono_set volume (subset_closure : (Q : Set (E d))⊆closure (Q : Set (E d))))
    (lowMetric_memLp T hL hT hF p A hA hAi σ hσ hQ hpatch)
  have hgf := (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hsf 2).restrict (Q : Set (E d))
  have hgg := (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hg hsg 2).restrict (Q : Set (E d))
  let gf := hgf.toLp (gradient f)
  let gg := hgg.toLp (gradient g)
  have hef : gf =ᵐ[volume.restrict (Q : Set (E d))] gradient f := MemLp.coeFn_toLp hgf
  have heg : gg =ᵐ[volume.restrict (Q : Set (E d))] gradient g := MemLp.coeFn_toLp hgg
  have hfbound : ∀ᵐ ξ ∂volume.restrict (Q : Set (E d)), ‖gf ξ‖≤(C:ℝ) := by
    filter_upwards [hef] with ξ hξ
    rw [hξ]
    exact gradient_lipschitz_bound hf ξ
  obtain ⟨hi,_⟩ := weighted_pair_error_le (lowMetricField T p A σ hσ) hB gf gg C.2 hfbound
  apply hi.congr
  filter_upwards [hef,heg] with ξ hξ hζ
  rw [hξ,hζ]

/-- Actual physical Dirichlet pairing with the original whole compact
dual. The source lies in Q; the dual is only required in closure Q. -/
theorem insertedChartH01_dirichlet (hd : 2≤d) (T : MappedCell d) {L : ℝ}
    (hL : 1≤L) (hT : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) (σ : ℝ) (hσ : 0<σ)
    (Q : TopologicalSpace.Opens (E d)) (hQ : IsCompact (closure (Q : Set (E d))))
    (hpatch : lowAffineInsertion p A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hfin : tsupport f⊆(Q : Set (E d))) (hgin : tsupport g⊆closure (Q : Set (E d)))
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    IntegrableOn (fun ξ => inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ))
      (gradient g ξ)) (Q : Set (E d)) volume ∧
    H01_dirichlet Ω
      (insertedChartH01 T hT hF p A σ hσ hpatch hf hsf (hfin.trans subset_closure) Ω hΩ)
      (insertedChartH01 T hT hF p A σ hσ hpatch hg hsg hgin Ω hΩ)=
      σ^(d-2)*∫ ξ in (Q : Set (E d)),
        inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ)) (gradient g ξ) := by
  refine ⟨inserted_metric_pair_integrable T hL hT hF p A hA hAi σ hσ Q hQ hpatch
    hf hg hsf hsg,?_⟩
  have hS : IsOpen (lowAffineInsertion p A σ hσ '' (Q : Set (E d))) :=
    (lowAffineInsertion p A σ hσ).toHomeomorphOfFiniteDimensional.isOpenMap _ Q.isOpen
  have hSsub : lowAffineInsertion p A σ hσ '' (Q : Set (E d))⊆interior T.refCell :=
    (image_mono subset_closure).trans hpatch
  have hsource : tsupport (affineCompactPull p A σ hσ f)⊆
      lowAffineInsertion p A σ hσ '' (Q : Set (E d)) :=
    (affineCompactPull_support p A σ hσ f).trans (image_mono hfin)
  have hdual := affineCompactPull_inside T p A σ hσ hpatch hgin
  obtain ⟨_,hpair⟩ := compactChartH01_dirichlet_reference T hT hConvex hF hS hSsub
    (affineCompactPull_lipschitz p A σ hσ hf) (affineCompactPull_lipschitz p A σ hσ hg)
    (affineCompactPull_compact p A σ hσ hsf) (affineCompactPull_compact p A σ hσ hsg)
    hsource hdual Ω hΩ
  calc
    _=∫ y in lowAffineInsertion p A σ hσ '' (Q : Set (E d)),
        referenceCompactPair T (affineCompactPull p A σ hσ f)
          (affineCompactPull p A σ hσ g) y := hpair
    _=|(σ • A.symm.toContinuousLinearMap).det| *
        ∫ ξ in (Q : Set (E d)),
          referenceCompactPair T (affineCompactPull p A σ hσ f)
            (affineCompactPull p A σ hσ g) (lowAffineInsertion p A σ hσ ξ) :=
      lowAffineInsertion_integral_image p A σ hσ Q.isOpen.measurableSet _
    _=∫ ξ in (Q : Set (E d)),|(σ • A.symm.toContinuousLinearMap).det| *
        referenceCompactPair T (affineCompactPull p A σ hσ f)
          (affineCompactPull p A σ hσ g) (lowAffineInsertion p A σ hσ ξ) :=
      (integral_const_mul _ _).symm
    _=∫ ξ in (Q : Set (E d)),σ^(d-2)*
        inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ)) (gradient g ξ) :=
      integral_congr_ae (ae_restrict_of_ae (inserted_referenceCompactPair_ae hd T p A σ hσ hf hg))
    _=_ := integral_const_mul _ _

/-- Scaling the entire actual physical dual cancels the exact physical
factor. Its value and support are not replaced by a normalized proxy. -/
theorem insertedChartH01_dirichlet_normalized (hd : 2≤d) (T : MappedCell d) {L : ℝ}
    (hL : 1≤L) (hT : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    (p : E d) (A : E d ≃L[ℝ] E d) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) (σ : ℝ) (hσ : 0<σ)
    (Q : TopologicalSpace.Opens (E d)) (hQ : IsCompact (closure (Q : Set (E d))))
    (hpatch : lowAffineInsertion p A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
    {f g : E d → ℝ} {C D : ℝ≥0} (hf : LipschitzWith C f) (hg : LipschitzWith D g)
    (hsf : HasCompactSupport f) (hsg : HasCompactSupport g)
    (hfin : tsupport f⊆(Q : Set (E d))) (hgin : tsupport g⊆closure (Q : Set (E d)))
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    H01_dirichlet Ω
      (insertedChartH01 T hT hF p A σ hσ hpatch hf hsf (hfin.trans subset_closure) Ω hΩ)
      ((σ^(d-2))⁻¹ •
        insertedChartH01 T hT hF p A σ hσ hpatch hg hsg hgin Ω hΩ)=
      ∫ ξ in (Q : Set (E d)),
        inner ℝ (lowMetricField T p A σ hσ ξ (gradient f ξ)) (gradient g ξ) := by
  have hpair := (insertedChartH01_dirichlet hd T hL hT hConvex hF p A hA hAi σ hσ
    Q hQ hpatch hf hg hsf hsg hfin hgin Ω hΩ).2
  have hscale : ∀ W Z : H01 Ω, H01_dirichlet Ω W ((σ^(d-2))⁻¹ • Z)=
      (σ^(d-2))⁻¹*H01_dirichlet Ω W Z := by
    intro W Z
    simp only [H01_dirichlet,map_smul,real_inner_smul_right]
  rw [hscale,hpair,← mul_assoc,inv_mul_cancel₀ (pow_pos hσ (d-2)).ne',one_mul]

end RitzPk.Completion.Geometry.Host
