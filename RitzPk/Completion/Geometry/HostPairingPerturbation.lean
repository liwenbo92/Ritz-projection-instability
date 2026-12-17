import RitzPk.Geometry.HostCompletion
import RitzMain.Analysis.LpZeroExtension
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal

variable {d : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The measurable vector error is in L2 because its second factor is
bounded almost everywhere. Both factors are the actual functions. -/
theorem coefficientError_memLp (B : α → E d →L[ℝ] E d)
    (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2 μ)
    (g : Lp (E d) 2 μ) {M : ℝ} (hM : 0≤M)
    (hg : ∀ᵐ x ∂μ, ‖g x‖≤M) :
    MemLp (fun x => (B x-ContinuousLinearMap.id ℝ (E d)) (g x)) 2 μ := by
  have hm : AEStronglyMeasurable
      (fun x => (B x-ContinuousLinearMap.id ℝ (E d)) (g x)) μ := by
    have happly : Continuous (fun p : (E d →L[ℝ] E d) × E d => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact happly.comp_aestronglyMeasurable
      (hB.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g))
  apply (hB.const_smul M).mono hm
  filter_upwards [hg] with x hx
  calc
    ‖(B x-ContinuousLinearMap.id ℝ (E d)) (g x)‖ ≤
        ‖B x-ContinuousLinearMap.id ℝ (E d)‖*‖g x‖ :=
      (B x-ContinuousLinearMap.id ℝ (E d)).le_opNorm _
    _ ≤ ‖B x-ContinuousLinearMap.id ℝ (E d)‖*M :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = ‖(M • (fun x => B x-ContinuousLinearMap.id ℝ (E d))) x‖ := by
      simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hM]
      ring

/-- The weighted integral is genuinely integrable. Its error is bounded
by the L2 operator error times the bounded first gradient and the L2
second gradient. The integral is not allowed to default to zero. -/
theorem weighted_pair_error_le (B : α → E d →L[ℝ] E d)
    (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2 μ)
    (g z : Lp (E d) 2 μ) {M : ℝ} (hM : 0≤M)
    (hg : ∀ᵐ x ∂μ, ‖g x‖≤M) :
    Integrable (fun x => inner ℝ (B x (g x)) (z x)) μ ∧
      |(∫ x, inner ℝ (B x (g x)) (z x) ∂μ)-
        (∫ x, inner ℝ (g x) (z x) ∂μ)| ≤
        M*‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖*‖z‖ := by
  let e : Lp (E d) 2 μ :=
    (coefficientError_memLp B hB g hM hg).toLp
      (fun x => (B x-ContinuousLinearMap.id ℝ (E d)) (g x))
  have he : e =ᵐ[μ] (fun x => (B x-ContinuousLinearMap.id ℝ (E d)) (g x)) :=
    MemLp.coeFn_toLp _
  have heNorm : ‖e‖ ≤ M*‖hB.toLp
      (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [he,MemLp.coeFn_toLp hB,hg] with x hex hBx hgx
    rw [hex,hBx]
    calc
      ‖(B x-ContinuousLinearMap.id ℝ (E d)) (g x)‖ ≤
          ‖B x-ContinuousLinearMap.id ℝ (E d)‖*‖g x‖ :=
        (B x-ContinuousLinearMap.id ℝ (E d)).le_opNorm _
      _ ≤ ‖B x-ContinuousLinearMap.id ℝ (E d)‖*M :=
        mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
      _ = M*‖B x-ContinuousLinearMap.id ℝ (E d)‖ := mul_comm _ _
  have hiError : Integrable
      (fun x => inner ℝ ((B x-ContinuousLinearMap.id ℝ (E d)) (g x)) (z x)) μ := by
    apply (L2.integrable_inner (𝕜 := ℝ) e z).congr
    filter_upwards [he] with x hx
    rw [hx]
  have hiBase := L2.integrable_inner (𝕜 := ℝ) g z
  have hsum : (fun x => inner ℝ ((B x-ContinuousLinearMap.id ℝ (E d)) (g x)) (z x)+
      inner ℝ (g x) (z x)) = (fun x => inner ℝ (B x (g x)) (z x)) := by
    funext x
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      inner_sub_left,sub_add_cancel]
  have hiWeighted : Integrable (fun x => inner ℝ (B x (g x)) (z x)) μ := by
    rw [← hsum]
    exact hiError.add hiBase
  have herror : (∫ x, inner ℝ (B x (g x)) (z x) ∂μ)-
      (∫ x, inner ℝ (g x) (z x) ∂μ) = inner ℝ e z := by
    rw [← hsum,integral_add hiError hiBase,add_sub_cancel_right,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨hiWeighted,?_⟩
  rw [herror]
  exact (abs_real_inner_le_norm e z).trans
    (mul_le_mul_of_nonneg_right heNorm (norm_nonneg z))

variable {Q : TopologicalSpace.Opens (E d)}

/-- Restriction does not shrink the norm of an H01 gradient, because its
ambient representative already vanishes outside this same domain. -/
theorem h01_restricted_gradient_norm (u : H01 Q) :
    ‖restrictL2 (Q : Set (E d)) (H01_gradient Q u)‖=‖H01_gradient Q u‖ := by
  rw [← zeroExtendL2_norm (Q : Set (E d)) Q.isOpen.measurableSet,
    zeroExtendL2_restrictL2 (Q : Set (E d)) Q.isOpen.measurableSet
      (H01_gradient Q u) (H01_zero_outside Q u.property).2]

/-- The actual H01 Dirichlet pairing, with an L2 metric error on Q.
No alternative norm, dual, or supported representative is selected. -/
theorem h01_weighted_pair_error_le (B : E d → E d →L[ℝ] E d)
    (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2
      (volume.restrict (Q : Set (E d))))
    (u z : H01 Q) {M : ℝ} (hM : 0≤M)
    (hu : ∀ᵐ x ∂volume.restrict (Q : Set (E d)), ‖H01_gradient Q u x‖≤M) :
    IntegrableOn (fun x => inner ℝ (B x (H01_gradient Q u x))
      (H01_gradient Q z x)) (Q : Set (E d)) volume ∧
      |(∫ x in (Q : Set (E d)), inner ℝ (B x (H01_gradient Q u x))
        (H01_gradient Q z x))-H01_dirichlet Q u z| ≤
        M*‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖*
          ‖H01_gradient Q z‖ := by
  let gu := restrictL2 (Q : Set (E d)) (H01_gradient Q u)
  let gz := restrictL2 (Q : Set (E d)) (H01_gradient Q z)
  have hgu : gu =ᵐ[volume.restrict (Q : Set (E d))] H01_gradient Q u :=
    restrictL2_coeFn _ _
  have hgz : gz =ᵐ[volume.restrict (Q : Set (E d))] H01_gradient Q z :=
    restrictL2_coeFn _ _
  have hguBound : ∀ᵐ x ∂volume.restrict (Q : Set (E d)), ‖gu x‖≤M := by
    filter_upwards [hgu,hu] with x hx hux
    simpa only [hx] using hux
  obtain ⟨hi,herr⟩ := weighted_pair_error_le B hB gu gz hM hguBound
  have heq : (fun x => inner ℝ (B x (gu x)) (gz x)) =ᵐ[
      volume.restrict (Q : Set (E d))]
      (fun x => inner ℝ (B x (H01_gradient Q u x)) (H01_gradient Q z x)) := by
    filter_upwards [hgu,hgz] with x hx hy
    rw [hx,hy]
  have hbase : (∫ x in (Q : Set (E d)), inner ℝ (gu x) (gz x))=
      H01_dirichlet Q u z := by
    rw [H01_dirichlet_eq_setIntegral Q u z]
    apply integral_congr_ae
    filter_upwards [hgu,hgz] with x hx hy
    rw [hx,hy]
  rw [integral_congr_ae heq,hbase] at herr
  have hn : ‖gz‖=‖H01_gradient Q z‖ := h01_restricted_gradient_norm z
  rw [hn] at herr
  exact ⟨hi.congr heq,herr⟩

/-- The full free probe uses its given restricted L2 gradient; a boundary
condition is neither supplied nor inferred. -/
theorem freeProbe_weighted_pair_error_le {Msh : MappedMesh Q}
    {degree : Fin Msh.n → ℕ} (v : FreeMappedProbe Msh degree) (z : H01 Q)
    (B : E d → E d →L[ℝ] E d)
    (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2
      (volume.restrict (Q : Set (E d))))
    {M : ℝ} (hM : 0≤M)
    (hv : ∀ᵐ x ∂volume.restrict (Q : Set (E d)), ‖v.gradient x‖≤M) :
    IntegrableOn (fun x => inner ℝ (B x (v.gradient x)) (H01_gradient Q z x))
      (Q : Set (E d)) volume ∧
      |(∫ x in (Q : Set (E d)), inner ℝ (B x (v.gradient x))
        (H01_gradient Q z x))-freeMappedPair v z| ≤
        M*‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖*
          ‖H01_gradient Q z‖ := by
  let gz := restrictL2 (Q : Set (E d)) (H01_gradient Q z)
  have hgz : gz =ᵐ[volume.restrict (Q : Set (E d))] H01_gradient Q z :=
    restrictL2_coeFn _ _
  obtain ⟨hi,herr⟩ := weighted_pair_error_le B hB v.gradient gz hM hv
  have hw : (fun x => inner ℝ (B x (v.gradient x)) (gz x)) =ᵐ[
      volume.restrict (Q : Set (E d))]
      (fun x => inner ℝ (B x (v.gradient x)) (H01_gradient Q z x)) := by
    filter_upwards [hgz] with x hx
    rw [hx]
  have hbase : (∫ x in (Q : Set (E d)), inner ℝ (v.gradient x) (gz x))=
      freeMappedPair v z := by
    apply integral_congr_ae
    filter_upwards [hgz] with x hx
    rw [hx]
  rw [integral_congr_ae hw,hbase] at herr
  have hn : ‖gz‖=‖H01_gradient Q z‖ := h01_restricted_gradient_norm z
  rw [hn] at herr
  exact ⟨hi.congr hw,herr⟩

end RitzPk.Completion.Geometry.Host
