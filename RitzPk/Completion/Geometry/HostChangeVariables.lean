import RitzPk.Completion.Geometry.HostDerivativeGate
import RitzMain.Analysis.SimplicialAffineP1
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Actual nonlinear change of variables on the prescribed closed chart

Rademacher holds on a full-measure subset, whereas Mathlib's Jacobian
theorem asks for pointwise differentiability on its measurable set. We
remove a measurable null envelope of the actual exceptional set. The
closed-cell Lipschitz map sends the removed set to a null set, so both
integrals extend back to the entire prescribed reference set and its
literal nonlinear image. No derivative is required on an interface.

The determinant is the actual Fréchet derivative of the unchanged map;
no averaged or selected affine matrix replaces it. This supplies the
integral transport ingredient only. All additive source is
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

theorem closedCell_ae_forward_differentiable_of_convex
    (T : MappedCell d) {L : ℝ} (hL : ClosedCellBiLipschitz T L)
    (hConvex : Convex ℝ T.refCell) :
    ∀ᵐ p ∂volume.restrict T.refCell, DifferentiableAt ℝ T.forward p := by
  have hInt : ∀ᵐ p ∂volume.restrict T.refCell, p ∈ interior T.refCell := by
    rw [convex_restrictVolume_eq_interior T.refCell hConvex]
    exact ae_restrict_mem isOpen_interior.measurableSet
  filter_upwards [hInt,closedCell_ae_forward_differentiable T hL] with p hp hd
  exact hd hp

/-- A measurable full-measure core with actual derivatives at every
point, and with a full-measure actual image. -/
theorem measurable_differentiable_core (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S ⊆ T.refCell) :
    ∃ G : Set (E d), MeasurableSet G ∧ G ⊆ S ∧
      G =ᵐ[volume] S ∧ (T.forward '' G) =ᵐ[volume] (T.forward '' S) ∧
      ∀ x ∈ G, DifferentiableAt ℝ T.forward x := by
  have hdiff := (closedCell_ae_forward_differentiable_of_convex T hL hConvex).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hsub))
  have hp := (ae_restrict_iff' hS).mp hdiff
  let N := {x : E d | ¬ (x ∈ S → DifferentiableAt ℝ T.forward x)}
  have hN : volume N=0 := by simpa only [N] using ae_iff.mp hp
  let N₀ := toMeasurable volume N
  have hN₀ : volume N₀=0 := by simpa only [N₀,measure_toMeasurable] using hN
  let G := S \ N₀
  have hG : MeasurableSet G := hS.diff (measurableSet_toMeasurable volume N)
  have hGS : G ⊆ S := diff_subset
  have hnot : ∀ᵐ x : E d ∂volume, x ∉ N₀ := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hN₀
  have hGae : G =ᵐ[volume] S := by
    filter_upwards [hnot] with x hx
    apply propext
    exact ⟨fun h => h.1, fun h => ⟨h,hx⟩⟩
  have hremoved : volume (S \ G)=0 := by
    apply measure_mono_null _ hN₀
    intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩
  have hImageRemoved : volume (T.forward '' (S \ G))=0 :=
    closedCell_image_null T hL (diff_subset.trans hsub) hremoved
  have hOutsideImage : ∀ᵐ y : E d ∂volume, y ∉ T.forward '' (S \ G) := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hImageRemoved
  have hImage : (T.forward '' G) =ᵐ[volume] (T.forward '' S) := by
    filter_upwards [hOutsideImage] with y hy
    apply propext
    constructor
    · exact fun h => Set.image_mono hGS h
    · rintro ⟨x,hx,rfl⟩
      have hxG : x ∈ G := by
        by_contra hn
        exact hy ⟨x,⟨hx,hn⟩,rfl⟩
      exact ⟨x,hxG,rfl⟩
  refine ⟨G,hG,hGS,hGae,hImage,?_⟩
  intro x hx
  by_contra hn
  apply hx.2
  exact subset_toMeasurable volume N (fun h => hn (h hx.1))

/-- The full nonlinear Bochner change of variables on any measurable
reference subset, including sets that meet closed-cell interfaces. -/
theorem closedCell_integral_image (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S ⊆ T.refCell)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : E d → F) :
    (∫ x in T.forward '' S, g x) =
      ∫ y in S, |(fderiv ℝ T.forward y).det| • g (T.forward y) := by
  obtain ⟨G,hG,hGS,hGae,hImage,hDiff⟩ :=
    measurable_differentiable_core T hL hConvex hS hsub
  calc
    (∫ x in T.forward '' S, g x) = ∫ x in T.forward '' G, g x := by
      rw [Measure.restrict_congr_set hImage]
    _ = ∫ y in G, |(fderiv ℝ T.forward y).det| • g (T.forward y) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hG
        (fun y hy => (hDiff y hy).hasFDerivAt.hasFDerivWithinAt)
        ((chart_forward_injOn T).mono (hGS.trans hsub)) g
    _ = ∫ y in S, |(fderiv ℝ T.forward y).det| • g (T.forward y) := by
      rw [Measure.restrict_congr_set hGae]

/-- The nonnegative version retains infinite integrals and therefore
can be used before an Lp or energy integrability estimate is established. -/
theorem closedCell_lintegral_image (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (hConvex : Convex ℝ T.refCell)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S ⊆ T.refCell)
    (g : E d → ℝ≥0∞) :
    (∫⁻ x in T.forward '' S, g x) =
      ∫⁻ y in S, ENNReal.ofReal |(fderiv ℝ T.forward y).det| * g (T.forward y) := by
  obtain ⟨G,hG,hGS,hGae,hImage,hDiff⟩ :=
    measurable_differentiable_core T hL hConvex hS hsub
  calc
    (∫⁻ x in T.forward '' S, g x) = ∫⁻ x in T.forward '' G, g x := by
      rw [Measure.restrict_congr_set hImage]
    _ = ∫⁻ y in G, ENNReal.ofReal |(fderiv ℝ T.forward y).det| * g (T.forward y) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hG
        (fun y hy => (hDiff y hy).hasFDerivAt.hasFDerivWithinAt)
        ((chart_forward_injOn T).mono (hGS.trans hsub)) g
    _ = ∫⁻ y in S, ENNReal.ofReal |(fderiv ℝ T.forward y).det| * g (T.forward y) := by
      rw [Measure.restrict_congr_set hGae]

end RitzPk.Completion.Geometry.Host
