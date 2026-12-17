import RitzPk.Completion.Geometry.HostChangeVariables

/-!
# Actual inverse Jacobian on interior physical subsets

The physical closed cell need not be convex, and the original forward
representative need not be globally measurable. We therefore do not
manufacture a reversed MappedCell. On an actual measurable subset of the
physical interior, the original inverse has a genuine Rademacher gate.
Its actual Lipschitz null transport and injectivity give the inverse
Jacobian formula directly, including the entire selected subset.

No ambient extension or differentiability on interfaces is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ}

theorem inverse_measurable_differentiable_core (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆interior T.cell) :
    ∃ G : Set (E d), MeasurableSet G ∧ G⊆S ∧
      G=ᵐ[volume] S ∧ (T.inverse '' G)=ᵐ[volume] (T.inverse '' S) ∧
      ∀ x∈G, DifferentiableAt ℝ T.inverse x := by
  have hraw := (closedCell_ae_inverse_differentiable T hL).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (hsub.trans interior_subset)))
  have hdiff : ∀ᵐ x ∂volume.restrict S,DifferentiableAt ℝ T.inverse x := by
    filter_upwards [hraw,ae_restrict_mem hS] with x hx hxs
    exact hx (hsub hxs)
  have hp := (ae_restrict_iff' hS).mp hdiff
  let N := {x : E d | ¬(x∈S → DifferentiableAt ℝ T.inverse x)}
  have hN : volume N=0 := by simpa only [N] using ae_iff.mp hp
  let N₀ := toMeasurable volume N
  have hN₀ : volume N₀=0 := by simpa only [N₀,measure_toMeasurable] using hN
  let G := S\N₀
  have hG : MeasurableSet G := hS.diff (measurableSet_toMeasurable volume N)
  have hGS : G⊆S := diff_subset
  have hnot : ∀ᵐ x : E d ∂volume,x∉N₀ := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hN₀
  have hGae : G=ᵐ[volume] S := by
    filter_upwards [hnot] with x hx
    apply propext
    exact ⟨fun h => h.1, fun h => ⟨h,hx⟩⟩
  have hremoved : volume (S\G)=0 := by
    apply measure_mono_null _ hN₀
    intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩
  have hImageRemoved : volume (T.inverse '' (S\G))=0 :=
    closedCell_inverse_image_null T hL
      (diff_subset.trans (hsub.trans interior_subset)) hremoved
  have hOutsideImage : ∀ᵐ y : E d ∂volume,y∉T.inverse '' (S\G) := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hImageRemoved
  have hImage : (T.inverse '' G)=ᵐ[volume] (T.inverse '' S) := by
    filter_upwards [hOutsideImage] with y hy
    apply propext
    constructor
    · exact fun h => Set.image_mono hGS h
    · rintro ⟨x,hx,rfl⟩
      have hxG : x∈G := by
        by_contra hn
        exact hy ⟨x,⟨hx,hn⟩,rfl⟩
      exact ⟨x,hxG,rfl⟩
  refine ⟨G,hG,hGS,hGae,hImage,?_⟩
  intro x hx
  by_contra hn
  apply hx.2
  exact subset_toMeasurable volume N (fun h => hn (h hx.1))

/-- The literal inverse Jacobian formula on any actual interior
physical subset, without convexity of the physical cell. -/
theorem closedCell_inverse_integral_image (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆interior T.cell)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (g : E d → V) :
    (∫ y in T.inverse '' S,g y)=
      ∫ x in S,|(fderiv ℝ T.inverse x).det| • g (T.inverse x) := by
  obtain ⟨G,hG,hGS,hGae,hImage,hDiff⟩ :=
    inverse_measurable_differentiable_core T hL hS hsub
  calc
    _=∫ y in T.inverse '' G,g y := by rw [Measure.restrict_congr_set hImage]
    _=∫ x in G,|(fderiv ℝ T.inverse x).det| • g (T.inverse x) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume hG
        (fun x hx => (hDiff x hx).hasFDerivAt.hasFDerivWithinAt)
        ((chart_inverse_injOn T).mono (hGS.trans (hsub.trans interior_subset))) g
    _=∫ x in S,|(fderiv ℝ T.inverse x).det| • g (T.inverse x) := by
      rw [Measure.restrict_congr_set hGae]

/-- Nonnegative inverse transport is available before integrability
has been established. It uses the actual determinant of DG. -/
theorem closedCell_inverse_lintegral_image (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    {S : Set (E d)} (hS : MeasurableSet S) (hsub : S⊆interior T.cell)
    (g : E d → ℝ≥0∞) :
    (∫⁻ y in T.inverse '' S,g y)=
      ∫⁻ x in S,ENNReal.ofReal |(fderiv ℝ T.inverse x).det| * g (T.inverse x) := by
  obtain ⟨G,hG,hGS,hGae,hImage,hDiff⟩ :=
    inverse_measurable_differentiable_core T hL hS hsub
  calc
    _=∫⁻ y in T.inverse '' G,g y := by rw [Measure.restrict_congr_set hImage]
    _=∫⁻ x in G,ENNReal.ofReal |(fderiv ℝ T.inverse x).det| * g (T.inverse x) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hG
        (fun x hx => (hDiff x hx).hasFDerivAt.hasFDerivWithinAt)
        ((chart_inverse_injOn T).mono (hGS.trans (hsub.trans interior_subset))) g
    _=∫⁻ x in S,ENNReal.ofReal |(fderiv ℝ T.inverse x).det| * g (T.inverse x) := by
      rw [Measure.restrict_congr_set hGae]

end RitzPk.Completion.Geometry.Host
