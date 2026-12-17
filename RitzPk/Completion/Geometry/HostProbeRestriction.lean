import RitzPk.Completion.Geometry.SupportedPositiveLift
import RitzPk.Completion.Core.AffineInsertionCertificate
import RitzMain.Analysis.LpZeroExtension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

def restrictLocalField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D Ω : TopologicalSpace.Opens (E d))
    (v : Lp F 2 (volume.restrict (Ω : Set (E d)))) :
    Lp F 2 (volume.restrict (D : Set (E d))) :=
  restrictL2 (D : Set (E d))
    (zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet v)

theorem restrictLocalField_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hDΩ : D ≤ Ω) (v : Lp F 2 (volume.restrict (Ω : Set (E d)))) :
    restrictLocalField D Ω v =ᵐ[volume.restrict (D : Set (E d))] v := by
  filter_upwards [restrictL2_coeFn (D : Set (E d))
      (zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet v),
    ae_restrict_of_ae (zeroExtendL2_coeFn (Ω : Set (E d)) Ω.isOpen.measurableSet v),
    ae_restrict_mem D.isOpen.measurableSet] with x hr he hx
  change restrictL2 _ _ x=v x
  rw [hr,he,indicator_of_mem (hDΩ hx)]

theorem restrictLocalField_eLpNorm_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hDΩ : D ≤ Ω) (v : Lp F 2 (volume.restrict (Ω : Set (E d)))) (p : ℝ≥0∞) :
    eLpNorm (restrictLocalField D Ω v : E d → F) p (volume.restrict (D : Set (E d))) ≤
      eLpNorm (v : E d → F) p (volume.restrict (Ω : Set (E d))) := by
  rw [eLpNorm_congr_ae (restrictLocalField_ae hDΩ v)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hDΩ)

private theorem integral_test_derivative_superdomain
    (φ : TestFunction D ℝ ⊤) {A : Set (E d)} (hDA : (D : Set (E d)) ⊆ A)
    (f : E d → ℝ) (v : E d) :
    (∫ x in A, f x*fderiv ℝ (φ : E d → ℝ) x v) =
      ∫ x : E d, f x*fderiv ℝ (φ : E d → ℝ) x v := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxs : x ∉ tsupport (φ : E d → ℝ) := fun h => hx (hDA (φ.tsupport_subset h))
  rw [fderiv_of_notMem_tsupport ℝ hxs,ContinuousLinearMap.zero_apply,mul_zero]

private theorem integral_test_superdomain
    (φ : TestFunction D ℝ ⊤) {A : Set (E d)} (hDA : (D : Set (E d)) ⊆ A)
    (f : E d → ℝ) :
    (∫ x in A, f x*φ x) = ∫ x : E d, f x*φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxs : x ∉ tsupport (φ : E d → ℝ) := fun h => hx (hDA (φ.tsupport_subset h))
  rw [image_eq_zero_of_notMem_tsupport hxs,mul_zero]

/-- Actual restriction, with no zero trace imposed on the outer or
inner probe. The retained cells are complete original mapped cells. -/
def restrictFreeProbe (hDΩ : D ≤ Ω) (M : MappedMesh Ω) (N : MappedMesh D)
    (parent : Fin N.n → Fin M.n) (hsame : ∀ j, N.T j=M.T (parent j))
    (k : ℕ) (v : FreeMappedProbe M (fun _ => k)) : FreeMappedProbe N (fun _ => k) where
  value := restrictLocalField D Ω v.value
  gradient := restrictLocalField D Ω v.gradient
  polynomial := by
    intro j
    obtain ⟨c,hc⟩ := v.polynomial (parent j)
    have hv := (restrictLocalField_ae hDΩ v.value).filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (show (N.T j).cell ∩ (D : Set (E d)) ⊆ D from inter_subset_right)))
    have hsub : (N.T j).cell ∩ (D : Set (E d)) ⊆
        (M.T (parent j)).cell ∩ (Ω : Set (E d)) := by
      intro x hx
      exact ⟨hsame j ▸ hx.1,hDΩ hx.2⟩
    have hp := hc.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
    refine ⟨c,?_⟩
    simpa only [hsame j] using hv.trans hp
  weak := by
    intro φ a
    have houter := v.weak (affineExtendTest hDΩ φ) a
    change (∫ x in (Ω : Set (E d)), v.value x*fderiv ℝ (φ : E d → ℝ) x a) =
      -(∫ x in (Ω : Set (E d)), inner ℝ (v.gradient x) a*φ x) at houter
    rw [integral_test_derivative_superdomain φ hDΩ,
      integral_test_superdomain φ hDΩ] at houter
    calc
      (∫ x in (D : Set (E d)), restrictLocalField D Ω v.value x*fderiv ℝ (φ : E d → ℝ) x a) =
          ∫ x in (D : Set (E d)), v.value x*fderiv ℝ (φ : E d → ℝ) x a := by
        apply integral_congr_ae
        filter_upwards [restrictLocalField_ae hDΩ v.value] with x hx
        rw [hx]
      _ = ∫ x : E d, v.value x*fderiv ℝ (φ : E d → ℝ) x a :=
        integral_test_derivative_superdomain φ (Set.Subset.refl _ ) _ _
      _ = -(∫ x : E d, inner ℝ (v.gradient x) a*φ x) := houter
      _ = -(∫ x in (D : Set (E d)), inner ℝ (v.gradient x) a*φ x) := by
        rw [integral_test_superdomain φ (Set.Subset.refl _)]
      _ = -(∫ x in (D : Set (E d)), inner ℝ (restrictLocalField D Ω v.gradient x) a*φ x) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [restrictLocalField_ae hDΩ v.gradient] with x hx
        rw [hx]

theorem restrictFreeProbe_sup_le (hDΩ : D ≤ Ω) (M : MappedMesh Ω) (N : MappedMesh D)
    (parent : Fin N.n → Fin M.n) (hsame : ∀ j, N.T j=M.T (parent j))
    (k : ℕ) (v : FreeMappedProbe M (fun _ => k)) :
    freeMappedSup (restrictFreeProbe hDΩ M N parent hsame k v) ≤ freeMappedSup v :=
  restrictLocalField_eLpNorm_le hDΩ v.value ∞

/-- Exact pairing with the entire actual zero-extended inner dual.
The outer test is a free local H1 probe, not an H01 function. -/
theorem restrictFreeProbe_pair (hDΩ : D ≤ Ω) (M : MappedMesh Ω) (N : MappedMesh D)
    (parent : Fin N.n → Fin M.n) (hsame : ∀ j, N.T j=M.T (parent j))
    (k : ℕ) (v : FreeMappedProbe M (fun _ => k)) (z : H01 D) :
    freeMappedPair (restrictFreeProbe hDΩ M N parent hsame k v) z =
      freeMappedPair v (H01_inclusion hDΩ z) := by
  have hz := (H01_zero_outside D z.property).2
  have hD : (∫ x in (D : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x)) =
      ∫ x : E d, inner ℝ (v.gradient x) (H01_gradient D z x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz] with x hx hxn
    change x ∉ (D : Set (E d)) → H01_gradient D z x = 0 at hx
    rw [hx hxn,inner_zero_right]
  have hΩ : (∫ x in (Ω : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x)) =
      ∫ x : E d, inner ℝ (v.gradient x) (H01_gradient D z x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz] with x hx hxn
    change x ∉ (D : Set (E d)) → H01_gradient D z x = 0 at hx
    rw [hx (fun h => hxn (hDΩ h)),inner_zero_right]
  change (∫ x in (D : Set (E d)),
      inner ℝ (restrictLocalField D Ω v.gradient x) (H01_gradient D z x)) = _
  calc
    _ = ∫ x in (D : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x) := by
      apply integral_congr_ae
      filter_upwards [restrictLocalField_ae hDΩ v.gradient] with x hx
      rw [hx]
    _ = ∫ x in (Ω : Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x) :=
      hD.trans hΩ.symm
    _ = freeMappedPair v (H01_inclusion hDΩ z) := rfl

/-- H01 inclusion of a strict inner patch gives support of both graph
coordinates in its closed core. No compact-support inference is made
inside the original inner patch itself. -/
theorem inclusion_supported (hDΩ : D ≤ Ω) (z : H01 D) (K : Set (E d))
    (hDK : (D : Set (E d)) ⊆ K) : SupportedDual Ω (H01_inclusion hDΩ z) K := by
  have hz := H01_zero_outside D z.property
  constructor
  · filter_upwards [hz.1] with x hx hxK
    exact hx (fun h => hxK (hDK h))
  · filter_upwards [hz.2] with x hx hxK
    exact hx (fun h => hxK (hDK h))

end RitzPk.Completion.Geometry.Host
