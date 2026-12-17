import RitzPk.Completion.Public.AvailableHostProbeBridge

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open scoped Classical BigOperators ENNReal Distributions

variable {n k : ℕ} {D Ω : TopologicalSpace.Opens (E (n+1))}
  {h s s₀ Cm Cz Cw Cr κ : ℝ}

section Certificate
variable (hd : 2≤n+1)
  (I : CanonicalHostInput D k h s s₀ Cm Cz Cw Cr κ)
  (G : letI : Fintype (simplicialTopCells I.mesh.complex) :=
      (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
    ConvexCellCover D (simplicialTopCellHull I.mesh.complex))
  (c : E (n+1)) {r : ℝ} (hr : 0<r)
  (M : MappedMesh Ω) (hDΩ : affinePlacedOpen c hr D ≤ Ω)
  (index : simplicialTopCells (affinePlacedMesh I.mesh c hr).complex → Fin M.n)
  (hcell : ∀ t, (M.T (index t)).cell=
    simplicialTopCellHull (affinePlacedMesh I.mesh c hr).complex t)
  (haffine : ∀ t, M.WholeMapAffine (index t))
  (hdichotomy : ∀ i : Fin M.n,
    (∃ t : simplicialTopCells (affinePlacedMesh I.mesh c hr).complex,
      (M.T i).cell=simplicialTopCellHull (affinePlacedMesh I.mesh c hr).complex t ∧
        M.WholeMapAffine i) ∨
    Disjoint (M.T i).cell (affinePlacedOpen c hr D : Set (E (n+1))))
  (K : Set (E (n+1)))
  (hsupport : physicalSectionScale c r '' tsupport (I.w : E (n+1) → ℝ) ⊆ K)
  (hpositive : ∀ x, 0≤I.w x)

def mappedCanonical_placedCertificate : PositiveStageCertificate (M.pkStage k) K s₀ Cr where
  input := affineExtendTest hDΩ
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w)
  support := (similarityTransport_tsupport_subset
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' I.w.hasCompactSupport).trans hsupport
  nonnegative := similarityTestFunction_nonnegative
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w hpositive
  unit := (affineExtendTest_eLpNorm hDΩ _ ∞).trans
    (affineSimilarityTest_unit (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' I.w I.unit)
  dual := mappedAffinePatchZeroExtension (affinePlacedMesh I.mesh c hr) M hDΩ hdichotomy
    (affineCanonicalPlacedDual I G c hr)
  signal_bound := by
    rw [affineExtendTest_H01]
    change s₀ ≤ |H01_dirichlet (affinePlacedOpen c hr D)
      (H01_test _ (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1)))
        c hr.ne' D I.w)) (affineCanonicalPlacedDual I G c hr : H01 _)|
    rw [affineCanonicalPlacedDual_signal I G c hr hd]
    exact I.signalLower.trans (le_abs_self s)
  allProbe := by
    intro u
    letI : Fintype (simplicialTopCells I.mesh.complex) :=
      (simplicialTopCells_finite _ I.mesh.finite_faces).fintype
    have hconv : Convex ℝ (affinePlacedOpen c hr D : Set (E (n+1))) := by
      erw [(affineSimilarityCover G (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne').domain_eq]
      exact (affineSimilarityCover G (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne').unionConvex.interior
    apply mapped_affinePatch_freeReaction (affinePlacedMesh I.mesh c hr) hconv M hDΩ
      index hcell haffine (affineCanonicalPlacedDual I G c hr : H01 _) Cr ?_ u
    exact affineCanonicalPlacedDual_freeReaction I G c hr hd

/-- The mixed physical signal equals the literal canonical signed
signal, independently of the ambient curved cells. -/
theorem mappedCanonical_placedCertificate_signal :
    H01_dirichlet Ω
      (H01_test Ω (mappedCanonical_placedCertificate hd I G c hr M hDΩ
        index hcell haffine hdichotomy K hsupport hpositive).input)
      (mappedCanonical_placedCertificate hd I G c hr M hDΩ
        index hcell haffine hdichotomy K hsupport hpositive).dual.val=s := by
  change H01_dirichlet Ω
    (H01_test Ω (affineExtendTest hDΩ
      (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w)))
    (H01_inclusion hDΩ (affineCanonicalPlacedDual I G c hr : H01 _))=s
  rw [affineExtendTest_H01]
  exact affineCanonicalPlacedDual_signal I G c hr hd

/-- The source itself is unchanged. The physical similarity contributes
r^(d-2) to its squared gradient norm, exactly as on the local mesh. -/
theorem mappedCanonical_placedCertificate_energy
    (K₀ : Set (E (n+1))) (hK₀ : IsCompact K₀)
    (hsupport₀ : tsupport (I.w : E (n+1) → ℝ) ⊆ K₀) :
    ‖H01_gradient Ω (H01_test Ω (mappedCanonical_placedCertificate hd I G c hr M hDΩ
        index hcell haffine hdichotomy K hsupport hpositive).input)‖^2 ≤
      r^((n+1)-2)*((Cw/h)*‖compactIndicatorL2 K₀ hK₀‖)^2 := by
  change ‖H01_gradient Ω (H01_test Ω (affineExtendTest hDΩ
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr.ne' D I.w)))‖^2 ≤ _
  rw [affineExtendTest_gradient]
  exact affineCanonical_similarity_source_energy hd
    (LinearIsometryEquiv.refl ℝ (E (n+1))) c hr I K₀ hK₀ hsupport₀

end Certificate
end RitzPk.Completion.Public.AvailableHost
