import RitzPk.Completion.Public.PersistentPatchCertificate
import RitzPk.Completion.Geometry.SuppliedPlacedLocality

/-! A stronger placement witness. Keep both the local smooth input and
the entire local dual when constructing the mapped certificate. An existence
statement for an arbitrary certificate loses these facts. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open Set MeasureTheory
open scoped Classical ENNReal Distributions

variable {n k j m : ℕ} {Ω B D : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {U : MappedMesh Ω} {M : MappedMesh D} {e : Fin U.n ≃ Fin M.n}

def localOpen (P : RetainedPatch A j m U M e) : TopologicalSpace.Opens (E (n+1)) :=
  affinePlacedOpen P.center (A.scale_pos m) H.seed.geometry.outer

theorem localOpen_subset (P : RetainedPatch A j m U M e) :
    (localOpen P : Set (E (n+1))) ⊆ A.structural.support := by
  intro x hx
  apply P.body
  exact Set.image_mono subset_closure hx

set_option maxHeartbeats 1800000 in
theorem exists_local_certificate (P : RetainedPatch A j m U M e)
    (hd : 2 ≤ n+1) (hf : M.FaceToFace) (hin : A.support ⊆ (D : Set (E (n+1)))) :
    ∃ Z : PositiveStageCertificate (M.pkStage k) A.support
        (H.catalogue.signal * H.catalogue.growth^(j+1)) H.catalogue.reaction,
      Nonempty (PlacedLocality (SignedStageCertificate.ofPositive Z) (localOpen P)) ∧
      H01_dirichlet D (H01_test D Z.input) Z.dual.val =
        H.catalogue.signal * H.catalogue.growth^(j+1) ∧
      ‖H01_gradient D (H01_test D Z.input)‖^2 ≤
        A.structural.sourceEnergy^2 * dyadic m^((n+1)-2) * Calibration.base H^j := by
  let I := H.catalogue
  let L := I.input (j+1)
  letI : Fintype (simplicialTopCells L.mesh.complex) :=
    (simplicialTopCells_finite _ L.mesh.finite_faces).fintype
  let G : ConvexCellCover H.seed.geometry.outer (simplicialTopCellHull L.mesh.complex) :=
    affineMeshConvexCover L.mesh H.seed.outerConvex H.seed.outerActual (catalogue_outer_nonempty H)
  let f := fun t => e (P.embed t)
  have hsplit := retained_dichotomy (A.placed j m P.center) M hf f P.targetCell P.affine
  let Z := AvailableHost.mappedCanonical_placedCertificate hd L G P.center (A.scale_pos m)
    M (P.inside hin) f P.targetCell P.affine hsplit A.support P.support (I.positive (j+1))
  refine ⟨Z,?_,AvailableHost.mappedCanonical_placedCertificate_signal hd L G P.center (A.scale_pos m)
    M (P.inside hin) f P.targetCell P.affine hsplit A.support P.support (I.positive (j+1)),?_⟩
  · refine ⟨{
      inside := P.inside hin
      profile := similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) P.center
        (A.scale_pos m).ne' H.seed.geometry.outer L.w
      localDual := (affineCanonicalPlacedDual L G P.center (A.scale_pos m)).val
      input_eq := rfl
      dual_eq := rfl
      positive := ?_ }⟩
    exact similarityTestFunction_nonnegative (LinearIsometryEquiv.refl ℝ (E (n+1)))
      P.center (A.scale_pos m).ne' H.seed.geometry.outer L.w (I.positive (j+1))
  · have he := AvailableHost.mappedCanonical_placedCertificate_energy hd L G P.center
      (A.scale_pos m) M (P.inside hin) f P.targetCell P.affine hsplit A.support P.support
      (I.positive (j+1)) _ (I.input 0).bounded.isCompact_closure (catalogue_support H (j+1))
    refine he.trans ?_
    rw [div_mul_eq_mul_div]
    change (dyadic m * A.η)^((n+1)-2) *
      (Calibration.cost H / I.ratio^(2*(I.intercept + I.slope*(j+1))))^2 ≤ _
    have hshift : I.intercept + I.slope*(j+1) = I.intercept + I.slope + I.slope*j := by ring
    rw [hshift,AffineInsertionScale.energy_identity]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (AffineInsertionScale.prefactor_le_energyConstant_sq
        (Calibration.cost H) I.ratio (I.intercept + I.slope) (n+1) A.η_pos.le)
          (pow_nonneg (dyadic_pos m).le _))
      (pow_nonneg (Calibration.base_nonneg H) j)

end RitzPk.Completion.Public.PolynomialHistory.Twin
