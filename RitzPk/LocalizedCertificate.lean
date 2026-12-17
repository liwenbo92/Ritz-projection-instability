import RitzPk.SeparatedGrid
import RitzPk.Completion.Public.PersistentPatchCertificate

/-! An explicit local certificate inside the physical closed host.
The identities fix the same source, compensated dual and physical stage. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory RitzPk.Completion.Geometry.SuppliedNormalized
open scoped Classical ENNReal Distributions

variable {n k j m : ℕ} {Ω B D : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {U : MappedMesh Ω} {M : MappedMesh D} {e : Fin U.n ≃ Fin M.n}

namespace RetainedPatch
variable (P : RetainedPatch A j m U M e)
  (hd : 2 ≤ n+1) (hf : M.FaceToFace) (hin : A.support ⊆ (D : Set (E (n+1))))

include P hd hf hin in
/-- Package both exact identities before weakening any lower bound.
This way the chosen source and the source estimated in energy coincide. -/
theorem localized_certificate :
    ∃ Z : SignedStageCertificate (M.pkStage k) A.support
        (H.catalogue.signal * H.catalogue.growth^(j+1)) H.catalogue.reaction,
      Nonempty (PlacedLocality Z (affinePlacedOpen P.center (A.scale_pos m)
        H.seed.geometry.outer)) ∧
      (∀ x : E (n+1), Z.input x = (H.catalogue.input (j+1)).w
        ((dyadic m * A.η)⁻¹ • (x - P.center))) ∧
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
  refine ⟨SignedStageCertificate.ofPositive (AvailableHost.mappedCanonical_placedCertificate hd L G P.center (A.scale_pos m)
    M (P.inside hin) f P.targetCell P.affine hsplit A.support P.support (I.positive (j+1))), ?_,
    (fun x => rfl),
    AvailableHost.mappedCanonical_placedCertificate_signal hd L G P.center (A.scale_pos m)
      M (P.inside hin) f P.targetCell P.affine hsplit A.support P.support (I.positive (j+1)), ?_⟩
  · exact ⟨P.inside hin,
      similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) P.center
        (A.scale_pos m).ne' H.seed.geometry.outer L.w,
      (affineCanonicalPlacedDual L G P.center (A.scale_pos m) : H01 _),
      rfl,rfl,fun x => I.positive (j+1) _⟩
  have he := AvailableHost.mappedCanonical_placedCertificate_energy hd L G P.center
    (A.scale_pos m) M (P.inside hin) f P.targetCell P.affine hsplit A.support P.support
    (I.positive (j+1)) _ (I.input 0).bounded.isCompact_closure (catalogue_support H (j+1))
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  change (dyadic m * A.η)^((n+1)-2) *
    (Calibration.cost H / I.ratio^(2*(I.intercept + I.slope*(j+1))))^2 ≤ _
  have hshift : I.intercept + I.slope*(j+1) = I.intercept + I.slope + I.slope*j := by ring
  rw [hshift, AffineInsertionScale.energy_identity]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (AffineInsertionScale.prefactor_le_energyConstant_sq
      (Calibration.cost H) I.ratio (I.intercept + I.slope) (n+1) A.η_pos.le)
        (pow_nonneg (dyadic_pos m).le _))
    (pow_nonneg (Calibration.base_nonneg H) j)

end RetainedPatch
end RitzPk.Completion.Public.PolynomialHistory
