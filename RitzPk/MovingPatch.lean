import RitzPk.LocalizedCertificate
import RitzPk.Completion.Public.RegularFirstCharts

/-!
# A physical copy with its own center and radius

On a moving interior cell the radius need not be exactly a constant
multiple of the prescribed level. The estimates only need a uniform
upper and lower multiple. The test and the dual are placed together
by a true similarity and use every polynomial coordinate of the mesh.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory PolynomialHistory Geometry.SuppliedNormalized
open PolynomialHistory.NodalImage (normal)
open scoped Classical ENNReal Distributions

variable {n k j m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {I : S.CanonicalInputs hk} {M : MappedMesh Ω}

structure Copy (I : S.CanonicalInputs hk) (j : ℕ) (M : MappedMesh Ω) where
  center : E (n+1)
  radius : ℝ
  pos : 0 < radius
  index : simplicialTopCells (affinePlacedMesh (I.input (j+1)).mesh center pos).complex → Fin M.n
  cell : ∀ s, (M.T (index s)).cell =
    simplicialTopCellHull (affinePlacedMesh (I.input (j+1)).mesh center pos).complex s
  affine : ∀ s, M.WholeMapAffine (index s)

namespace Copy
variable (P : Copy I j M)
def body : Set (E (n+1)) :=
  physicalSectionScale P.center P.radius '' closure (S.geometry.outer : Set (E (n+1)))

theorem compact : IsCompact P.body :=
  (I.input 0).bounded.isCompact_closure.image
    (by unfold physicalSectionScale; fun_prop)

def normalize : Copy I j (normal M) where
  center := P.center
  radius := P.radius
  pos := P.pos
  index := P.index
  cell := P.cell
  affine t := (normal_whole_iff _ _).mpr (P.affine t)

def cost (I : S.CanonicalInputs hk) : ℝ :=
  I.sourceGradient * ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
    (I.input 0).bounded.isCompact_closure‖

def energy (I : S.CanonicalInputs hk) (U : ℝ) : ℝ :=
  AffineInsertionScale.energyConstant U (cost I) I.ratio (I.intercept + I.slope) (n+1)

def base (I : S.CanonicalInputs hk) : ℝ := AffineInsertionScale.energyBase I.ratio I.slope

theorem base_nonneg (I : S.CanonicalInputs hk) : 0 ≤ base I :=
  AffineInsertionScale.energyBase_nonneg _ I.ratio_pos.le

theorem energy_nonneg (I : S.CanonicalInputs hk) {U : ℝ} (hu : 0 < U) : 0 ≤ energy I U :=
  AffineInsertionScale.energyConstant_nonneg _ _ _ _ hu.le

theorem supported (I : S.CanonicalInputs hk) (j : ℕ) :
    tsupport ((I.input j).w : E (n+1) → ℝ) ⊆ closure (S.geometry.outer : Set (E (n+1))) :=
  (I.supported j).trans (S.geometry.parentCompactInOuter.trans subset_closure)

set_option maxHeartbeats 1700000 in
theorem certificate (hd : 2 ≤ n+1) (hf : M.FaceToFace) {K : Set (E (n+1))}
    (hK : P.body ⊆ K) (hin : K ⊆ (Ω : Set (E (n+1))))
    {U : ℝ} (hu : 0 < U) (hr : P.radius ≤ dyadic m * U) :
    ∃ Z : SignedStageCertificate (M.pkStage k) K
        (I.signal * I.growth^(j+1)) I.reaction,
      Nonempty (PlacedLocality Z (affinePlacedOpen P.center P.pos S.geometry.outer)) ∧
      (∀ x : E (n+1), Z.input x = (I.input (j+1)).w (P.radius⁻¹ • (x - P.center))) ∧
      H01_dirichlet Ω (H01_test Ω Z.input) Z.dual.val = I.signal * I.growth^(j+1) ∧
      ‖H01_gradient Ω (H01_test Ω Z.input)‖^2 ≤
        (energy I U)^2 * dyadic m^((n+1)-2) * base I^j := by
  let L := I.input (j+1)
  letI : Fintype (simplicialTopCells L.mesh.complex) :=
    (simplicialTopCells_finite _ L.mesh.finite_faces).fintype
  have hne : (S.geometry.outer : Set (E (n+1))).Nonempty :=
    S.geometry.parentNonempty.mono (subset_closure.trans S.geometry.parentCompactInOuter)
  let G : ConvexCellCover S.geometry.outer (simplicialTopCellHull L.mesh.complex) :=
    affineMeshConvexCover L.mesh S.outerConvex S.outerActual hne
  have hdom : affinePlacedOpen P.center P.pos S.geometry.outer ≤ Ω :=
    (Set.image_mono subset_closure).trans (hK.trans hin)
  have hs := (Set.image_mono (f := physicalSectionScale P.center P.radius)
    (supported I (j+1))).trans hK
  have hsplit := retained_dichotomy (affinePlacedMesh L.mesh P.center P.pos) M hf P.index P.cell P.affine
  refine ⟨SignedStageCertificate.ofPositive (AvailableHost.mappedCanonical_placedCertificate hd L G
    P.center P.pos M hdom P.index P.cell P.affine hsplit K hs (I.positive (j+1))), ?_,fun _ => rfl,
    AvailableHost.mappedCanonical_placedCertificate_signal hd L G P.center P.pos M hdom P.index
      P.cell P.affine hsplit K hs (I.positive (j+1)),?_⟩
  · exact ⟨hdom,similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1))) P.center
        P.pos.ne' S.geometry.outer L.w,(affineCanonicalPlacedDual L G P.center P.pos : H01 _),
      rfl,rfl,fun x => I.positive (j+1) _⟩
  have he := AvailableHost.mappedCanonical_placedCertificate_energy hd L G P.center P.pos M hdom
    P.index P.cell P.affine hsplit K hs (I.positive (j+1)) _ (I.input 0).bounded.isCompact_closure
    (supported I (j+1))
  refine he.trans ?_
  rw [div_mul_eq_mul_div]
  change P.radius^((n+1)-2) *
    (cost I / I.ratio^(2*(I.intercept + I.slope*(j+1))))^2 ≤ _
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ P.pos.le hr _) (sq_nonneg _)).trans ?_
  have hshift : I.intercept + I.slope*(j+1) = I.intercept + I.slope + I.slope*j := by ring
  rw [hshift,AffineInsertionScale.energy_identity]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (AffineInsertionScale.prefactor_le_energyConstant_sq
      (cost I) I.ratio (I.intercept + I.slope) (n+1) hu.le) (pow_nonneg (dyadic_pos m).le _))
    (pow_nonneg (base_nonneg I) j)

end Copy
end RitzPk.Completion.Public.RegularPhysical.Moving
