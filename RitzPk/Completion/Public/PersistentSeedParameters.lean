import RitzPk.Completion.Public.PersistentSeedGrid
import RitzPk.Completion.Geometry.PersistentReferenceReservoir

/-! Separate parameters used only after the reference construction from
the three positive coefficients obtained from one physical filling. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

/-- None of the estimates named by these external parameters is assumed
or asserted by the reference-grid producer. -/
structure Parameters where
  (liftLower shape coarseLower coarseUpper boundaryLower boundaryUpper : ℝ)
  liftLower_pos : 0 < liftLower
  shape_pos : 0 < shape
  coarseLower_pos : 0 < coarseLower
  coarseUpper_pos : 0 < coarseUpper
  boundaryLower_pos : 0 < boundaryLower
  boundaryUpper_pos : 0 < boundaryUpper
  minimumClockGap : ℕ
  minimumClockGap_pos : 0 < minimumClockGap

structure Bounds (K : S.CanonicalInputs hk) where
  (η creationLower descendantLower : ℝ)
  η_pos : 0 < η
  creationLower_pos : 0 < creationLower
  descendantLower_pos : 0 < descendantLower
  creation_le : creationLower ≤ AffineInsertionScale.minConstant
    (η * K.minimum) K.ratio K.intercept

def Bounds.constants (G : Bounds K) (P : Parameters) : PersistentHistoryConstants (n+1) k where
  seed := S
  degreePositive := hk
  catalogue := K
  rho := K.ratio^(2*K.slope)
  rho_eq := rfl
  rho_pos := pow_pos K.ratio_pos _
  rho_lt_one := AffineInsertionScale.ratio_lt_one K.ratio_pos K.ratio_lt_one K.slope_pos
  minimumPrefactor := P.liftLower * G.descendantLower * G.creationLower
  minimumPrefactor_pos := mul_pos (mul_pos P.liftLower_pos G.descendantLower_pos) G.creationLower_pos
  creationLower := G.creationLower
  creationLower_pos := G.creationLower_pos
  descendantLower := G.descendantLower
  descendantLower_pos := G.descendantLower_pos
  liftLower := P.liftLower
  liftLower_pos := P.liftLower_pos
  minimumPrefactor_eq := rfl
  coarseLower := P.coarseLower
  coarseLower_pos := P.coarseLower_pos
  coarseUpper := P.coarseUpper
  coarseUpper_pos := P.coarseUpper_pos
  boundaryLower := P.boundaryLower
  boundaryLower_pos := P.boundaryLower_pos
  boundaryUpper := P.boundaryUpper
  boundaryUpper_pos := P.boundaryUpper_pos
  minimumClockGap := P.minimumClockGap
  minimumClockGap_pos := P.minimumClockGap_pos

def Bounds.calibration (G : Bounds K) (I : Grid.InitialReservoir R)
    (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters) :
    Calibration (G.constants P) B where
  support := I.support
  compact := I.support_compact
  inside := hi
  η := G.η
  η_pos := G.η_pos
  shape := P.shape
  shape_pos := P.shape_pos
  creation_le := G.creation_le

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
