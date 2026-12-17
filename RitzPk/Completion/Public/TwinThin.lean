import RitzPk.Completion.Public.SelectedPresentationInput
import RitzPk.Completion.Core.PolynomialGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Filter Set
open scoped Topology

variable {d q k : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν Λ' ν' : ℝ} {m : ℕ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
    {G : PolynomialGeometryConstants}

def ThinGrade (F : StrongFamily B k hd .nonnegative C ell Λ ν) (Λ' ν' : ℝ) (m : ℕ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → Λ' * (F.stage (2*J+m)).maximum ^ ν' ≤ (F.stage (2*J+m)).minimum

def ThinSignal (F : StrongFamily B k hd .nonnegative C ell Λ ν) (u : H01 B) (m : ℕ) : Prop :=
  ∀ J : ℕ, 1 ≤ J → C.signal * C.growth ^ J ≤
    (physicalEssentialSup B ((F.stage (2*J+m)).ambientOperator B (F.inner (2*J+m)) hd u)).toReal

theorem thin_mono (m : ℕ) {i j : ℕ} (hij : i ≤ j) : 2*i+m ≤ 2*j+m := by omega

theorem thin_cofinal (m : ℕ) : Tendsto (fun J : ℕ => 2*J+m) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop i] with J hJ
  omega

/-- A mapped positive minimum gives positivity of the real base of the power.
The argument is needed only from the first positive stage onward. -/
theorem thin_maximum_pos (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (i : ℕ) (hi : 1 ≤ i) : 0 < (F.stage i).maximum := by
  have h := F.minimumPos i hi
  rw [X.stage_eq i] at h ⊢
  exact h.trans_le (X.mesh i).minDiameter_le_maxDiameter

theorem thin_grade_eventually (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (hΛ : 0 < Λ') (hl : Λ' ≤ Λ) (hν : 1 < ν) (hn : ν ≤ ν') :
    ∀ᶠ m : ℕ in atTop, ThinGrade F Λ' ν' m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (F.maximumTendsToZero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro J hJ
  have hi : 1 ≤ 2*J+m := by omega
  have hx := thin_maximum_pos X (2*J+m) hi
  have hy : (F.stage (2*J+m)).maximum < 1 := hN (2*J+m) (by omega)
  have hp : (F.stage (2*J+m)).maximum ^ ν' ≤ (F.stage (2*J+m)).maximum ^ ν :=
    Real.rpow_le_rpow_of_exponent_ge' hx.le hy.le (zero_lt_one.trans hν).le hn
  exact (mul_le_mul_of_nonneg_left hp hΛ.le).trans
    ((mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx.le _)).trans (F.grading _ hi))

/-- Only the bound on the linear logarithm needs to increase. -/
def thinFamily (F : StrongFamily B k hd .nonnegative C ell Λ ν)
    (grade : ThinGrade F Λ' ν' m) : StrongFamily B k hd .nonnegative C ell Λ' ν' where
  stage J := F.stage (2*J+m)
  inner J := F.inner (2*J+m)
  source J := F.source (2*J+m)
  sourceSupport J := F.sourceSupport (2*J+m)
  supportInside J := F.supportInside (2*J+m)
  sourceSign h J := F.sourceSign h (2*J+m)
  sourceUnit J := F.sourceUnit (2*J+m)
  shape J := F.shape (2*J+m)
  minimumPos J hJ := F.minimumPos (2*J+m) (by omega)
  grading := grade
  maximumTendsToZero := F.maximumTendsToZero.comp (thin_cofinal m)
  logConstant := F.logConstant * (2 + (m : ℝ))
  logConstant_pos := mul_pos F.logConstant_pos (by positivity)
  linearLog := by
    intro J hJ
    calc
      logScale ell (F.stage (2*J+m)).minimum ≤ F.logConstant*(1+((2*J+m : ℕ) : ℝ)) :=
        F.linearLog (2*J+m) (by omega)
      _ ≤ F.logConstant*((2+(m : ℝ))*(1+(J : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ F.logConstant_pos.le
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)
          (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
      _ = _ := (mul_assoc _ _ _).symm
  growth := by
    intro J hJ
    apply le_trans _ (F.growth (2*J+m) (by omega))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ C.growth_gt_one.le (by omega : J ≤ 2*J+m)) C.signal_pos.le
  energy := by
    intro hd3 J hJ
    exact (F.energy hd3 (2*J+m) (by omega)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num) (by omega : J ≤ 2*J+m)) C.sourceEnergy_nonneg)
  allLogPowers p hp := (F.allLogPowers p hp).comp (thin_cofinal m)

theorem thin_stage (grade : ThinGrade F Λ' ν' m) (J : ℕ) :
    (thinFamily F grade).stage J = F.stage (2*J+m) := rfl

theorem thin_source (grade : ThinGrade F Λ' ν' m) (J : ℕ) :
    (thinFamily F grade).source J = F.source (2*J+m) := rfl

def thinExtras (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (grade : ThinGrade F Λ' ν' m) :
    MovingPolynomialExtras Ω B q k hd C ell Λ' ν' (thinFamily F grade) where
  ambientContains := X.ambientContains
  original := X.original
  mesh J := X.mesh (2*J+m)
  stage_eq J := X.stage_eq (2*J+m)
  compatible J := X.compatible (2*J+m)
  polynomial J := X.polynomial (2*J+m)
  regularCell J := X.regularCell (2*J+m)
  regularInverse J := X.regularInverse (2*J+m)
  transport J := X.transport (2*J+m)
  backTransport J := X.backTransport (2*J+m)
  backRepresentation J := X.backRepresentation (2*J+m)
  transport_leftInverse J := X.transport_leftInverse (2*J+m)
  transport_rightInverse J := X.transport_rightInverse (2*J+m)
  transportNormBound := X.transportNormBound
  transportNormBound_pos := X.transportNormBound_pos
  forwardNormBound J := X.forwardNormBound (2*J+m)
  inverseNormBound J := X.inverseNormBound (2*J+m)
  strongTransport u := (X.strongTransport u).comp (thin_cofinal m)
  supportOriginal := X.supportOriginal
  supportFixed J := X.supportFixed (2*J+m)
  globalHomeomorphism J := X.globalHomeomorphism (2*J+m)
  globalMap J := X.globalMap (2*J+m)
  domainImage J := X.domainImage (2*J+m)
  originalSeams := X.originalSeams
  seamsClosed := X.seamsClosed
  seamsFixed J := X.seamsFixed (2*J+m)
  boundaryNodes J := X.boundaryNodes (2*J+m)
  chartRadius := X.chartRadius
  chartSlope := X.chartSlope
  commonCharts J := X.commonCharts (2*J+m)
  normalizedBound := X.normalizedBound
  normalizedBound_pos := X.normalizedBound_pos
  normalized J := X.normalized (2*J+m)
  interstage i j hij := X.interstage (2*i+m) (2*j+m) (thin_mono m hij)
  cocycle i j l hij hjl := X.cocycle (2*i+m) (2*j+m) (2*l+m) (thin_mono m hij) (thin_mono m hjl)
  fixedGradientConvergence u := (X.fixedGradientConvergence u).comp (thin_cofinal m)

theorem thin_transport (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (grade : ThinGrade F Λ' ν' m) (J : ℕ) :
    (thinExtras X grade).transport J = X.transport (2*J+m) := rfl

def thinRates (A : SharpPolynomialRates X G) (grade : ThinGrade F Λ' ν' m) :
    SharpPolynomialRates (thinExtras X grade) G where
  chartRadius_eq := A.chartRadius_eq
  chartSlope_eq := A.chartSlope_eq
  normalized_eq := A.normalized_eq
  transportBound_eq := A.transportBound_eq
  displacement J := A.displacement (2*J+m)
  lipschitz J := A.lipschitz (2*J+m)
  boundaryHausdorff J := A.boundaryHausdorff (2*J+m)
  closureHausdorff J := A.closureHausdorff (2*J+m)
  normals J := A.normals (2*J+m)
  forwardDerivatives j hj hu J := A.forwardDerivatives j hj hu (2*J+m)
  inverseDerivatives j hj hu J := A.inverseDerivatives j hj hu (2*J+m)

def thinHistory (H : MovingReferenceHistory X) (grade : ThinGrade F Λ' ν' m) :
    MovingReferenceHistory (thinExtras X grade) where
  reference J := H.reference (2*J+m)
  unchanged J := H.unchanged (2*J+m)
  nested i j hij := H.nested (2*i+m) (2*j+m) (thin_mono m hij)
  fullLift J := H.fullLift (2*J+m)
  interstageFromInitial i j hij := H.interstageFromInitial (2*i+m) (2*j+m) (thin_mono m hij)
  interstagePointwise i j hij := H.interstagePointwise (2*i+m) (2*j+m) (thin_mono m hij)

theorem thin_growth (grade : ThinGrade F Λ' ν' m) (u : H01 B) (hu : ThinSignal F u m) :
    FixedInputGrowth (thinFamily F grade) u := fun J hJ => hu J hJ

/-- The complete family-dependent conclusion in SelectedPresentationInput,
for the identical reconstructed reference, seam set, constants and datum. -/
theorem thin_selected (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (A : SharpPolynomialRates X G) (H : MovingReferenceHistory X)
    (hΩB : Ω ≤ B) (u : H01 Ω)
    (ht : ∀ J, H01_inclusion (F.inner J) ((X.transport J).map u) = H01_inclusion hΩB u)
    {m : ℕ} {Λ' ν' : ℝ} (grade : ThinGrade F Λ' ν' m)
    (signal : ThinSignal F (H01_inclusion hΩB u) m) :
    ∃ F' : StrongFamily B k hd .nonnegative C ell Λ' ν',
      FixedInputGrowth F' (H01_inclusion hΩB u) ∧
      ∃ X' : MovingPolynomialExtras Ω B q k hd C ell Λ' ν' F',
        X'.original = X.original ∧ X'.originalSeams = X.originalSeams ∧
        Nonempty (SharpPolynomialRates X' G) ∧ Nonempty (MovingReferenceHistory X') ∧
        ∀ J, H01_inclusion (F'.inner J) ((X'.transport J).map u) = H01_inclusion hΩB u := by
  exact ⟨thinFamily F grade,thin_growth grade _ signal,thinExtras X grade,rfl,rfl,
    ⟨thinRates A grade⟩,⟨thinHistory H grade⟩,fun J => ht (2*J+m)⟩

/-- A uniform signal on all offsets past a cutoff lets the grading test
choose a later offset with the same pointwise lower bound. -/
theorem thin_selected_eventually (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (A : SharpPolynomialRates X G) (H : MovingReferenceHistory X)
    (hΩB : Ω ≤ B) (u : H01 Ω)
    (ht : ∀ J, H01_inclusion (F.inner J) ((X.transport J).map u) = H01_inclusion hΩB u)
    {Λ' ν' : ℝ} (hΛ : 0 < Λ') (hl : Λ' ≤ Λ) (hν : 1 < ν) (hn : ν ≤ ν')
    (K : ℕ) (signal : ∀ m : ℕ, K ≤ m → ThinSignal F (H01_inclusion hΩB u) m) :
    ∃ F' : StrongFamily B k hd .nonnegative C ell Λ' ν',
      FixedInputGrowth F' (H01_inclusion hΩB u) ∧
      ∃ X' : MovingPolynomialExtras Ω B q k hd C ell Λ' ν' F',
        X'.original = X.original ∧ X'.originalSeams = X.originalSeams ∧
        Nonempty (SharpPolynomialRates X' G) ∧ Nonempty (MovingReferenceHistory X') ∧
        ∀ J, H01_inclusion (F'.inner J) ((X'.transport J).map u) = H01_inclusion hΩB u := by
  obtain ⟨m,hg,hm⟩ := ((thin_grade_eventually X hΛ hl hν hn).and (eventually_ge_atTop K)).exists
  exact thin_selected X A H hΩB u ht hg (signal m hm)

end RitzPk.Completion.Public.PolynomialHistory.Twin
