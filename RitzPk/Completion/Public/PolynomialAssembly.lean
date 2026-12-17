import RitzPk.Completion.Public.PolynomialComparison

/-! Assembly preserving the literal mesh, material reference, transport,
fresh source generation, all birth data and the two selected levels. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

variable {R : FixedRealization Ω} {seams : Set (E d)} {G : PolynomialGeometryConstants}
  {T : History Ω C H W β} {Λ ν ell : ℝ}

def singleConstants (H : PersistentHistoryConstants d k) : SingleClockGeometryConstants where
  scaleUnit := 1
  scaleUnit_pos := zero_lt_one
  rho := H.rho
  rho_pos := H.rho_pos
  rho_lt_one := H.rho_lt_one
  minimumFactor := H.minimumPrefactor
  minimumFactor_pos := H.minimumPrefactor_pos
  maximumLower := H.coarseLower
  maximumLower_pos := H.coarseLower_pos
  maximumUpper := H.coarseUpper
  maximumUpper_pos := H.coarseUpper_pos
  boundaryLower := H.boundaryLower
  boundaryLower_pos := H.boundaryLower_pos
  boundaryUpper := H.boundaryUpper
  boundaryUpper_pos := H.boundaryUpper_pos
  separation := H.minimumClockGap
  separation_pos := H.minimumClockGap_pos

namespace Comparison

def extras (A : Comparison T R seams G) (S : Ready H β start gap) (hd : 2 ≤ d)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    MovingPolynomialExtras Ω B q k hd C ell Λ ν (T.family S hd hell hΛ hν paid) where
  ambientContains := A.ambientContains
  original := R
  mesh := T.mesh
  stage_eq _ := rfl
  compatible := A.compatible
  polynomial := A.polynomial
  regularCell := A.regularCell
  regularInverse := A.regularInverse
  transport := A.transport
  backTransport J := (A.lift J).backward.map
  backRepresentation := A.back
  transport_leftInverse := A.left
  transport_rightInverse := A.right
  transportNormBound := G.transport
  transportNormBound_pos := G.transport_pos
  forwardNormBound := A.forwardNormBound
  inverseNormBound := A.inverseNormBound
  strongTransport := A.strongTransport
  supportOriginal := A.supportOriginal
  supportFixed := A.supportFixed
  globalHomeomorphism := A.globalHomeomorphism
  globalMap := A.globalMap
  domainImage := A.domainImage
  originalSeams := seams
  seamsClosed := A.seamsClosed
  seamsFixed := A.seamsFixed
  boundaryNodes := A.boundaryNodes
  chartRadius := G.chartRadius
  chartSlope := G.chartSlope
  commonCharts := A.commonCharts
  normalizedBound := G.normalized
  normalizedBound_pos := G.normalized_pos
  normalized := A.normalized
  interstage := A.betweenStages
  cocycle := A.compose
  fixedGradientConvergence := A.convergence hd

variable (A : Comparison T R seams G) (S : Ready H β start gap) (hd : 2 ≤ d)
  (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho)

def rates : SharpPolynomialRates (A.extras S hd hell hΛ hν paid) G where
  chartRadius_eq := rfl
  chartSlope_eq := rfl
  normalized_eq := rfl
  transportBound_eq := rfl
  displacement := A.displacement
  lipschitz := A.lipschitz
  boundaryHausdorff J := (A.distances J).1
  closureHausdorff J := (A.distances J).2
  normals := A.normals
  forwardDerivatives := A.forwardDerivatives
  inverseDerivatives := A.inverseDerivatives

def persistent : PersistentPolynomialExtras (A.extras S hd hell hΛ hν paid) H where
  reference := T.reference
  unchanged := A.unchanged
  referenceNested := T.referenceNested
  referenceParentSelf := T.referenceParentSelf
  referenceParentComp := T.referenceParentComp
  lift := A.lift
  liftPhysical _ := rfl
  liftPhysicalInverse _ := rfl
  liftCocycle _ _ _ := rfl
  physicalCell := T.physicalCell
  physicalCellImage := A.physicalCellImage
  physicalCellLower := T.physicalCellLower
  coarseLevel := W.m
  boundaryLevel := W.r
  coarseMonotone := W.m_mono
  boundaryMonotone := W.r_mono
  coarseBeforeBoundary := W.before
  coarseClockGap J := by
    have h := W.step J
    have hg := S.separated
    change H.minimumClockGap ≤ W.m (J+1) - W.m J
    omega
  incrementDomination J := by
    have h := W.dominates J
    change W.m (J+1) - W.m J ≤ W.r (J+1) - W.r J
    omega
  excessMonotone := W.excess_mono
  coarseScale := dyadic ∘ W.m
  boundaryScale := dyadic ∘ W.r
  scaleUnit := 1
  scaleUnit_pos := zero_lt_one
  coarse_eq J := (dyadic_eq_rpow_neg _).trans (one_mul _).symm
  boundary_eq J := (dyadic_eq_rpow_neg _).trans (one_mul _).symm
  boundaryWitness := T.boundaryWitness
  actualBoundaryScale := T.actualBoundaryScale
  actualMaximum := T.actualMaximum
  interfaceScale := W.interface
  interfaceFirst := rfl
  interfaceNext _ := rfl
  interfaceBounds := W.interface_bounds
  birth := T.birth
  birthCellLower := T.birthCellLower
  creationStage := T.creationStage
  creationAncestor := T.creationAncestor
  ancestorParent := T.ancestorParent
  actualBirthStage := T.actualBirthStage
  otherCreationLower := T.otherCreationLower
  descendantFromCreation := T.descendantFromCreation
  fullHistoryMinimum := T.minimum

def lifted : MovingReferenceHistory (A.extras S hd hell hΛ hν paid) where
  reference := T.reference
  unchanged := A.unchanged
  nested := T.referenceNested
  fullLift J := by
    apply SetLike.ext
    intro v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (A.lift J).forward.full_inclusion ⟨u,hu⟩
    · intro hv
      exact ⟨(A.lift J).backward.map v,(A.lift J).backward.full_inclusion ⟨v,hv⟩,A.right J v⟩
  interstageFromInitial _ _ _ := rfl
  interstagePointwise _ _ _ _ _ := rfl

def single (N M : ℕ) (hM : gap ≤ M) (hm : W.m = coarse N M) (hr : W.r = W.m) :
    SingleClockPolynomialExtras (A.extras S hd hell hΛ hν paid) (singleConstants H) where
  offset := N
  step := M
  separated := S.separated.trans hM
  level := W.m
  levelFormula J := congrFun hm J
  referenceHistory := A.lifted S hd hell hΛ hν paid
  maximum J := by
    change H.coarseLower * polynomialDyadicScale 1 (W.m J) ≤ (T.mesh J).maxDiameter ∧
      (T.mesh J).maxDiameter ≤ H.coarseUpper * polynomialDyadicScale 1 (W.m J)
    rw [unit_scale]
    exact T.actualMaximum J
  boundaryWitness := T.boundaryWitness
  boundary J i hi := by
    change H.boundaryLower * polynomialDyadicScale 1 (W.m J) ≤ Metric.diam ((T.mesh J).T i).cell ∧
      Metric.diam ((T.mesh J).T i).cell ≤ H.boundaryUpper * polynomialDyadicScale 1 (W.m J)
    rw [unit_scale,← congrFun hr J]
    exact T.actualBoundaryScale J i hi
  minimum J := by
    change H.minimumPrefactor * polynomialDyadicScale 1 (W.m J) * H.rho^(J+1) ≤ (T.mesh J).minDiameter
    rw [unit_scale,← congrFun hr J,pow_succ]
    exact le_trans (le_of_eq (by ring :
      H.minimumPrefactor * dyadic (W.r J) * (H.rho^J*H.rho) =
        H.minimumPrefactor * H.rho * dyadic (W.r J) * H.rho^J)) (T.weak_minimum J)

end Comparison

/-- A geometric producer, with neither a grading parameter nor an output
growth, convergence or minimum-diameter field. The clock error is an input
to this construction. The statements using Supply still need a producer. -/
structure Supply (R : FixedRealization Ω) (core seams : Set (E d))
    (B : TopologicalSpace.Opens (E d)) (q k : ℕ) (err : ℝ → ℝ) where
  C : StructuralConstants d B
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants d k
  support : C.support ⊆ core
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  first : ℕ
  produce : ∀ {start gap : ℕ}, first ≤ start → H.minimumClockGap ≤ gap →
    ∀ W : Levels q err start gap,
      ∃ T : History Ω C H W beta, Nonempty (Comparison T R seams G)

end RitzPk.Completion.Public.PolynomialHistory
