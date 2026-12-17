import RitzPk.Completion.Core.Domains
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Separate solution degree k and geometry degree q, actual finite-piece
join hypotheses, and the quantitative output of polynomial reconstruction.
No smoothness statement here is substituted for a geometry producer. -/
noncomputable section
set_option autoImplicit false
open scoped NNReal
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric Filter MeasureTheory
open scoped Topology Classical ENNReal

variable {d : ℕ}

/-- The usual local outward normal of the actual open set, specified by
a local C1 defining function with the negative side equal to the domain. -/
def IsOutwardNormal (D : TopologicalSpace.Opens (E d)) (x n : E d) : Prop :=
  ‖n‖ = 1 ∧ ∃ (U : Set (E d)) (f : E d → ℝ) (a : ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f x = 0 ∧ 0 < a ∧
    (∀ y ∈ U, y ∈ (D : Set (E d)) ↔ f y < 0) ∧ gradient f x = a • n

def TopDerivativeHolder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ℕ) (α : ℝ) (f : E d → F) (K : Set (E d)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K,
    ‖iteratedFDeriv ℝ q f x - iteratedFDeriv ℝ q f y‖ ≤ C * dist x y ^ α

structure BoundaryPresentation (Ω : TopologicalSpace.Opens (E d)) (q : ℕ) where
  realization : BoundaryRegularRealization Ω 1
  /-- The polynomial mixed-join class is a one-sided Lipschitz domain.
  Cellwise bi-Lipschitz maps and a closure homeomorphism alone do not
  supply this graph-chart hypothesis at original joins. -/
  oneSided : HasOneSidedLipschitzBoundary (Ω : Set (E d))
  count : ℕ
  count_pos : 0 < count
  cell : Fin count → Fin realization.mesh.n
  face : Fin count → Finset (Fin (d+1))
  facet : ∀ i, (face i).card = d
  cover : (⋃ i, realization.mesh.physicalFace (cell i) (face i)) = frontier (Ω : Set (E d))
  extension : ∀ i, RegularFaceExtension (realization.mesh.T (cell i))
    (realization.mesh.referenceFace (cell i) (face i)) q

namespace BoundaryPresentation
variable {Ω : TopologicalSpace.Opens (E d)} {q : ℕ} (P : BoundaryPresentation Ω q)

def Holder (α : ℝ) : Prop := ∀ i, TopDerivativeHolder q α (P.extension i).map
  (P.realization.mesh.referenceFace (P.cell i) (P.face i))

def HolderBelowOne : Prop := ∀ α : ℝ, 0 < α → α < 1 → P.Holder α

def originalSkeleton : Set (E d) :=
  ⋃ i, ⋃ (s : Finset (Fin (d+1))) (_ : s ⊂ P.face i),
    P.realization.mesh.physicalFace (P.cell i) s

def exactOn (degree : ℕ) (S : Set (E d)) : Prop := ∀ i,
  ∀ s : Finset (Fin (d+1)), s ⊂ P.face i →
    P.realization.mesh.physicalFace (P.cell i) s ⊆ S →
    ∀ j : Fin d, ∃ p ∈ totalDegreeSpace d degree,
      EqOn (fun x => (P.extension i).map x j) p
        (P.realization.mesh.referenceFace (P.cell i) s)

/-- The selected set must be a closed union of ORIGINAL proper faces.
Fine interpolation seams are not added to it.  The normal is the actual
domain normal, not an independently postulated unit vector field. -/
structure MixedJoins (geometryDegree : ℕ) where
  selected : Set (E d)
  closed : IsClosed selected
  original : ∃ A : Finset (Fin P.count × Finset (Fin (d+1))),
    (∀ a ∈ A, a.2 ⊂ P.face a.1) ∧ selected =
      ⋃ a ∈ A, P.realization.mesh.physicalFace (P.cell a.1) a.2
  exact : P.exactOn geometryDegree selected
  normal : E d → E d
  normalValid : ∀ x ∈ frontier (Ω : Set (E d)) \ selected, IsOutwardNormal Ω x (normal x)
  normalContinuous : ContinuousOn normal (frontier (Ω : Set (E d)) \ selected)

/-- Selected original proper faces are actual boundary points. This
geometric inclusion is derived from the finite original face data. -/
theorem MixedJoins.selected_subset_frontier {geometryDegree : ℕ}
    (J : P.MixedJoins geometryDegree) :
    J.selected ⊆ frontier (Ω : Set (E d)) := by
  obtain ⟨A,hA,hS⟩ := J.original
  intro x hx
  rw [hS] at hx
  obtain ⟨a,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨ha,hx⟩ := Set.mem_iUnion.mp hx
  have hs : (a.2 : Set (Fin (d+1))) ⊆ (P.face a.1 : Set (Fin (d+1))) := by
    intro v hv
    exact (Finset.ssubset_iff_subset_ne.mp (hA a ha)).1 hv
  have hf : P.realization.mesh.physicalFace (P.cell a.1) a.2 ⊆
      P.realization.mesh.physicalFace (P.cell a.1) (P.face a.1) := by
    unfold MappedMesh.physicalFace MappedMesh.referenceFace
    exact Set.image_mono (convexHull_mono (Set.image_mono hs))
  rw [← P.cover]
  exact Set.mem_iUnion.mpr ⟨a.1,hf hx⟩

def RateClassR : Prop := P.HolderBelowOne ∧
  ∃ J : P.MixedJoins q, J.selected = ∅

def RateClassE : Prop := P.HolderBelowOne ∧
  ∃ J : P.MixedJoins q, J.selected = P.originalSkeleton

def RateClassM : Prop := P.HolderBelowOne ∧ Nonempty (P.MixedJoins q)

end BoundaryPresentation

/-- A reconstructed volume realization retains the supplied boundary
parameterizations after finite affine reference subdivisions. It need
not equal the old volume maps in the interior. This records the actual
link to P, instead of merely saying that both realize the same set. -/
structure BoundaryTraceRefinement {Ω : TopologicalSpace.Opens (E d)} {r : ℕ}
    (P : BoundaryPresentation Ω r) (R : FixedRealization Ω) where
  count : Fin P.count → ℕ
  positive : ∀ a, 0 < count a
  cell : ∀ a, Fin (count a) → Fin R.mesh.n
  face : ∀ a, Fin (count a) → Finset (Fin (d+1))
  facet : ∀ a b, (face a b).card = d
  affine : ∀ a, Fin (count a) → E d →ᵃ[ℝ] E d
  referenceInside : ∀ a b,
    (affine a b) '' R.mesh.referenceFace (cell a b) (face a b) ⊆
      P.realization.mesh.referenceFace (P.cell a) (P.face a)
  wholeTrace : ∀ a b, EqOn (R.mesh.T (cell a b)).forward
    ((P.extension a).map ∘ affine a b) (R.mesh.referenceFace (cell a b) (face a b))
  boundaryCover : ∀ a,
    (⋃ b, R.mesh.physicalFace (cell a b) (face a b)) =
      P.realization.mesh.physicalFace (P.cell a) (P.face a)

/-- This reference is selected before solution degree and before grading.
The affine core is a property of the reconstructed physical maps. No
initial preparation is asserted to fix the final source reservoir. -/
structure ReconstructedBoundaryReference {Ω : TopologicalSpace.Opens (E d)} {r : ℕ}
    (P : BoundaryPresentation Ω r) where
  realization : FixedRealization Ω
  boundary : BoundaryTraceRefinement P realization
  core : Set (E d)
  coreCompact : IsCompact core
  coreInterior : (interior core).Nonempty
  coreInside : core ⊆ (Ω : Set (E d))
  coreAffine : ∀ i, ((realization.mesh.T i).cell ∩ core).Nonempty →
    realization.mesh.WholeMapAffine i

/-- Every structural geometry constant is fixed before Lambda and nu.
Dependence on the fixed presentation, geometry degree, and solution degree
is allowed. There is no uniformity in an approaching Holder exponent. -/
structure PolynomialGeometryConstants where
  comparison : ℝ
  comparison_pos : 0 < comparison
  chartRadius : ℝ
  chartRadius_pos : 0 < chartRadius
  chartSlope : ℝ≥0
  normalized : ℝ
  normalized_pos : 0 < normalized
  forward : ℕ → ℝ
  forward_pos : ∀ j, 0 < forward j
  inverse : ℕ → ℝ
  inverse_pos : ∀ j, 0 < inverse j
  transport : ℝ
  transport_pos : 0 < transport

inductive GeometryRegularity where
  | holder (alpha : ℝ)
  | holderBelowOne
  | topLipschitz
  | oneLessLipschitz
  | topContinuous
  | qualitativeC1
  | qualitativeLipschitz

def AdmissibleGrading (q : ℕ) (r : GeometryRegularity) (nu : ℝ) : Prop :=
  match r with
  | .holder alpha => 0 < alpha ∧ alpha < 1 ∧ (q : ℝ)/((q : ℝ)-1+alpha) < nu
  | .holderBelowOne => 1 < nu
  | .topLipschitz => 1 < nu
  | .oneLessLipschitz => 2 ≤ q ∧ (q : ℝ)/((q : ℝ)-1) < nu
  | .topContinuous => 2 ≤ q ∧ (q : ℝ)/((q : ℝ)-1) ≤ nu
  | .qualitativeC1 => 1 < nu
  | .qualitativeLipschitz => 1 < nu

theorem continuous_endpoint_admitted (q : ℕ) (hq : 2 ≤ q) :
    AdmissibleGrading q .topContinuous ((q : ℝ)/((q : ℝ)-1)) := ⟨hq, le_rfl⟩

theorem lower_lipschitz_endpoint_excluded (q : ℕ) :
    ¬ AdmissibleGrading q .oneLessLipschitz ((q : ℝ)/((q : ℝ)-1)) := by
  intro h
  exact lt_irrefl _ h.2

/-- Moving domains live in a common bounded ambient B, not necessarily
inside Omega.  Both forward and inverse actual domains are retained. -/
structure MovingPolynomialExtras (Ω B : TopologicalSpace.Opens (E d))
    (q k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d B) (ell Λ ν : ℝ)
    (F : StrongFamily B k hd .nonnegative C ell Λ ν) where
  ambientContains : Ω ≤ B
  original : FixedRealization Ω
  mesh : ∀ J, MappedMesh (F.stage J).trial.D
  stage_eq : ∀ J, F.stage J = PhysicalStage.mapped (F.stage J).trial.D (mesh J)
  compatible : ∀ J, (mesh J).FaceToFace ∧ (mesh J).CompatibleMaps ∧ (mesh J).BoundaryFitted
  polynomial : ∀ J, (mesh J).PolynomialGeometryOn q
  regularCell : ∀ J i, RegularCellExtension ((mesh J).T i) q
  regularInverse : ∀ J i, ∃ U : Set (E d), IsOpen U ∧ ((mesh J).T i).cell ⊆ U ∧
    ContDiffOn ℝ (q+1) ((mesh J).T i).inverse U
  transport : ∀ J, FullSpaceTransport original.mesh (mesh J) k
  backTransport : ∀ J, H01 (F.stage J).trial.D →L[ℝ] H01 Ω
  backRepresentation : ∀ J u, H01_value Ω (backTransport J u) =ᵐ[volume]
    (H01_value (F.stage J).trial.D u) ∘ (transport J).forward
  transport_leftInverse : ∀ J u, backTransport J ((transport J).map u) = u
  transport_rightInverse : ∀ J u, (transport J).map (backTransport J u) = u
  transportNormBound : ℝ
  transportNormBound_pos : 0 < transportNormBound
  forwardNormBound : ∀ J u, ‖(transport J).map u‖ ≤ transportNormBound*‖u‖
  inverseNormBound : ∀ J u, ‖backTransport J u‖ ≤ transportNormBound*‖u‖
  strongTransport : ∀ u : H01 Ω, Tendsto (fun J =>
    ‖H01_inclusion (F.inner J) ((transport J).map u)-H01_inclusion ambientContains u‖)
      atTop (𝓝 0)
  supportOriginal : C.support ⊆ (Ω : Set (E d))
  supportFixed : ∀ J, ∀ x ∈ C.support, (transport J).forward x = x
  globalHomeomorphism : ∀ J, E d ≃ₜ E d
  globalMap : ∀ J, (globalHomeomorphism J : E d → E d) = (transport J).forward
  domainImage : ∀ J, (globalHomeomorphism J) '' (Ω : Set (E d)) =
    ((F.stage J).trial.D : Set (E d))
  originalSeams : Set (E d)
  seamsClosed : IsClosed originalSeams
  seamsFixed : ∀ J, ∀ x ∈ originalSeams, (transport J).forward x = x
  boundaryNodes : ∀ J i s,
    (mesh J).physicalFace i s ⊆ frontier ((F.stage J).trial.D : Set (E d)) →
    ∀ a : Fin (d+1) → ℕ, (∑ t, a t) = q → (∀ t, t ∉ s → a t = 0) →
      ((mesh J).T i).forward ((q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • (mesh J).vertices i t) ∈
        frontier (Ω : Set (E d))
  chartRadius : ℝ
  chartSlope : ℝ≥0
  commonCharts : ∀ J, HasUniformLipschitzBoundary
    ((F.stage J).trial.D : Set (E d)) chartRadius chartSlope
  normalizedBound : ℝ
  normalizedBound_pos : 0 < normalizedBound
  normalized : ∀ J, (mesh J).MetricBounds normalizedBound
  interstage : ∀ i j, i ≤ j → FullSpaceTransport (mesh i) (mesh j) k
  cocycle : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    (interstage i l (hij.trans hjl)).map = (interstage j l hjl).map.comp (interstage i j hij).map
  fixedGradientConvergence : ∀ u : H01 Ω,
    Tendsto (fun J => ‖H01_gradient B (H01_inclusion ambientContains u -
      (F.stage J).ambientOperator B (F.inner J) hd (H01_inclusion ambientContains u))‖)
      atTop (𝓝 0)

/-- The extra persistent-reference conclusion used by common-input
catalogues. An operator cocycle alone does not supply these actual
reference meshes or identify the full lifted spaces. This record does
not assert nesting of the moving physical domains. -/
structure MovingReferenceHistory {Ω B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) where
  reference : ℕ → MappedMesh Ω
  unchanged : ∀ J, FixedRefinement X.original (reference J)
  nested : ∀ i j, i ≤ j →
    MappedSubdivision (fun _ : Fin (reference i).n => k) (reference i).T
      (fun _ : Fin (reference j).n => k) (reference j).T
  fullLift : ∀ J,
    ((reference J).pkStage k).V.map (X.transport J).map.toLinearMap =
      ((X.mesh J).pkStage k).V
  interstageFromInitial : ∀ i j (hij : i ≤ j),
    (X.interstage i j hij).map = (X.transport j).map.comp (X.backTransport i)
  interstagePointwise : ∀ i j (hij : i ≤ j) x,
    x ∈ ((F.stage i).trial.D : Set (E d)) →
      (X.interstage i j hij).forward x =
        (X.transport j).forward ((X.transport i).inverse x)

namespace MovingReferenceHistory
variable {Ω B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d}
  {C : StructuralConstants d B} {ell Λ ν : ℝ}
  {F : StrongFamily B k hd .nonnegative C ell Λ ν}
  {X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F}
  (H : MovingReferenceHistory X)

include H in
theorem initial_coherence (i j : ℕ) (hij : i ≤ j) :
    (X.transport j).map = (X.interstage i j hij).map.comp (X.transport i).map := by
  rw [H.interstageFromInitial]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply, X.transport_leftInverse]

include H in
theorem interstage_identity (J : ℕ) :
    (X.interstage J J le_rfl).map = ContinuousLinearMap.id ℝ (H01 (F.stage J).trial.D) := by
  rw [H.interstageFromInitial]
  apply ContinuousLinearMap.ext
  intro u
  exact X.transport_rightInverse J u

/-- Pullback of the ENTIRE computed trial space is the actual reference
trial space, not merely an inclusion of the initial coarse modes. -/
theorem lifted_full_space (J : ℕ) :
    ((X.mesh J).pkStage k).V.map (X.backTransport J).toLinearMap =
      ((H.reference J).pkStage k).V := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← H.fullLift J] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    rw [← hwv]
    change X.backTransport J ((X.transport J).map w) ∈ ((H.reference J).pkStage k).V
    rw [X.transport_leftInverse]
    exact hw
  · intro hu
    refine ⟨(X.transport J).map u, ?_, X.transport_leftInverse J u⟩
    rw [← H.fullLift J]
    exact ⟨u, hu, rfl⟩

include H in
theorem lifted_full_spaces_nested (i j : ℕ) (hij : i ≤ j) :
    ((X.mesh i).pkStage k).V.map (X.backTransport i).toLinearMap ≤
      ((X.mesh j).pkStage k).V.map (X.backTransport j).toLinearMap := by
  rw [H.lifted_full_space, H.lifted_full_space]
  exact (H.nested i j hij).fullSpace_le Ω

end MovingReferenceHistory

structure SharpPolynomialRates {Ω B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (G : PolynomialGeometryConstants) where
  chartRadius_eq : X.chartRadius = G.chartRadius
  chartSlope_eq : X.chartSlope = G.chartSlope
  normalized_eq : X.normalizedBound = G.normalized
  transportBound_eq : X.transportNormBound = G.transport
  displacement : ∀ J x, dist ((X.transport J).forward x) x ≤
    G.comparison * (F.stage J).maximum^(q+1)
  lipschitz : ∀ J x y,
    dist ((X.transport J).forward x-x) ((X.transport J).forward y-y) ≤
      G.comparison * (F.stage J).maximum^q * dist x y
  boundaryHausdorff : ∀ J, hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
    (frontier (Ω : Set (E d))) ≤ G.comparison * (F.stage J).maximum^(q+1)
  closureHausdorff : ∀ J, hausdorffDist (closure ((F.stage J).trial.D : Set (E d)))
    (closure (Ω : Set (E d))) ≤ G.comparison * (F.stage J).maximum^(q+1)
  normals : ∀ J, ∃ exceptional : Set (E d),
    (MeasureTheory.Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)) \ X.originalSeams,
      let y := (X.transport J).forward x
      y ∉ exceptional → ∃ n nJ : E d,
        IsOutwardNormal Ω x n ∧ IsOutwardNormal (F.stage J).trial.D y nJ ∧
        dist nJ n ≤ G.comparison*(F.stage J).maximum^q ∧
        ∀ p ∈ frontier (Ω : Set (E d)), dist y p = infDist y (frontier (Ω : Set (E d))) →
          ∃ np : E d, IsOutwardNormal Ω p np ∧
            dist nJ np ≤ G.comparison*(F.stage J).maximum^q
  forwardDerivatives : ∀ j, 1 ≤ j → j ≤ q →
    ∀ J i x, x ∈ ((X.mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ j ((X.mesh J).T i).forward x‖ ≤
        G.forward j * Metric.diam ((X.mesh J).T i).cell ^ j
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 →
    ∀ J i x, x ∈ ((X.mesh J).T i).cell →
      ‖iteratedFDeriv ℝ j ((X.mesh J).T i).inverse x‖ ≤
        G.inverse j * (Metric.diam ((X.mesh J).T i).cell)^(-(j : ℝ))

def HasIntrinsicHolderBoundary (Ω : TopologicalSpace.Opens (E d)) (q : ℕ) (α : ℝ) : Prop :=
  ∀ z ∈ frontier (Ω : Set (E d)), ∃ G : RitzMain.Geometry.BoundaryGraph (Ω : Set (E d)) z,
    ContDiffOn ℝ q G.height (ball 0 G.radius) ∧
    TopDerivativeHolder q α G.height (ball 0 G.radius)

def HasIntrinsicBelowOneBoundary (Ω : TopologicalSpace.Opens (E d)) (q : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → HasIntrinsicHolderBoundary Ω q α

theorem admissibleGrading_gt_one (q : ℕ) (hq : 1 ≤ q)
    (r : GeometryRegularity) (nu : ℝ) (h : AdmissibleGrading q r nu) : 1 < nu := by
  cases r with
  | holder alpha =>
    obtain ⟨ha, ha1, hn⟩ := h
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hp : 0 < (q : ℝ)-1+alpha := by linarith
    have hr : 1 < (q : ℝ)/((q : ℝ)-1+alpha) := (lt_div_iff₀ hp).mpr (by linarith)
    exact hr.trans hn
  | holderBelowOne => exact h
  | topLipschitz => exact h
  | oneLessLipschitz =>
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast h.1
    have hp : 0 < (q : ℝ)-1 := by linarith
    exact ((lt_div_iff₀ hp).mpr (by linarith : 1*((q : ℝ)-1) < q)).trans h.2
  | topContinuous =>
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast h.1
    have hp : 0 < (q : ℝ)-1 := by linarith
    exact ((lt_div_iff₀ hp).mpr (by linarith : 1*((q : ℝ)-1) < q)).trans_le h.2
  | qualitativeC1 => exact h
  | qualitativeLipschitz => exact h

end RitzPk.Completion
