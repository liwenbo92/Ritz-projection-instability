import RitzPk.Completion.Public.AnnularHeights
import RitzPk.Completion.Public.AnnularIncidence
import RitzPk.Completion.Public.NormalizedData
import RitzPk.Completion.Public.IntrinsicData
import RitzPk.Completion.Public.BoundaryLayer
import RitzPk.Completion.Public.OneSidedRealization

/-! Exact boundary realizations and the direct/prepared P33/P32 branches.
Volume C1 data and higher-order boundary data are separate.  Reconstruction
precedes insertion, and every transport statement concerns full spaces. -/
noncomputable section
set_option autoImplicit false
open scoped NNReal
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology ENNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure RegularTransportExtras (R : FixedRealization Ω) (m k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) where
  mesh : ℕ → MappedMesh Ω
  stage : ∀ J, F.stage J = PhysicalStage.mapped Ω (mesh J)
  compatible : ∀ J, (mesh J).FaceToFace ∧ (mesh J).CompatibleMaps ∧ (mesh J).BoundaryFitted
  regular : ∀ J i, RegularCellExtension ((mesh J).T i) m
  layer : BoundaryLayerGeometry mesh
  initial : ∀ J, FullSpaceTransport R.mesh (mesh J) k
  interstage : ∀ i j, i ≤ j → FullSpaceTransport (mesh i) (mesh j) k
  cocycle : ExactTransportCocycle mesh k interstage
  initialCocycle : ∀ i j (h : i ≤ j),
    (initial j).map = (interstage i j h).map.comp (initial i).map
  interstageForwardId : ∀ i x, (interstage i i le_rfl).forward x = x
  interstageForwardCocycle : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l) x,
    (interstage i l (hij.trans hjl)).forward x =
      (interstage j l hjl).forward ((interstage i j hij).forward x)
  initialForwardCocycle : ∀ i j (hij : i ≤ j) x,
    (initial j).forward x = (interstage i j hij).forward ((initial i).forward x)
  approximation : F.H01Approximation
  gradientConvergence : F.GradientConverges
  H01Convergence : F.H01Converges

namespace RegularTransportExtras
variable {R : FixedRealization Ω} {m k : ℕ} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
  (X : RegularTransportExtras R m k hd C ell Λ ν F)

include X in
/-- Exactness is a consequence of the literal stage identity. -/
theorem exact_domain : F.Exact := by
  intro J
  rw [X.stage J]
  rfl

end RegularTransportExtras

/-- A genuine finite affine partition carrying regular extensions of
one map. The extensions agree with the actual map on their closed pieces;
the map itself may have derivative jumps across the finer interfaces. -/
structure PiecewiseRegularOn (f : E d → E d) (K : Set (E d)) (m : ℕ) where
  count : ℕ
  positive : 0 < count
  vertices : Fin count → Fin (d+1) → E d
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  cover : (⋃ i, convexHull ℝ (range (vertices i))) = K
  interiorsDisjoint : Pairwise (fun i j => Disjoint
    (interior (convexHull ℝ (range (vertices i))))
    (interior (convexHull ℝ (range (vertices j)))))
  extension : Fin count → E d → E d
  neighborhood : Fin count → Set (E d)
  neighborhood_open : ∀ i, IsOpen (neighborhood i)
  contains : ∀ i, convexHull ℝ (range (vertices i)) ⊆ neighborhood i
  regular : ∀ i, ContDiffOn ℝ m (extension i) (neighborhood i)
  agrees : ∀ i, EqOn (extension i) f (convexHull ℝ (range (vertices i)))

structure DirectRegularExtras (R : FixedRealization Ω) (m k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends RegularTransportExtras R m k hd C ell Λ ν F where
  initialPiecewiseC1 : ∀ J i, Nonempty (PiecewiseRegularOn
    ((initial J).forward ∘ (R.mesh.T i).forward) (R.mesh.T i).refCell 1)
  interstagePiecewiseCm : ∀ i j (hij : i ≤ j) a, Nonempty (PiecewiseRegularOn
    ((interstage i j hij).forward ∘ ((mesh i).T a).forward) ((mesh i).T a).refCell m)
  modulus : ℝ → ℝ
  modulus_eq_original : modulus = oldDerivativeModulus R
  modulus_nonneg : ∀ t, 0 ≤ modulus t
  modulus_tends_zero : Tendsto modulus (𝓝[>] 0) (𝓝 0)
  rateConstant : ℝ
  rateConstant_pos : 0 < rateConstant
  valueRate : ∀ J, 1 ≤ J → ∀ x ∈ (Ω : Set (E d)),
    dist ((initial J).forward x) x ≤ rateConstant * (mesh J).maxDiameter *
      modulus (rateConstant * (mesh J).maxDiameter)
  lipschitzRate : ∀ J, 1 ≤ J → ∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
    dist ((initial J).forward x-x) ((initial J).forward y-y) ≤
      rateConstant * modulus (rateConstant * (mesh J).maxDiameter) * dist x y

/-- One fixed boundary-compatible preparation. It is chosen before
solution degree and before every grading pair. It need not fix the final
reservoir: only subsequent relative transports do. The single physical map
works on the entire old full Pk space for each k; no constant uniform in
solution degree is claimed for the later meshes or quantitative rates. -/
structure FixedPreparation (R : FixedRealization Ω) (m : ℕ) where
  prepared : RegularRealization Ω m
  homeomorphism : E d ≃ₜ E d
  domainImage : homeomorphism '' (Ω : Set (E d)) = (Ω : Set (E d))
  boundaryFixed : ∀ x ∈ frontier (Ω : Set (E d)), homeomorphism x = x
  transport : ∀ k : ℕ, FullSpaceTransport R.mesh prepared.mesh k
  forward_eq : ∀ k, (transport k).forward = (homeomorphism : E d → E d)
  inverse_eq : ∀ k, (transport k).inverse = (homeomorphism.symm : E d → E d)
  piecewiseC1 : ∀ i, Nonempty (PiecewiseRegularOn
    ((homeomorphism : E d → E d) ∘ (R.mesh.T i).forward) (R.mesh.T i).refCell 1)
  reservoir : Set (E d)
  reservoirCompact : IsCompact reservoir
  reservoirInterior : (interior reservoir).Nonempty
  reservoirInside : reservoir ⊆ (Ω : Set (E d))
  affineCore : AffineRealizationReservoir prepared.toFixedRealization
  reservoir_eq : reservoir = affineCore.reservoir
  modulus_nonneg : ∀ t, 0 ≤ oldDerivativeModulus prepared.toFixedRealization t
  modulus_tends_zero : Tendsto (oldDerivativeModulus prepared.toFixedRealization)
    (𝓝[>] 0) (𝓝 0)
  -- A fixed constant for each k, selected before Lambda and nu.
  rateConstant : ℕ → ℝ
  rateConstant_pos : ∀ k, 0 < rateConstant k

structure PreparedRegularExtras (R : FixedRealization Ω) (m : ℕ)
    (P : FixedPreparation R m) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends RegularTransportExtras R m k hd C ell Λ ν F where
  laterFromPrepared : ∀ J, FullSpaceTransport P.prepared.mesh (mesh J) k
  factorization : ∀ J, (initial J).map =
    (laterFromPrepared J).map.comp (P.transport k).map
  factorizationForward : ∀ J x,
    (initial J).forward x = (laterFromPrepared J).forward (P.homeomorphism x)
  limitPreparation : ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
    ∀ x ∈ (Ω : Set (E d)), dist ((initial J).forward x) (P.homeomorphism x) < ε
  supportInReservoir : C.support ⊆ P.reservoir
  laterReservoirFixed : ∀ J x, x ∈ P.reservoir → (laterFromPrepared J).forward x = x
  interstageReservoirFixed : ∀ i j (hij : i ≤ j) x, x ∈ P.reservoir →
    (interstage i j hij).forward x = x
  initialPiecewiseC1 : ∀ J i, Nonempty (PiecewiseRegularOn
    ((initial J).forward ∘ (R.mesh.T i).forward) (R.mesh.T i).refCell 1)
  interstagePiecewiseCm : ∀ i j (hij : i ≤ j) a, Nonempty (PiecewiseRegularOn
    ((interstage i j hij).forward ∘ ((mesh i).T a).forward) ((mesh i).T a).refCell m)
  preparedValueRate : ∀ J x, x ∈ (Ω : Set (E d)) →
    dist ((laterFromPrepared J).forward x) x ≤
      P.rateConstant k * (mesh J).maxDiameter *
        oldDerivativeModulus P.prepared.toFixedRealization
          (P.rateConstant k*(mesh J).maxDiameter)
  preparedLipschitzRate : ∀ J x, x ∈ (Ω : Set (E d)) →
    ∀ y, y ∈ (Ω : Set (E d)) →
    dist ((laterFromPrepared J).forward x-x) ((laterFromPrepared J).forward y-y) ≤
      P.rateConstant k * oldDerivativeModulus P.prepared.toFixedRealization
        (P.rateConstant k*(mesh J).maxDiameter) * dist x y

/-- Physical transport rates in both directions, for the same exact
full-space transport used by the family. -/
structure InterstagePowerRates {R : FixedRealization Ω} {m k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : RegularTransportExtras R m k hd C ell Λ ν F) (α A : ℝ) : Prop where
  value : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    dist ((X.interstage i j hij).forward x) x ≤ A*((X.mesh i).maxDiameter)^(1+α)
  lipschitz : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    ∀ y ∈ (Ω : Set (E d)),
    dist ((X.interstage i j hij).forward x-x) ((X.interstage i j hij).forward y-y) ≤
      A*((X.mesh i).maxDiameter)^α*dist x y
  inverseValue : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    dist ((X.interstage i j hij).inverse x) x ≤ A*((X.mesh i).maxDiameter)^(1+α)
  inverseLipschitz : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    ∀ y ∈ (Ω : Set (E d)),
    dist ((X.interstage i j hij).inverse x-x) ((X.interstage i j hij).inverse y-y) ≤
      A*((X.mesh i).maxDiameter)^α*dist x y

structure InterstageModulusRates {R : FixedRealization Ω} {m k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : RegularTransportExtras R m k hd C ell Λ ν F)
    (ω : ℝ → ℝ) (A : ℝ) : Prop where
  value : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    dist ((X.interstage i j hij).forward x) x ≤
      A*(X.mesh i).maxDiameter*ω (A*(X.mesh i).maxDiameter)
  lipschitz : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    ∀ y ∈ (Ω : Set (E d)),
    dist ((X.interstage i j hij).forward x-x) ((X.interstage i j hij).forward y-y) ≤
      A*ω (A*(X.mesh i).maxDiameter)*dist x y
  inverseValue : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    dist ((X.interstage i j hij).inverse x) x ≤
      A*(X.mesh i).maxDiameter*ω (A*(X.mesh i).maxDiameter)
  inverseLipschitz : ∀ i j (hij : i ≤ j) x, x ∈ (Ω : Set (E d)) →
    ∀ y ∈ (Ω : Set (E d)),
    dist ((X.interstage i j hij).inverse x-x) ((X.interstage i j hij).inverse y-y) ≤
      A*ω (A*(X.mesh i).maxDiameter)*dist x y

/-- Literal transported mesh subdivision, including affine reference
restrictions and a complete cover of every transported coarse cell.
A mere full-space inclusion does not replace this geometry. -/
structure TransportedMeshRefinement (M M' : MappedMesh Ω) (Φ : E d → E d) where
  parent : Fin M'.n → Fin M.n
  reference : Fin M'.n → E d →ᵃ[ℝ] E d
  referenceInto : ∀ i, MapsTo (reference i) (M'.T i).refCell (M.T (parent i)).refCell
  forwardIdentity : ∀ i, EqOn (M'.T i).forward
    (Φ ∘ (M.T (parent i)).forward ∘ reference i) (M'.T i).refCell
  parentCover : ∀ j, Φ '' (M.T j).cell = ⋃ i, ⋃ (_ : parent i=j), (M'.T i).cell

/-- Actual ambient boundary-fixing transports and literal subdivision.
This common geometry record does not require a fixed interior reservoir.
Full-space nesting is not isotropic conjugacy. -/
structure RegularTransportGeometry {R : FixedRealization Ω} {m k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : RegularTransportExtras R m k hd C ell Λ ν F) : Prop where
  initialSubdivision : ∀ J,
    Nonempty (TransportedMeshRefinement R.mesh (X.mesh J) (X.initial J).forward)
  interstageSubdivision : ∀ i j (hij : i ≤ j),
    Nonempty (TransportedMeshRefinement (X.mesh i) (X.mesh j) (X.interstage i j hij).forward)
  initialBiLipschitz : ∀ J, ∃ L : ℝ≥0,
    LipschitzWith L (X.initial J).forward ∧ LipschitzWith L (X.initial J).inverse
  interstageBiLipschitz : ∀ i j (hij : i ≤ j), ∃ L : ℝ≥0,
    LipschitzWith L (X.interstage i j hij).forward ∧
      LipschitzWith L (X.interstage i j hij).inverse
  initialOutside : ∀ J x, x ∉ (Ω : Set (E d)) → (X.initial J).forward x=x
  interstageOutside : ∀ i j (hij : i ≤ j) x, x ∉ (Ω : Set (E d)) →
    (X.interstage i j hij).forward x=x
  initialDomain : ∀ J, (X.initial J).forward '' (Ω : Set (E d)) = (Ω : Set (E d))
  interstageDomain : ∀ i j (hij : i ≤ j),
    (X.interstage i j hij).forward '' (Ω : Set (E d)) = (Ω : Set (E d))
  initialBoundary : ∀ J x, x ∈ frontier (Ω : Set (E d)) → (X.initial J).forward x=x
  interstageBoundary : ∀ i j (hij : i ≤ j) x, x ∈ frontier (Ω : Set (E d)) →
    (X.interstage i j hij).forward x=x
/-- Pointwise fixed common reservoir is available in the automatic
intrinsic construction, separately from direct P33 geometry. -/
structure RegularTransportFixes {R : FixedRealization Ω} {m k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : RegularTransportExtras R m k hd C ell Λ ν F) : Prop where
  geometry : RegularTransportGeometry X
  initialReservoir : ∀ J x, x ∈ C.support → (X.initial J).forward x=x
  interstageReservoir : ∀ i j (hij : i ≤ j) x, x ∈ C.support →
    (X.interstage i j hij).forward x=x

/-- The reservoir was selected with the realization before solution
degree. All later families use this same physical set. -/
structure CoreTransportFixes {R : FixedRealization Ω} {m k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : RegularTransportExtras R m k hd C ell Λ ν F)
    (K : AffineRealizationReservoir R) : Prop where
  support : C.support ⊆ K.reservoir
  initial : ∀ J x, x ∈ K.reservoir → (X.initial J).forward x=x
  interstage : ∀ i j (hij : i ≤ j) x, x ∈ K.reservoir →
    (X.interstage i j hij).forward x=x

structure StandardRegularExtras (R : FixedRealization Ω) (m k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (G : RegularGeometryConstants) (ω : ℝ → ℝ)
    extends DirectRegularExtras R m k hd C ell Λ ν F where
  normalized : NormalizedRegularMaps mesh m G
  fixed : RegularTransportFixes toRegularTransportExtras
  interstageModulus : InterstageModulusRates toRegularTransportExtras ω G.transport
  secondOrderRate : 2 ≤ m → InterstagePowerRates toRegularTransportExtras 1 G.transport
  rateConstant_le : rateConstant ≤ G.transport
  layerConstant_le : layer.constant ≤ G.layer

/-- Full direct P33 geometry. No common reservoir-fixing field occurs:
the original supplied volume maps control the rates, and each current
physical certificate is inserted after reconstruction. -/
structure DirectRegularFullExtras (R : FixedRealization Ω) (m k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) (G : RegularGeometryConstants)
    extends DirectRegularExtras R m k hd C ell Λ ν F where
  normalized : NormalizedRegularMaps mesh m G
  geometry : RegularTransportGeometry toRegularTransportExtras
  interstageRates : InterstageModulusRates toRegularTransportExtras modulus G.transport
  initialInverseValue : ∀ J x, x ∈ (Ω : Set (E d)) →
    dist ((initial J).inverse x) x ≤
      G.transport*(mesh J).maxDiameter*modulus (G.transport*(mesh J).maxDiameter)
  initialInverseLipschitz : ∀ J x, x ∈ (Ω : Set (E d)) →
    ∀ y ∈ (Ω : Set (E d)),
    dist ((initial J).inverse x-x) ((initial J).inverse y-y) ≤
      G.transport*modulus (G.transport*(mesh J).maxDiameter)*dist x y
  rateConstant_le : rateConstant ≤ G.transport
  layerConstant_le : layer.constant ≤ G.layer

/-- Full prepared P32 geometry. The original-to-final map may move the
reservoir, whereas the later maps from the single prepared realization
and all interstage maps fix it. -/
structure PreparedRegularFullExtras (R : FixedRealization Ω) (m : ℕ)
    (P : FixedPreparation R m) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) (G : RegularGeometryConstants)
    extends PreparedRegularExtras R m P k hd C ell Λ ν F where
  normalized : NormalizedRegularMaps mesh m G
  geometry : RegularTransportGeometry toRegularTransportExtras
  laterSubdivision : ∀ J, Nonempty (TransportedMeshRefinement P.prepared.mesh
    (mesh J) (laterFromPrepared J).forward)
  laterBiLipschitz : ∀ J, ∃ L : ℝ≥0,
    LipschitzWith L (laterFromPrepared J).forward ∧
      LipschitzWith L (laterFromPrepared J).inverse
  laterOutside : ∀ J x, x ∉ (Ω : Set (E d)) → (laterFromPrepared J).forward x=x
  laterBoundary : ∀ J x, x ∈ frontier (Ω : Set (E d)) → (laterFromPrepared J).forward x=x
  interstageRates : InterstageModulusRates toRegularTransportExtras
    (oldDerivativeModulus P.prepared.toFixedRealization) G.transport
  secondOrderRates : 2 ≤ m → InterstagePowerRates toRegularTransportExtras 1 G.transport
  laterInverseValue : ∀ J x, x ∈ (Ω : Set (E d)) →
    dist ((laterFromPrepared J).inverse x) x ≤ G.transport*(mesh J).maxDiameter*
      oldDerivativeModulus P.prepared.toFixedRealization (G.transport*(mesh J).maxDiameter)
  laterInverseLipschitz : ∀ J x, x ∈ (Ω : Set (E d)) →
    ∀ y ∈ (Ω : Set (E d)),
    dist ((laterFromPrepared J).inverse x-x) ((laterFromPrepared J).inverse y-y) ≤
      G.transport*oldDerivativeModulus P.prepared.toFixedRealization
        (G.transport*(mesh J).maxDiameter)*dist x y
  layerConstant_le : layer.constant ≤ G.layer

namespace PreparedRegularFullExtras
variable {R : FixedRealization Ω} {m k : ℕ} {P : FixedPreparation R m}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}
  (X : PreparedRegularFullExtras R m P k hd C ell Λ ν F G)

include X in
/-- Ambient bi-Lipschitz regularity of the identical preparation follows
from its actual factorization, without adding a new assumption on P. -/
theorem preparation_biLipschitz : ∃ L : ℝ≥0,
    LipschitzWith L (P.homeomorphism : E d → E d) ∧
      LipschitzWith L (P.homeomorphism.symm : E d → E d) := by
  obtain ⟨A,hA,hAi⟩ := X.geometry.initialBiLipschitz 0
  obtain ⟨B,hB,hBi⟩ := X.laterBiLipschitz 0
  have hf : (P.homeomorphism : E d → E d) =
      (X.laterFromPrepared 0).inverse ∘ (X.initial 0).forward := by
    funext x
    simp only [Function.comp_apply,X.factorizationForward,
      (X.laterFromPrepared 0).inverse_forward]
  have hi : (P.homeomorphism.symm : E d → E d) =
      (X.initial 0).inverse ∘ (X.laterFromPrepared 0).forward := by
    funext x
    have hx : (X.initial 0).forward (P.homeomorphism.symm x) =
        (X.laterFromPrepared 0).forward x := by
      rw [X.factorizationForward,P.homeomorphism.apply_symm_apply]
    change P.homeomorphism.symm x=(X.initial 0).inverse ((X.laterFromPrepared 0).forward x)
    rw [← hx,(X.initial 0).inverse_forward]
  refine ⟨B*A,?_,?_⟩
  · rw [hf]
    exact hBi.comp hA
  · rw [hi]
    simpa only [mul_comm] using hAi.comp hB

end PreparedRegularFullExtras

end RitzPk.Completion.Public
