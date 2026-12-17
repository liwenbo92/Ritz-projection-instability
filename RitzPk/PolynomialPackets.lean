import RitzPk.SeriesClock
import RitzPk.FamilyRates

/-!
# Retaining the actual test and dual of a polynomial history

Each certificate belongs to the full mapped space of its physical
stage. The history is rebuilt with those certificates so that its
varying sources are literally the summands used for the fixed input.
The comparison and reference maps do not depend on the certificate.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

structure Packets (Y : GeometricRun Ω A W) where
  cert : ∀ j, SignedStageCertificate ((Y.mesh j).pkStage k) A.support
    (H.catalogue.signal * H.catalogue.growth^(j+1)) H.catalogue.reaction
  here : ∀ j, PlacedLocality (cert j) (Twin.localOpen (Y.patch j))
  formula : ∀ j x, (cert j).input x = (H.catalogue.input (j+1)).w
    ((dyadic (W.m j) * A.η)⁻¹ • (x - (Y.patch j).center))
  paired : ∀ j, H01_dirichlet (Y.domain j) (H01_test _ (cert j).input) (cert j).dual.val =
    H.catalogue.signal * H.catalogue.growth^(j+1)
  energy : ∀ j, ‖H01_gradient (Y.domain j) (H01_test (Y.domain j) (cert j).input)‖^2 ≤
    A.structural.sourceEnergy^2 * dyadic (W.m j)^((n+1)-2) * Calibration.base H^j

namespace Packets

theorem exists_packets (Y : GeometricRun Ω A W) (hd : 2 ≤ n+1) : Nonempty (Packets Y) := by
  choose Z hl hw hs he using fun j =>
    (Y.patch j).localized_certificate hd (Y.faces j) (Y.supportInside j)
  exact ⟨⟨Z,fun j => Classical.choice (hl j),hw,hs,he⟩⟩

variable {Y : GeometricRun Ω A W} (P : Packets Y)

theorem profile (j : ℕ) (x : E (n+1)) : (P.cert j).input x = (P.here j).profile x :=
  congrArg (fun w : TestFunction (Y.domain j) ℝ ⊤ => w x) (P.here j).input_eq

def history (hd : 2 ≤ n+1) : History Ω A.structural H W (Calibration.base H) :=
  { Y.history hd with
    certificate := fun j => {
      input := (P.cert j).input
      support := (P.cert j).support
      unit := (P.cert j).unit
      dual := (P.cert j).dual
      signal_bound := (A.signal_eq j).trans_le (P.cert j).signal_bound
      allProbe := (P.cert j).allProbe }
    positive := fun j x => (P.profile j x).symm ▸ (P.here j).positive x
    energySquared := P.energy }

def comparison (X : Comparison (Y.history hd) R seams G) :
    Comparison (P.history hd) R seams G where
    ambientContains := X.ambientContains
    unchanged := X.unchanged
    dense := X.dense
    lift := X.lift
    physicalCellImage := X.physicalCellImage
    compatible := X.compatible
    polynomial := X.polynomial
    regularCell := X.regularCell
    regularInverse := X.regularInverse
    forwardNormBound := X.forwardNormBound
    inverseNormBound := X.inverseNormBound
    strongTransport := X.strongTransport
    supportOriginal := X.supportOriginal
    supportFixed := X.supportFixed
    globalHomeomorphism := X.globalHomeomorphism
    globalMap := X.globalMap
    domainImage := X.domainImage
    seamsClosed := X.seamsClosed
    seamsFixed := X.seamsFixed
    boundaryNodes := X.boundaryNodes
    commonCharts := X.commonCharts
    normalized := X.normalized
    displacement := X.displacement
    lipschitz := X.lipschitz
    normals := X.normals
    forwardDerivatives := X.forwardDerivatives
    inverseDerivatives := X.inverseDerivatives

def body (Y : GeometricRun Ω A W) (j : ℕ) := seedBody A (W.m j) (Y.patch j).center

theorem inside (Y : GeometricRun Ω A W) (j : ℕ) :
    (Twin.localOpen (Y.patch j) : Set (E (n+1))) ⊆ body Y j := image_mono subset_closure

set_option maxHeartbeats 900000 in
theorem separated (Y : GeometricRun Ω A W)
    {I : Grid.InitialReservoir R} (T : SeedGrid.Chart I) (hΩ : Ω ≤ B)
    (high : ∀ j, n+1+5 ≤ W.m j) (hi : Function.Injective W.m)
    (sub : ∀ j, body Y j ⊆ Twin.hostAt T (W.m j)) :
    Nonempty (SeparatedHosts B A.support (body Y)) := by
  refine ⟨⟨fun _ => seedBody_compact _ _ _,fun j => (Y.patch j).body,
    fun i j hij => (Twin.hostAt_disjoint T T (high i) (high j) (hi.ne hij)).mono (sub i) (sub j),
    Twin.centerLimit T,hΩ (Twin.limit_inside T),fun j h => Twin.limit_misses T T (high j) (sub j h),?_⟩⟩
  intro x hx
  obtain ⟨U,hU,hxU,hf⟩ := Twin.hostAt_finite T (fun _ => T) W.m high hi x hx
  refine ⟨U,hU,hxU,hf.subset ?_⟩
  rintro j ⟨y,hy,h⟩
  exact ⟨y,hy,sub j h⟩

end Packets
end RitzPk.Completion.Public.PolynomialHistory
