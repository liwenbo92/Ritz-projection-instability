import RitzPk.PolynomialSeriesRates
import RitzPk.Completion.Public.PersistentPolynomialClocks

/-!
# A moving polynomial family and its actual retained insertions

The same statement records the original seams, every descendant
comparison, the complete lifted history, and the smooth summands and
operators used for fixed inputs in dimensions at least three.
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

open Inputs

structure Reading (R : FixedRealization Ω) (seams : Set (E (n+1))) (q : ℕ)
    (G : PolynomialGeometryConstants) (H : PersistentHistoryConstants (n+1) k)
    {C : StructuralConstants (n+1) B}
    (F : StrongFamily B k hd .nonnegative C ell Λ ν) where
  motion : MovingPolynomialExtras Ω B q k hd C ell Λ ν F
  original : motion.original = R
  selected : motion.originalSeams = seams
  sharp : SharpPolynomialRates motion G
  history : MovingReferenceHistory motion
  persistent : PersistentPolynomialExtras motion H
  sameReference : history.reference = persistent.reference
  grading : ∀ j, Λ * (F.stage j).maximum^ν ≤ (F.stage j).minimum
  positive : ∀ j, 0 < (F.stage j).minimum
  signal : ∀ j, C.signal*C.growth^j ≤ ((F.stage j).output hd (F.source j)).toReal
  survives : ∀ i j (h : i ≤ j) p, p ∈ range (persistent.birth i).cell →
    ∃ t : Fin (persistent.reference j).n,
      (persistent.referenceNested i j h).parent t = p ∧
        (persistent.creationStage j t).val = i ∧
        H.minimumPrefactor * (persistent.boundaryScale j / persistent.boundaryScale i) *
          (persistent.coarseScale i * H.rho^(i+1)) ≤
            Metric.diam ((motion.mesh j).T (persistent.physicalCell j t)).cell
  host : ℕ → Set (E (n+1))
  separated : SeparatedHosts B C.support host
  support : ∀ j, tsupport (F.source j : E (n+1) → ℝ) ⊆ host j
  center : ℕ → E (n+1)
  relativeSize : ℝ
  relativeSize_pos : 0 < relativeSize
  placement : ∀ j, host j = physicalSectionScale (center j)
    (persistent.coarseScale j * relativeSize) '' closure (H.seed.geometry.outer : Set (E (n+1)))
  formula : ∀ j x, F.source j x = (H.catalogue.input (j+1)).w
    ((persistent.coarseScale j * relativeSize)⁻¹ • (x - center j))
  rate : H.seed.SourceRate H.degreePositive H.catalogue
  envelope : ∃ N M : ℕ, ∀ j, persistent.coarseLevel j ≤ coarse N M j
  fixed : 3 ≤ n+1 → ∃ D : DisjointPhysicalFamily B k,
    D.stage = F.stage ∧ D.host = host ∧ D.common = C.support ∧
    (∀ j x, D.source j x = F.source j x) ∧
    (∀ u j, familyOutput D hd u j =
      (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd u)).toReal) ∧
    D.c = H.catalogue.signal ∧ D.γ = H.catalogue.growth ∧ D.reaction = H.catalogue.reaction ∧
    D.CE = 2 * C.sourceEnergy ∧
    ∀ N M : ℕ, (∀ j, persistent.coarseLevel j ≤ coarse N M j) → FamilyRates D (outerRate H M) hd

namespace Packets
variable {Y : GeometricRun Ω A W}

set_option maxHeartbeats 2400000 in
def read (P : Packets Y) (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (S : Ready H (Calibration.base H) s g)
    (sep : SeparatedHosts B A.support (body Y)) (hs : Y.Separated)
    (h : H.seed.SourceRate H.degreePositive H.catalogue)
    (X : Comparison (Y.history hd) R seams G)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    Reading R seams q G H ((P.history hd).family S hd hell hΛ hν paid) where
  motion := (P.comparison X).extras S hd hell hΛ hν paid
  original := rfl
  selected := rfl
  sharp := (P.comparison X).rates S hd hell hΛ hν paid
  history := (P.comparison X).lifted S hd hell hΛ hν paid
  persistent := (P.comparison X).persistent S hd hell hΛ hν paid
  sameReference := rfl
  grading := (P.history hd).grading hΛ hν paid
  positive := (P.history hd).minimum_pos
  signal := (P.history hd).growth hd
  survives := by
    intro i j hij p hp
    exact Y.survives hs i j hij p ((Y.birth_range i).subset hp)
  host := body Y
  separated := sep
  support := fun j => (P.here j).input_support.trans (inside Y j)
  center := fun j => (Y.patch j).center
  relativeSize := A.η
  relativeSize_pos := A.η_pos
  placement _ := rfl
  formula := P.formula
  rate := h
  envelope := affine_envelope W
  fixed := fun hd3 => ⟨P.series hb S sep hd3,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,
    rfl,rfl,rfl,rfl,fun _ _ hc => P.series_rates hb S sep hd3 h hc⟩

end Packets
end RitzPk.Completion.Public.PolynomialHistory
