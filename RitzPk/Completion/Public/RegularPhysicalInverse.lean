import RitzPk.Completion.Public.RegularPhysicalMetrics
import RitzPk.Completion.Geometry.InverseRepresentatives

/-!
# Genuine regular representatives on the final exact-domain mesh

If the boundary extensions are globally smooth the proof uses a single
smooth inverse on a neighborhood of each physical closed cell. Otherwise
one common inverse per cell is selected at the specified finite order.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.ClosedFaces.ProjectionAt
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzPk.Completion.Geometry PersistentFixed
open scoped Classical Topology
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : ClosedFaces Ω m}
  {S : RawSubdivision P.realization} {L : ℝ}
  (X : ProjectionAt P S L) (hd : 2 ≤ d) (hm : 1 ≤ m)

include hm in
theorem choose_inverse (i : Fin S.mesh.n) :
    ∃ V : InversePatch.Data (((X.image hd).raw.T i)) (↑m : WithTop ℕ∞),
      P.GlobalSmooth → ContDiffOn ℝ (↑(⊤ : ℕ∞)) V.g V.V := by
  let T := (X.image hd).raw.T i
  let A := (X.stage hd hm).regularCell i
  by_cases h : P.GlobalSmooth
  · obtain ⟨D⟩ := InversePatch.exists_data T (by simp : (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))
      ((X.regular i).2 h) A.nonsingular
    let V : InversePatch.Data T (↑m : WithTop ℕ∞) := {
      g := D.g
      V := D.V
      op := D.op
      contains := D.contains
      regular := D.regular.of_le (WithTop.coe_le_coe.mpr (show (m : ℕ∞) ≤ ⊤ from le_top))
      eqOn := D.eqOn
      measurable := D.measurable
      right := D.right }
    exact ⟨V,fun _ => D.regular⟩
  · obtain ⟨D⟩ := InversePatch.exists_reversible_on T
      (by exact_mod_cast hm : (1 : WithTop ℕ∞) ≤ ↑m)
      A.neighborhood_open A.contains A.regular A.nonsingular
    exact ⟨D.toData,fun hs => (h hs).elim⟩

def inverse (i : Fin S.mesh.n) :=
  Classical.choose (X.choose_inverse hd hm i)

def output : MappedMesh Ω :=
  InversePatch.mesh (X.image hd).raw (X.inverse hd hm)

theorem space (k : Fin S.mesh.n → ℕ) :
    fullMappedP Ω k (X.output hd hm).T = fullMappedP Ω k (X.image hd).raw.T :=
  InversePatch.range_eq (X.image hd).raw (X.inverse hd hm) k

def forward (i : Fin S.mesh.n) : RegularCellExtension ((X.output hd hm).T i) m where
  neighborhood := ((X.stage hd hm).regularCell i).neighborhood
  neighborhood_open := ((X.stage hd hm).regularCell i).neighborhood_open
  contains := ((X.stage hd hm).regularCell i).contains
  regular := ((X.stage hd hm).regularCell i).regular
  nonsingular := ((X.stage hd hm).regularCell i).nonsingular

def backward (i : Fin S.mesh.n) : InverseRegularCellExtension ((X.output hd hm).T i) m where
  neighborhood := (X.inverse hd hm i).V
  neighborhood_open := (X.inverse hd hm i).op
  contains := (X.inverse hd hm i).contains
  regular := (X.inverse hd hm i).regular

def smooth (h : P.GlobalSmooth) (i : Fin S.mesh.n) : SmoothCellGeometry ((X.output hd hm).T i) where
  forward := first_extension (X.forward hd hm i) hm
  forwardSmooth := ((X.regular i).2 h).contDiffOn
  inverse := {
    neighborhood := (X.inverse hd hm i).V
    neighborhood_open := (X.inverse hd hm i).op
    contains := (X.inverse hd hm i).contains
    regular := (X.inverse hd hm i).regular.of_le (by exact_mod_cast hm) }
  inverseSmooth := (Classical.choose_spec (X.choose_inverse hd hm i)) h

def firstCover : ChartRestrictions P.realization.mesh (X.output hd hm) (X.motion.home hd) :=
  let D := X.start hd
  ⟨D.parent,D.reference,D.referenceInto,D.forwardIdentity⟩

def nextCover {T : RawSubdivision P.realization} {L' : ℝ} (Y : ProjectionAt P T L')
    (D : ChartRestrictions S.mesh T.mesh id) :
    ChartRestrictions (X.output hd hm) (Y.output hd hm) (X.motion.between Y.motion hd) :=
  let B := X.step hd Y D
  ⟨B.parent,B.reference,B.referenceInto,B.forwardIdentity⟩

end RitzPk.Completion.Public.PolynomialHistory.ClosedFaces.ProjectionAt
