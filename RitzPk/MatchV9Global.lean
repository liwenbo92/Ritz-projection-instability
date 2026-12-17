import RitzPk.MatchV9Local
import RitzPk.RouteV9Core
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open scoped Classical Topology NNReal ContDiff
variable {n m : ℕ} {D O : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O} {L : Layer D O M m} {A : Batch D L.G}
attribute [local instance] ord
namespace Match
open Foot Inter FullMappedNodal PolynomialNodal

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q : ℕ} {X : Base D} {R : FixedRealization (innerDomain X.B)} {V : Stage R 1}
  (J : Join X V) {M₀ : BoundaryFittedMesh V.domain} {W : Layer D V.domain M₀ m}
  {B : Batch D W.G}

open ProductError

variable {K : ℝ≥0} {Z : Height X K} {j : ℕ}

open FixedChart
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Fiber
variable (S : W.Start B)

variable {U : FixedRealization Ω} {P : Order U.mesh}

theorem constant_on_core (S : L.Start A) (hq : 0 < q) (T : RawSubdivision A.fixed)
    {x : E (n+1)} (hx : x ∈ closure (D : Set (E (n+1)))) (ho : x ∈ (O : Set (E (n+1)))) :
    NodalImage.nodal T.mesh q x = x := by
  rw [T.mesh.cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨a,ha⟩ := Route.flat S (T.parent i) (T.physical_subset i hi) ho
  have he : EqOn (T.mesh.T i).forward a (T.mesh.T i).refCell := by
    rw [T.forward_eq]; exact ha.mono (T.referenceInto i)
  refine (nodal_on T.realization hq i hi).trans ?_
  change poly T.mesh q i ((T.mesh.T i).inverse x) = x
  rw [poly_affine T.mesh hq i a he,← he ((T.mesh.T i).mapsInverse hi),(T.mesh.T i).rightInverse hi]

def Pattern (S : L.Start A) (j : ℕ) (T : RawSubdivision A.fixed) :=
  ∃ Q : Order T.mesh, ∀ i, T.parent i ≠ S.I.subdivision.parent S.I.cell →
    State.Direct S.order j T Q i

theorem unchanged (S : L.Start A) (hq : 0 < q) (T : RawSubdivision A.fixed)
    (hp : Pattern S j T) :
    EqOn (NodalImage.nodal T.mesh q) (NodalImage.nodal (stage S.order j).mesh q)
      (closure (D : Set (E (n+1)))) := by
  obtain ⟨Q,hQ⟩ := hp
  intro x hx
  by_cases h : x ∈ (O : Set (E (n+1)))
  · exact (constant_on_core S hq T hx h).trans (constant_on_core S hq _ hx h).symm
  have h₁ := hx
  rw [T.mesh.cover] at h₁
  obtain ⟨i,hi⟩ := mem_iUnion.mp h₁
  have hi' : T.parent i ≠ S.I.subdivision.parent S.I.cell := by
    rw [S.parent]
    intro he
    exact h (S.inside (he ▸ T.physical_subset i hi))
  let R := stage S.order j
  rw [R.mesh.cover] at hx
  obtain ⟨l,hl⟩ := mem_iUnion.mp hx
  exact (direct hq T Q i (hQ i hi') hi).trans
    (direct hq R _ l (State.direct S.order j l) hl).symm

def regrid (S : L.Start A) (T : RawSubdivision A.fixed) (hp : Pattern S j T)
    (Y : Stage (stage S.order j).realization q K) : Motion T.realization q K :=
  ⟨Y.positive,Y.home,Y.lip,Y.invLip,Y.agrees.trans (unchanged S Y.positive T hp).symm⟩

end Match
end RitzPk.FitV9.Tube.Fold
end
