import RitzPk.TrackV9Paid
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

def Layer.Start.roots (Y : L.Start A) : Centered.Roots Y.I :=
  ⟨Y.order,Y.offset,Y.ancestry⟩

theorem Layer.Start.excluded (Y : L.Start A) (U : Steps.Tile M m) :
    Disjoint (A.fixed.mesh.T Y.host).cell (L.chart '' U.cell L.r) := by
  apply disjoint_left.mpr
  rintro _ hx ⟨⟨y,t⟩,hy,rfl⟩
  have ho := Y.inside hx
  have hb := L.sub U hy
  have e : t = -L.r := L.edge _ hb (subset_closure ho)
  subst t
  rw [L.lower y hb.1] at ho
  exact hb.1.2 (O'.isOpen.interior_eq.symm.subset ho)

def Layer.Start.Insertions (Y : L.Start A) :=
  History A.fixed Y.order ∧
  (∀ U : Steps.Tile M m, Disjoint (A.fixed.mesh.T Y.host).cell (L.chart '' U.cell L.r)) ∧
  ∀ k : ℕ, 1 ≤ k → ∃ B : Centered.Book Y.roots k, Centered.Both B

theorem Layer.Start.insertions (Y : L.Start A) (hd : 2 ≤ n+1) : Y.Insertions := by
  refine ⟨history (by omega) Y.order,Y.excluded,?_⟩
  intro k hk
  have ha : A.fixed.mesh.WholeMapAffine (Y.I.subdivision.parent Y.I.cell) := by
    rw [Y.parent]; exact Y.affine
  obtain ⟨B⟩ := Centered.bind Y.roots ha hd hk
  exact ⟨B,Centered.both B⟩

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

theorem plain_G2 (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i))
      (H : AffineHierarchy (R.Y i).domain (Plain.core (R.Y i))),
      SameTopCells (R.Y i).mesh (Plain.core (R.Y i)) ∧ Plain.Assembly J H ∧
      ∀ᶠ m in atTop, Protected (H.mesh m) ∧
      ∃ L : Layer D (R.Y i).domain (H.mesh m) m,
        L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions := by
  obtain ⟨X,O,R,i,J,H,hs,ha,h⟩ := plain hd hb hn hl
  refine ⟨X,O,R,i,J,H,hs,ha,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨hp,L,hr,hc,_⟩ := hm
  obtain ⟨A,⟨Y⟩⟩ := L.begin_grid (by omega) hp
  exact ⟨hp,L,hr,hc,A,Y,Y.insertions hd⟩

theorem mixed_G2 (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data D q N) (hh : B.HolderBelowOne) :
    ∃ X : Base D, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        Assembly J R H ∧
        (∀ u ∈ carrier B.facets, J.prismMap (actual X) (val Y.P u,0) = B.β u) ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer D Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ (A : Batch D L.G) (Y : L.Start A), Y.Insertions := by
  obtain ⟨X,hX⟩ := mixed hd hq B hh
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,H,h₁,h₂,ha,h₃,h⟩ := hX ε hε
  refine ⟨Y,R,J,H,h₁,h₂,ha,h₃,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨hp,L,hr,hc,_⟩ := hm
  obtain ⟨A,⟨Z⟩⟩ := L.begin_grid (by omega) hp
  exact ⟨hp,L,hr,hc,A,Z,Z.insertions hd⟩
end RitzPk.FitV9.Tube.Fold
end
