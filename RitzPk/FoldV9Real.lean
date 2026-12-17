import RitzPk.FoldV9Host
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

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {n q N : ℕ} {D : TopologicalSpace.Opens (E (n+1))}

theorem regular (hl : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    interior (closure (Ω : Set (E d))) = (Ω : Set (E d)) :=
  regular_open_of_boundaryGraphs Ω.isOpen (fun z hz => ⟨(hl z hz).choose⟩)

theorem plain (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i))
      (H : AffineHierarchy (R.Y i).domain (Plain.core (R.Y i))),
      SameTopCells (R.Y i).mesh (Plain.core (R.Y i)) ∧ Plain.Assembly J H ∧
      ∀ᶠ m in atTop, Protected (H.mesh m) ∧
      ∃ L : Layer D (R.Y i).domain (H.mesh m) m,
        L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ A, L.Built A := by
  obtain ⟨X,O,R,i,J,H,hs,ha,h⟩ := Plain.ordered_lipschitz hd hb hn hl
  refine ⟨X,O,R,i,J,H,hs,ha,?_⟩
  filter_upwards [ha.protected_cells] with m hm
  obtain ⟨C,hC,hb'⟩ := Plain.uniform J X.K
  have he := Plain.ends J (actual X)
  rw [actual_image] at he
  let L : Layer D (R.Y i).domain (H.mesh m) m :=
    ⟨depth X,positive X,J.prismMap (actual X),regular hl,h m,fun _ => J.inner (actual X),
      he,⟨C,hC,hb' (actual X)⟩,fun ⟨_,_⟩ hx hy => (Plain.interface J (actual X) hx hy).1,
      Plain.core_meet J (actual X),((X.B.proxy_nonempty (by omega) hb hn).image
        (cut X.B)).image (R.Y i).home⟩
  exact ⟨hm,L,rfl,rfl,L.build⟩

theorem mixed [NeZero d] (hd : 2 ≤ d) (hq : 1 ≤ q) (B : Data Ω q N) (hh : B.HolderBelowOne) :
    ∃ X : Base Ω, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        Assembly J R H ∧
        (∀ u ∈ carrier B.facets, J.prismMap (actual X) (val Y.P u,0) = B.β u) ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer Ω Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧ ∃ A, L.Built A := by
  obtain ⟨X,hX⟩ := ordered_prisms hd hq B hh
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,H,h₁,h₂,ha,h₃,h⟩ := hX ε hε
  refine ⟨Y,R,J,H,h₁,h₂,ha,h₃,?_⟩
  filter_upwards [ha.protected_cells] with m hm
  obtain ⟨C,hC,hb'⟩ := Steps.uniform J X.K
  have he := Steps.ends J (actual X)
  rw [actual_image] at he
  let L : Layer Ω Y.D (H.mesh m) m :=
    ⟨depth X,positive X,J.prismMap (actual X),regular B.oneSided,h m,fun _ => J.inner (actual X),
      he,⟨C,hC,hb' (actual X)⟩,fun ⟨_,_⟩ hx hy => (Steps.interface J (actual X) hx hy).1,
      Steps.core_meet J (actual X),Y.nonempty⟩
  exact ⟨hm,L,rfl,rfl,L.build⟩
end RitzPk.FitV9.Tube.Fold
end
