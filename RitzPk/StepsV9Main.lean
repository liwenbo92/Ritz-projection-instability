import RitzPk.StepsV9Join
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Steps
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Geometry.Staircase
open scoped Classical Topology NNReal
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

variable {M : BoundaryFittedMesh O} {s t : Finset (E d)}
variable {r h : ℝ} {i j : ℕ}
variable {m : ℕ}

open Completion.Geometry.P18 GaugeLevel Presentation
variable {Ω : TopologicalSpace.Opens (E d)} [NeZero d] {q N : ℕ} {D : Data Ω q N}
variable {X : Base Ω} {Y : (projected X D).Flattening} {K : ℝ≥0}
variable (J : Weld X D Y)

structure Assembly (R : ResolvedDomain Y.D Y.tests)
    (H : AffineHierarchy Y.D R.mesh) : Prop where
  protected_cells : ∀ᶠ m in atTop, Protected (H.mesh m)
  closed_pieces : ∀ m, J.RegularPrisms (refineCore R H m)
  diameters : ∀ K : ℝ≥0, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (Z : Height X K) (m : ℕ) (U : Tile (H.mesh m) m),
      a * dyadic m ≤ diam (J.prismMap Z '' U.cell (depth X)) ∧
      diam (J.prismMap Z '' U.cell (depth X)) ≤ b * dyadic m
  physical : ∀ K : ℝ≥0, ∀ (Z : Height X K) (m : ℕ),
    let L := H.mesh m
    Finite (Tile L m) ∧
    closure (Z.home '' (X.B.proxy : Set (E d))) =
      L.complex.space ∪ ⋃ U : Tile L m, J.prismMap Z '' U.cell (depth X) ∧
    ∀ U : Tile L m,
      (∃ v : Option U.face → E d × ℝ, AffineIndependent ℝ v ∧
        Fintype.card (Option U.face) = d+1 ∧ U.nodes (depth X) = range v ∧
        U.cell (depth X) = convexHull ℝ (range v)) ∧
      Prod.fst '' U.cell (depth X) = convexHull ℝ (U.face : Set (E d)) ∧
      (∀ V : Tile L m, J.prismMap Z '' U.cell (depth X) ∩ J.prismMap Z '' V.cell (depth X) =
        J.prismMap Z '' convexHull ℝ (U.nodes (depth X) ∩ V.nodes (depth X))) ∧
      (∀ s ∈ L.complex.faces,
        J.prismMap Z '' U.cell (depth X) ∩ convexHull ℝ (s : Set (E d)) =
          convexHull ℝ ((if U.row.val = 0 then level U.pivot 0 else ∅) ∩ (s : Set (E d))))

theorem assemble (R : ResolvedDomain Y.D Y.tests) (H : AffineHierarchy Y.D R.mesh)
    (hq : 1 ≤ q) (hh : D.HolderBelowOne) : Assembly J R H := by
  refine ⟨protect H Y.nonempty,fun m => J.regular_prisms _ hq hh,metric J _ H,?_⟩
  intro K Z m L
  refine ⟨Tile.finite,?_,fun U =>
    ⟨U.simplex (positive X),U.projection _,same_face J Z U,core_meet J Z U⟩⟩
  rw [L.carrier_eq,← image_iUnion,tiles L m Y.regular (positive X)]
  exact (separation J Z).1

theorem ordered_prisms (hd : 2 ≤ d) (hq : 1 ≤ q) (D : Data Ω q N) (hh : D.HolderBelowOne) :
    ∃ X : Base Ω, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X D).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X D Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        Assembly J R H ∧
        (∀ u ∈ carrier D.facets, J.prismMap (actual X) (val Y.P u,0) = D.β u) ∧
        ∀ m, closure (Ω : Set (E d)) = (H.mesh m).complex.space ∪
          ⋃ U : Tile (H.mesh m) m, J.prismMap (actual X) '' U.cell (depth X) := by
  obtain ⟨X,hX⟩ := fitted_prisms hd hq D hh
  refine ⟨X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,hv,hl,_,ho,_⟩ := hX ε hε
  obtain ⟨H⟩ := exists_affineHierarchy hd Y.D Y.bounded Y.nonempty R.mesh
  have ha := assemble J R H hq hh
  refine ⟨Y,R,J,H,hv,hl,ha,ho,fun m => ?_⟩
  have he := (ha.physical _ (actual X) m).2.1
  rwa [actual_image] at he

end RitzPk.FitV9.Tube.Steps
end
