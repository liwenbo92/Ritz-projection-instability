import RitzPk.PlainV9Join
import RitzPk.PlainV9Complex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Plain
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} [NeZero d]
open GaugeLevel PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {X : Base Ω} {K : ℝ≥0}
variable {R0 : FixedRealization (innerDomain X.B)} {Y : Stage R0 1}

open Steps
variable (J : Join X Y)
variable {m : ℕ}
structure Assembly
    (H : AffineHierarchy Y.domain (core Y)) : Prop where
  protected_cells : ∀ᶠ m in atTop, Protected (H.mesh m)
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

theorem assemble (H : AffineHierarchy Y.domain (core Y))
    (hn : (Y.domain : Set (E d)).Nonempty) : Assembly J H := by
  refine ⟨protect H hn,metric J _ H,?_⟩
  intro K Z m L
  refine ⟨Tile.finite,?_,fun U =>
    ⟨U.simplex (positive X),U.projection _,same_face J Z U,core_meet J Z U⟩⟩
  have hr : (innerDomain X.B : Set (E d)) =
      interior (closure (innerDomain X.B : Set (E d))) := by
    symm
    apply regular_open_of_boundaryGraphs (innerDomain X.B).isOpen
    intro z hz
    exact ⟨(inner_regular X.B _ _ 2 z hz).choose⟩
  have hy : (Y.domain : Set (E d)) = interior (closure (Y.domain : Set (E d))) :=
    Completion.Geometry.CellwiseLift.regular_image Y.home rfl hr
  rw [L.carrier_eq,← image_iUnion,tiles L m hy (positive X)]
  exact (separation J Z).1

variable {n : ℕ} {D : TopologicalSpace.Opens (E (n+1))}

theorem ordered_lipschitz (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (hl : HasOneSidedLipschitzBoundary (D : Set (E (n+1)))) :
    ∃ (X : Base D) (O : TopologicalSpace.Opens (E (n+1)))
      (R : Row (innerDomain X.B) O 1) (i : ℕ) (J : Join X (R.Y i))
      (H : AffineHierarchy (R.Y i).domain (core (R.Y i))),
      SameTopCells (R.Y i).mesh (core (R.Y i)) ∧ Assembly J H ∧
      ∀ m, closure (D : Set (E (n+1))) = (H.mesh m).complex.space ∪
        ⋃ U : Tile (H.mesh m) m, J.prismMap (actual X) '' U.cell (depth X) := by
  obtain ⟨X,O,R,i,J,_⟩ := appendix_F1 hd hb hn hl
  let Y := R.Y i
  have ha : Bornology.IsBounded (Y.domain : Set (E (n+1))) :=
    Y.lip.isBounded_image ((cut_lip X.B).isBounded_image (hb.subset X.B.proxy_subset))
  have hne : (Y.domain : Set (E (n+1))).Nonempty :=
    ((X.B.proxy_nonempty (by omega) hb hn).image (cut X.B)).image Y.home
  obtain ⟨H⟩ := exists_affineHierarchy hd Y.domain ha hne (core Y)
  have a := assemble J H hne
  refine ⟨X,O,R,i,J,H,same Y,a,fun m => ?_⟩
  have he := (a.physical _ (actual X) m).2.1
  rwa [actual_image] at he

end RitzPk.FitV9.Tube.Plain
end
