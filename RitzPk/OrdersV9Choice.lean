import RitzPk.OrdersV9Raise
import RitzPk.OrdersV9Supply
import RitzPk.BraidV9Joint
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open RitzMain.Analysis.ScaleSelection
open Inputs Set Filter MeasureTheory
open scoped Classical Topology

variable {n q k r : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

open RitzPk.Presentation RitzPk.FitV9
variable {N : ℕ} {A : Data Ω 1 N} {P : BoundaryPresentation Ω 1}
set_option maxHeartbeats 3600000 in
/-- The calibration and raw refinement algorithm are chosen just once.
The fresh geometry rate estimate may depend on q. -/
theorem prism_order_data (hd : 2 ≤ n+1) (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (hi : I.support ⊆ R.core)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)) (h : FitV9.Orders.Smooth A)
    (F : Refinement A P) (b : BoundaryTraceRefinement P (underlying R)) (W₀ : P.MixedJoins 1)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hbuf : NodalImage.Buffer Ω B)
    (hk : 1 ≤ k) (hell : 0 < ell) :
    ∃ D : JointChoice R I k hd B ell, ∀ q, (D.moving q).P = FitV9.Orders.raised h F (q+1) ∧
      (D.moving q).joins.selected = W₀.selected ∧ ∀ r t, LocalRow ((D.moving q).get r t) R.core := by
  let T₀ := atOrder R b
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U⟩ := Centered.located_grid (q := 1) T₀ I ha hd hΩ hk seed (fun _ => 0)
    (Centered.local_grids (by omega) I)
  have hmove (q : ℕ) : ∃ D : MovingChoice R I (q+1) k hd U.A.structural ell,
      D.P = FitV9.Orders.raised h F (q+1) ∧ D.joins.selected = W₀.selected ∧
      ∀ r t, LocalRow (D.get r t) R.core := by
    have hq : 1 ≤ q+1 := by omega
    let P' := FitV9.Orders.raised h F (q+1)
    let J := FitV9.Orders.seams h F W₀ hq
    let tr := FitV9.Orders.refinement h F b (q+1)
    have hw := smooth_subpower R (q+1)
    let T := atOrder R tr
    let W := change_degree U T rfl
      (polynomialInterpolationError (q+1) (dilated (underlying R) (q+1) 1))
    obtain ⟨G,hG⟩ := indexed_volume_rows (T := T) (I := I) hd hq J hi (R.regular (q+1))
      hw hΩ hb hbuf W hell
    choose row hrow using fun r t => hG r _ _ (demand_pos t) (slope_gt_one t)
    exact ⟨⟨P',J,tr,G,W.H,row,fun r t => (hrow r t).1⟩,rfl,rfl,fun r t => (hrow r t).2⟩
  choose move hmove using hmove
  exact ⟨⟨U.A.structural,U.support,move⟩,hmove⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
end
