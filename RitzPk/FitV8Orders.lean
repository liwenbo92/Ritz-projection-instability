import RitzPk.FitV8Packets
import RitzPk.Completion.Public.TwinAffineGeometry
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open Inputs Set Filter MeasureTheory
open scoped Classical Topology

variable {n q k r : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

set_option maxHeartbeats 3600000 in
/-- The calibration and raw refinement algorithm are chosen just once.
The fresh geometry rate estimate may depend on q. -/
theorem fixed_order_data (hd : 2 ≤ n+1) (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (hi : I.support ⊆ R.core)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)) (ht : SmoothTraces R)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hbuf : NodalImage.Buffer Ω B)
    (hk : 1 ≤ k) (hell : 0 < ell) :
    ∃ D : JointChoice R I k hd B ell, ∀ q r t, LocalRow ((D.moving q).get r t) R.core := by
  obtain ⟨P₀,_,⟨tr₀⟩,_⟩ := ht 1 le_rfl
  let T₀ := atOrder R tr₀
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U⟩ := located_grid (q := 1) T₀ I ha hd hΩ hk seed (fun _ => 0)
    (local_grids (by omega) I)
  obtain ⟨E₀,hE,hs,hg,hfixed⟩ := exact_rows hd T₀ I U hell
  have hmove (q : ℕ) : ∃ D : MovingChoice R I (q+1) k hd U.A.structural ell,
      ∀ r t, LocalRow (D.get r t) R.core := by
    have hq : 1 ≤ q+1 := by omega
    obtain ⟨P,J,⟨tr⟩,hw⟩ := ht (q+1) hq
    let T := atOrder R tr
    let W := U.retarget T rfl
      (polynomialInterpolationError (q+1) (dilated (underlying R) (q+1) 1))
    obtain ⟨G,hG⟩ := loc_volume_rows (T := T) (I := I) hd hq J hi (R.regular (q+1))
      hw hΩ hb hbuf W hell
    choose row hrow using fun r t => hG r _ _ (demand_pos t) (slope_gt_one t)
    exact ⟨⟨P,J,tr,G,W.H,row⟩,hrow⟩
  choose move hmove using hmove
  exact ⟨⟨U.A.structural,E₀,U.support,hE,hs,hg,fun r t =>
    Classical.choice (hfixed r _ _ (demand_pos t) (slope_gt_one t)),move⟩,hmove⟩

theorem inner_order (hd : 2 ≤ n+1) (R : SmoothAffineCoreRealization Ω) :
    ∃ I : Grid.InitialReservoir (underlying R), I.support ⊆ interior R.core ∧
      R.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside (by omega) (underlying R)
    R.coreInterior R.coreInside
  refine ⟨I,hI,R.affineAtCore _ ?_⟩
  obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
  have hx' : x ∈ I.support := interior_subset hx
  exact ⟨x,I.subdivision.physical_subset I.cell hx',interior_subset (hI hx')⟩

end RitzPk.Completion.Public.PolynomialHistory.Twin
