import RitzPk.UnionV9Mixed
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open RitzMain.Analysis.ScaleSelection
open Inputs Set Filter MeasureTheory
open scoped Classical Topology

variable {n q k r : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

variable {P : BoundaryPresentation Ω q}
def change_degree {p : ℕ} {P₀ : BoundaryPresentation Ω p}
    {T₀ : ReconstructedBoundaryReference P₀}
    {I : Grid.InitialReservoir T₀.realization}
    (U : Centered.LocatedGrid T₀ I B k 1 (fun _ => 0))
    (T : ReconstructedBoundaryReference P) (h : T₀.realization = T.realization)
    (err : ℝ → ℝ) :
    Centered.LocatedGrid T (h ▸ I) B k q err := by
  cases T₀ with
  | mk R htrace core hc hi hin ha =>
    change R = T.realization at h
    subst R
    refine {
      H := U.H, A := U.A, support := U.support, chart := U.chart,
      κ := U.κ, up := U.up, shape_pos := U.shape_pos, upper_pos := U.upper_pos,
      first := U.first, place := ?_ }
    intro s g hs hg W
    let W₀ : Levels 1 (fun _ => 0) s g := {
      m := W.m, r := W.r, ready := W.ready, before := W.before, step := W.step,
      dominates := W.dominates, linear := W.linear
      interpolation := fun j => by rw [pow_one]; exact (dyadic_pos _).le }
    obtain ⟨X,sz,hx,hy,hf,hl⟩ := U.place hs hg W₀
    exact ⟨X,⟨sz.lift,sz.distortion,sz.shape,sz.maximum,sz.boundary⟩,hx,hy,hf,hl⟩

structure MovingChoice (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (q k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) B) (ell : ℝ) where
  P : BoundaryPresentation Ω q
  joins : P.MixedJoins q
  trace : BoundaryTraceRefinement P (underlying R)
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants (n+1) k
  get : ∀ r t : ℕ, Row I joins.selected q k hd C G H ell (demand t) (slope t) r
  unit : ∀ r t, (get r t).persistent.scaleUnit = 1

structure JointChoice (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (k : ℕ) (hd : 2 ≤ n+1)
    (B : TopologicalSpace.Opens (E (n+1))) (ell : ℝ) where
  C : StructuralConstants (n+1) B
  support : C.support = I.support
  moving : ∀ q : ℕ, MovingChoice R I (q+1) k hd C ell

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
  obtain ⟨U⟩ := Centered.located_grid (q := 1) T₀ I ha hd hΩ hk seed (fun _ => 0)
    (Centered.local_grids (by omega) I)
  have hmove (q : ℕ) : ∃ D : MovingChoice R I (q+1) k hd U.A.structural ell,
      ∀ r t, LocalRow (D.get r t) R.core := by
    have hq : 1 ≤ q+1 := by omega
    obtain ⟨P,J,⟨tr⟩,hw⟩ := ht (q+1) hq
    let T := atOrder R tr
    let W := change_degree U T rfl
      (polynomialInterpolationError (q+1) (dilated (underlying R) (q+1) 1))
    obtain ⟨G,hG⟩ := indexed_volume_rows (T := T) (I := I) hd hq J hi (R.regular (q+1))
      hw hΩ hb hbuf W hell
    choose row hrow using fun r t => hG r _ _ (demand_pos t) (slope_gt_one t)
    exact ⟨⟨P,J,tr,G,W.H,row,fun r t => (hrow r t).1⟩,fun r t => (hrow r t).2⟩
  choose move hmove using hmove
  exact ⟨⟨U.A.structural,U.support,move⟩,hmove⟩

variable {R : SmoothAffineCoreRealization Ω} {I : Grid.InitialReservoir (underlying R)}
    (D : ∀ s : ℕ, JointChoice R I (s+1) hd B ell) (hB : Ω ≤ B)

def slot (s p t : ℕ) := Nat.pair s (Nat.pair p t)

def gather : Centered.Gather I hd where
  row r := (((D (Nat.unpair r).1).moving (Nat.unpair (Nat.unpair r).2).1).get r
    (Nat.unpair (Nat.unpair r).2).2).read hB

theorem wins (hd3 : 3 ≤ n+1) {e : ℝ} (he : 0 < e) (s p t : ℕ) :
    ((((D s).moving p).get (slot s p t) t).read hB).Wins ((gather D hB).datum hd3 he).u := by
  have h := (gather D hB).signal_tail hd3 he (slot s p t)
  have hr : (gather D hB).row (slot s p t) = (((D s).moving p).get (slot s p t) t).read hB := by
    dsimp only [gather,slot]
    have hx := Nat.unpair_pair s (Nat.pair p t)
    generalize Nat.unpair (Nat.pair s (Nat.pair p t)) = x at hx ⊢
    subst x
    have hy := Nat.unpair_pair p t
    generalize Nat.unpair (Nat.pair p t) = y at hy ⊢
    subst y
    rfl
  rw [hr] at h
  exact h

end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
