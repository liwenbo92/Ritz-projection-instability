import RitzPk.Completion.Public.TwinExact
import RitzPk.Completion.Public.TwinSmoothGeometry
import RitzPk.Completion.Public.TwinSelection

/-!
# A single solution-degree calibration for all geometry degrees

The row with geometry index zero is on the exact domain. Other rows
are actual moving polynomial families. A single common reference
supports them all. No stage of any row is required to agree with a
stage of another row.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open Inputs Set Filter MeasureTheory
open scoped Classical Topology

variable {n q k r : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

def ExactRow.read {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
    {C : StructuralConstants (n+1) Ω} (Y : ExactRow I k hd C ell Λ ν r) :
    Reading I hd r where
  B := Ω
  includes := le_rfl
  k := k
  C := C
  ell := ell
  Λ := Λ
  ν := ν
  family := Y.family
  chart := Y.chart
  level := Y.level
  high := Y.high
  address_eq := Y.address_eq
  V := Y.V
  contained := Y.contained
  probe := Y.probe

abbrev underlying (R : SmoothAffineCoreRealization Ω) :=
  R.toAffineCoreRealization.toFixedRealization

variable {R : SmoothAffineCoreRealization Ω} {I : Grid.InitialReservoir (underlying R)}

def atOrder (R : SmoothAffineCoreRealization Ω) {P : BoundaryPresentation Ω q}
    (tr : BoundaryTraceRefinement P (underlying R)) : ReconstructedBoundaryReference P :=
  ⟨underlying R,tr,R.core,R.coreCompact,R.coreInterior,R.coreInside,R.affineAtCore⟩

structure MovingChoice (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (q k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) B) (ell : ℝ) where
  P : BoundaryPresentation Ω q
  joins : P.MixedJoins q
  trace : BoundaryTraceRefinement P (underlying R)
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants (n+1) k
  get : ∀ r t : ℕ, Row I joins.selected q k hd C G H ell (demand t) (slope t) r

structure JointChoice (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (k : ℕ) (hd : 2 ≤ n+1)
    (B : TopologicalSpace.Opens (E (n+1))) (ell : ℝ) where
  C : StructuralConstants (n+1) B
  E₀ : StructuralConstants (n+1) Ω
  support : C.support = I.support
  exactSupport : E₀.support = I.support
  signal : E₀.signal = C.signal
  growth : E₀.growth = C.growth
  fixed : ∀ r t : ℕ, ExactRow I k hd E₀ ell (demand t) (slope t) r
  moving : ∀ q : ℕ, MovingChoice R I (q+1) k hd C ell

def SmoothTraces (R : SmoothAffineCoreRealization Ω) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ P : BoundaryPresentation Ω q, ∃ _ : P.MixedJoins q,
    Nonempty (BoundaryTraceRefinement P (underlying R)) ∧
    SubpowerModulus (dilated (underlying R) q 1)

set_option maxHeartbeats 3600000 in
/-- The calibration and raw refinement algorithm are chosen just once.
The fresh geometry rate estimate may depend on q. -/
theorem joint_exists (hd : 2 ≤ n+1) (R : SmoothAffineCoreRealization Ω)
    (I : Grid.InitialReservoir (underlying R)) (hi : I.support ⊆ R.core)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)) (ht : SmoothTraces R)
    (hΩ : Ω ≤ B) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (hbuf : NodalImage.Buffer Ω B)
    (hk : 1 ≤ k) (hell : 0 < ell) :
    Nonempty (JointChoice R I k hd B ell) := by
  obtain ⟨P₀,_,⟨tr₀⟩,_⟩ := ht 1 le_rfl
  let T₀ := atOrder R tr₀
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨U⟩ := located_grid (q := 1) T₀ I ha hd hΩ hk seed (fun _ => 0)
    (local_grids (by omega) I)
  obtain ⟨E₀,hE,hs,hg,hfixed⟩ := exact_rows hd T₀ I U hell
  refine ⟨{
    C := U.A.structural
    E₀ := E₀
    support := U.support
    exactSupport := hE
    signal := hs
    growth := hg
    fixed := fun r t => Classical.choice (hfixed r _ _ (demand_pos t) (slope_gt_one t))
    moving := ?_ }⟩
  intro q
  apply Classical.choice
  have hq : 1 ≤ q+1 := by omega
  obtain ⟨P,J,⟨tr⟩,hw⟩ := ht (q+1) hq
  let T := atOrder R tr
  let W := U.retarget T rfl
    (polynomialInterpolationError (q+1) (dilated (underlying R) (q+1) 1))
  obtain ⟨G,hG⟩ := volume_rows (T := T) (I := I) hd hq J hi (R.regular (q+1))
    hw hΩ hb hbuf W hell
  exact ⟨⟨P,J,tr,G,W.H,fun r t => Classical.choice (hG r _ _ (demand_pos t) (slope_gt_one t))⟩⟩

namespace JointChoice
variable (D : JointChoice R I k hd B ell) (hB : Ω ≤ B)

/-- A geometry index is used only for selecting a record, never as
a degree of a zero-degree approximating map. -/
def read (r t : ℕ) : ℕ → Reading I hd r
  | 0 => (D.fixed r t).read
  | q+1 => ((D.moving q).get r t).read hB

end JointChoice
end RitzPk.Completion.Public.PolynomialHistory.Twin
