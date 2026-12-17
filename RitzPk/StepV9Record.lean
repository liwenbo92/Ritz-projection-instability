import RitzPk.StepV9Follow
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

def Uses (D : Bank I K) (G : LocalGrids I) (j : ℕ) {m m' : ℕ} (r r' : ℕ)
    (X : Active I m) (Z : Active I m') : Prop :=
  ∃ a b, m+a = m' ∧ r+b = r' ∧ G.gap ≤ a ∧ a ≤ b ∧
    ∃ J : Jump X a b G.lo G.up G.κ, HEq Z (J.result D j)

def Recorded (I : Grid.InitialReservoir R) (k : ℕ) (m r : ℕ → ℕ) (raw : ℕ → RawSubdivision R) :=
  ∃ (S : EnclosedSeed (n+1) k) (hk : 0 < k) (K : S.CanonicalInputs hk)
    (D : Bank I K) (G : LocalGrids I) (X : ∀ j, Active I (m j)),
    (∀ j, (X j).subdivision = raw j) ∧
    Uses D G 0 0 (r 0) (Active.start I) (X 0) ∧
    ∀ j, Uses D G (j+1) (r j) (r (j+1)) (X j) (X (j+1))

theorem Prices.recorded (U : Prices D G) (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters)
    {q s g : ℕ} {err : ℝ → ℝ} (W : Levels q err s g)
    (hs : G.gap ≤ s) (hg : G.gap ≤ g) :
    Recorded I k W.m W.r (U.run hi P W hs hg).raw := by
  refine ⟨S,hk,K,D,G,fun j => (U.stream hi P W hs hg j).site,fun _ => rfl,?_,
    fun j => (U.edge hi P W hs hg j).history⟩
  have h := advance hi P (Cursor.start U) 0 le_rfl (fun _ => Cursor.start_floor U)
    (W.m 0) (W.r 0) (hs.trans W.ready) (W.before 0)
    (W.m 0) (W.r 0) (Nat.zero_add _) (Nat.zero_add _)
  exact (Classical.choice h.choose_spec).history

end RitzPk.Completion.Public.PolynomialHistory.Centered
