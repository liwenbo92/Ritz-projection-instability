import RitzPk.Completion.Public.TwinStage
import RitzPk.Completion.Core.PolynomialLevels

/-! Iterate over the *given* two clocks. An old packet is disjoint from
every later fresh cell by inclusion in nested active cells, with no fixed
corner assumption. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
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

namespace Prices
variable (U : Prices D G) (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters)
  {q s g : ℕ} {err : ℝ → ℝ} (W : Levels q err s g)

def first (hs : G.gap ≤ s) : Stage U hi P 0 (W.m 0) (W.r 0) :=
  (advance hi P (Cursor.start U) 0 le_rfl (fun _ => Cursor.start_floor U)
    (W.m 0) (W.r 0) (hs.trans W.ready) (W.before 0)
    (W.m 0) (W.r 0) (Nat.zero_add _) (Nat.zero_add _)).choose

def next (hg : G.gap ≤ g) (j : ℕ) (Y : Stage U hi P j (W.m j) (W.r j)) :
    Σ Z : Stage U hi P (j+1) (W.m (j+1)) (W.r (j+1)), Edge Y.toCursor Z := by
  have h := W.step j
  have hd := W.dominates j
  have ha : G.gap ≤ W.m (j+1) - W.m j := by omega
  have hab : W.m (j+1) - W.m j ≤ W.r (j+1) - W.r j := by omega
  have e := advance hi P Y.toCursor (j+1) (Nat.le_succ j) (fun h => (Nat.succ_ne_zero j h).elim)
    (W.m (j+1) - W.m j) (W.r (j+1) - W.r j) ha hab
    (W.m (j+1)) (W.r (j+1)) (by omega) (by omega)
  exact ⟨e.choose,Classical.choice e.choose_spec⟩

variable (hs : G.gap ≤ s) (hg : G.gap ≤ g)

def stream : ∀ j, Stage U hi P j (W.m j) (W.r j) :=
  Nat.rec (U.first hi P W hs) (fun j X => (U.next hi P W hg j X).1)

def edge (j : ℕ) : Edge (U.stream hi P W hs hg j).toCursor
    (U.stream hi P W hs hg (j+1)) :=
  (U.next hi P W hg j (U.stream hi P W hs hg j)).2

def raw (j : ℕ) : RawSubdivision R := (U.stream hi P W hs hg j).site.subdivision

def steps : Adjacent k (fun j => (U.raw hi P W hs hg j).mesh) where
  step j := (U.edge hi P W hs hg j).step

def ledger : Ledger (U.steps hi P W hs hg) W.r U.rates.descendant where
  fresh j := (U.stream hi P W hs hg j).fresh
  initial := (U.stream hi P W hs hg 0).initial rfl
  size j t := U.c * (stamp ((U.stream hi P W hs hg j).lineage t)).2
  lower j t := ((U.stream hi P W hs hg j).toCursor.compare t).1
  upper j t := ((U.stream hi P W hs hg j).toCursor.compare t).2
  inherited j t ht := le_of_eq (congrArg (fun p : ℕ × ℝ => U.c * p.2)
    ((U.edge hi P W hs hg j).keep t ht))

def region (j : ℕ) : Set (E (n+1)) :=
  ((U.raw hi P W hs hg j).mesh.T (U.stream hi P W hs hg j).site.active).cell

theorem nested (i j : ℕ) (h : i ≤ j) :
    U.region hi P W hs hg j ⊆ U.region hi P W hs hg i := by
  induction h with
  | refl => exact Subset.rfl
  | @step j _ ih => exact (U.edge hi P W hs hg j).nested.trans ih

theorem separated (i j : ℕ) (hij : i < j) (p : Fin (U.raw hi P W hs hg i).mesh.n)
    (hp : p ∈ range (U.stream hi P W hs hg i).patch.embed)
    (t : Fin (U.raw hi P W hs hg j).mesh.n) (ht : t ∈ (U.ledger hi P W hs hg).fresh j) :
    Disjoint ((U.raw hi P W hs hg i).mesh.T p).cell ((U.raw hi P W hs hg j).mesh.T t).cell := by
  cases j with
  | zero => omega
  | succ j =>
    have hsub := ((U.edge hi P W hs hg j).localize (Nat.succ_pos j) t ht).trans
      (U.nested hi P W hs hg i j (by omega))
    exact ((U.stream hi P W hs hg i).clear p hp).mono Subset.rfl hsub

def run : ReferenceRun R (U.rates.bounds.calibration I hi P) W.m W.r where
  raw := U.raw hi P W hs hg
  transitions := U.steps hi P W hs hg
  ledger := U.ledger hi P W hs hg
  patch j := (U.stream hi P W hs hg j).patch
  inserted j := (U.stream hi P W hs hg j).inserted
  wrapper j := (U.stream hi P W hs hg j).wrapper
  separated := by
    intro i j hij p hp t ht
    have h := U.separated hi P W hs hg i j hij p hp t ht
    change volume (((U.raw hi P W hs hg i).mesh.T p).cell ∩
      ((U.raw hi P W hs hg j).mesh.T t).cell) = 0
    rw [Set.disjoint_iff_inter_eq_empty.mp h,measure_empty]

/-- No dependence on the earlier schedule, the boundary clock, or
the date beyond the value of the coarse level. -/
theorem run_center (j : ℕ) :
    ((U.run hi P W hs hg).patch j).center = centerAt D (W.m j) :=
  (U.stream hi P W hs hg j).center_eq

theorem run_inside (j : ℕ) :
    physicalSectionScale ((U.run hi P W hs hg).patch j).center (dyadic (W.m j) * D.η) ''
      closure (S.geometry.outer : Set (E (n+1))) ⊆ hostAt D.chart (W.m j) := by
  rw [U.run_center hi P W hs hg j]
  exact packetAt_inside D (W.m j)

end Prices

end RitzPk.Completion.Public.PolynomialHistory.Twin
