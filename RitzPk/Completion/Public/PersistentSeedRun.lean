import RitzPk.Completion.Public.PersistentSeedStage

/-! Production of the entire equal-clock reference run, before lifting
to an inner physical domain. No hypothesis supplies an inserted mesh or
a successful history. The affine-parent premise is explicit. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open PersistentFrozen GridLedger

namespace Budget
variable {D : Bank I K} (U : Budget D) (hi : I.support ⊆ (B : Set (E (n+1))))
  (P : Parameters) (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0)

def first : Stage U hi P 0 (r 0) :=
  (SeedGrid.advance hi P (State.start U) 0 le_rfl (by omega)
    (r 0) hs (r 0) (Nat.zero_add _)).1

def next (j : ℕ) (Y : Stage U hi P j (r j)) :
    Σ Z : Stage U hi P (j+1) (r (j+1)), Edge Y.toState Z.toState :=
  SeedGrid.advance hi P Y.toState (j+1) (Nat.le_succ j) (by omega)
    (r (j+1) - r j) (Nat.sub_pos_of_lt (hm (Nat.lt_succ_self j))) (r (j+1))
    (Nat.add_sub_of_le (hm (Nat.lt_succ_self j)).le)

def stream : ∀ j, Stage U hi P j (r j) :=
  Nat.rec (U.first hi P r hs) (fun j X => (U.next hi P r hm j X).1)

def edge (j : ℕ) : Edge (U.stream hi P r hm hs j).toState
    (U.stream hi P r hm hs (j+1)).toState :=
  (U.next hi P r hm j (U.stream hi P r hm hs j)).2

def raw (j : ℕ) : RawSubdivision R := (U.stream hi P r hm hs j).grid.subdivision

def steps : Adjacent k (fun j => (U.raw hi P r hm hs j).mesh) where
  step j := (U.edge hi P r hm hs j).step

def ledger : Ledger (U.steps hi P r hm hs) r U.rates.descendant where
  fresh j := {t | ((U.stream hi P r hm hs j).lineage t).birthStage = j}
  initial t := Nat.eq_zero_of_le_zero ((U.stream hi P r hm hs 0).invariant t).stage
  size j t := U.c * (stamp ((U.stream hi P r hm hs j).lineage t)).2
  lower j t :=
    let Y := U.stream hi P r hm hs j
    (U.compare Y.grid Y.lineage Y.invariant t).1
  upper j t :=
    let Y := U.stream hi P r hm hs j
    (U.compare Y.grid Y.lineage Y.invariant t).2
  inherited j t ht := le_of_eq (congrArg (fun p : ℕ × ℝ => U.c * p.2)
    ((U.edge hi P r hm hs j).keep t ht))

theorem separated (i j : ℕ) (hij : i < j) (p : Fin (U.raw hi P r hm hs i).mesh.n)
    (hp : p ∈ range (U.stream hi P r hm hs i).patch.embed)
    (t : Fin (U.raw hi P r hm hs j).mesh.n) (ht : t ∈ (U.ledger hi P r hm hs).fresh j) :
    Disjoint ((U.raw hi P r hm hs i).mesh.T p).cell ((U.raw hi P r hm hs j).mesh.T t).cell := by
  let X := U.stream hi P r hm hs i
  let Y := U.stream hi P r hm hs j
  have hsub := (Y.allocation (by omega) t ht).trans
    (later_anchor_subset_reservoir X.positive Y.positive (hm hij))
  exact (unfilled_reservoir_disjoint_anchor (I := I) (by omega : 0 < n+1) (r i)
    X.positive).symm.mono (X.core p hp) hsub

def run : ReferenceRun R (U.rates.bounds.calibration I hi P) r r where
  raw := U.raw hi P r hm hs
  transitions := U.steps hi P r hm hs
  ledger := U.ledger hi P r hm hs
  patch j := (U.stream hi P r hm hs j).patch
  inserted j := by
    intro t ht
    exact (U.stream hi P r hm hs j).inserted t ht
  wrapper j := (U.stream hi P r hm hs j).wrapper
  separated := by
    intro i j hij p hp t ht
    have h := U.separated hi P r hm hs i j hij p hp t ht
    change volume (((U.raw hi P r hm hs i).mesh.T p).cell ∩
      ((U.raw hi P r hm hs j).mesh.T t).cell) = 0
    rw [Set.disjoint_iff_inter_eq_empty.mp h,measure_empty]

end Budget

theorem equal_clock_runs (I : Grid.InitialReservoir R)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hi : I.support ⊆ (B : Set (E (n+1)))) (K : S.CanonicalInputs hk) :
    ∃ G : Bounds K, ∀ (P : Parameters) (r : ℕ → ℕ), StrictMono r → 1 ≤ r 0 →
      Nonempty (ReferenceRun R (G.calibration I hi P) r r) := by
  obtain ⟨D⟩ := bank_exists I ha K
  obtain ⟨U⟩ := budget_exists D
  exact ⟨U.rates.bounds,fun P r hm hs => ⟨U.run hi P r hm hs⟩⟩

/-- Choose the preliminary grid *at* an affine parent. Only the relative
support of this produced reservoir is used for the calibration. -/
theorem runs_at_affine_parent (R : FixedRealization Ω) (p : Fin R.mesh.n)
    (hp : R.mesh.WholeMapAffine p) (hi : Ω ≤ B) (K : S.CanonicalInputs hk) :
    ∃ I : Grid.InitialReservoir R, I.subdivision.parent I.cell = p ∧
      ∃ G : Bounds K, ∀ (P : Parameters) (r : ℕ → ℕ), StrictMono r → 1 ≤ r 0 →
        Nonempty (ReferenceRun R (G.calibration I (I.support_inside.trans hi) P) r r) := by
  obtain ⟨I,he⟩ := Grid.initialReservoir_at (by omega : 0 < n+1) R p
  exact ⟨I,he,equal_clock_runs I (by rw [he]; exact hp) (I.support_inside.trans hi) K⟩

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
