import RitzPk.Completion.Public.PersistentSeedMetrics

/-!
# Ordered grid ancestry outside the inserted affine parent

Keep the actual order of the fine mesh. Merely remembering the diameter,
birth level or unordered vertices would not identify the reference
simplex after the next refinement. Gaps may vary with the stage.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentFixed PersistentReference PersistentFrozen
open Set
open scoped Classical

section GridAncestry

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {m : ℕ}

inductive Chain (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ℕ → AffineBasis (Fin (d+1)) ℝ (E d) → Prop
  | root : Chain b 0 b
  | step {m : ℕ} {a : AffineBasis (Fin (d+1)) ℝ (E d)} (h : Chain b m a)
      (g : ℕ) (hg : 0 < g) (z : OrderedGridCellLabel d (2^g) (by positivity)) :
      Chain b (m+g) (macroGridBases a (2^g) (by positivity) z)

def OrderedFollows (I : Grid.InitialReservoir R) (m : ℕ) (S : RawSubdivision R)
    (O : Order S.mesh) : Prop :=
  ∀ t, S.parent t ≠ I.subdivision.parent I.cell →
    ∃ i, I.subdivision.parent i = S.parent t ∧
      Chain (orderedReferenceBasis I.subdivision.mesh I.order i) m
        (orderedReferenceBasis S.mesh O t)

def Follows (I : Grid.InitialReservoir R) (m : ℕ) (S : RawSubdivision R) : Prop :=
  ∃ O : Order S.mesh, OrderedFollows I m S O

theorem follows_start (I : Grid.InitialReservoir R) :
    OrderedFollows I 0 I.subdivision I.order :=
  fun t _ => ⟨t,rfl,Chain.root⟩

/-- The inverse of the enumerating equivalence gives both the old
physical parent and the admissible label of this fine ordered basis. -/
theorem follows_fine (X : ReservoirState I m)
    (hX : OrderedFollows I m X.subdivision X.order) (g : ℕ) (hg : 0 < g) :
    OrderedFollows I (m+g) (fineRaw X g) (X.fineOrder g) := by
  intro t ht
  let Y := X.subdivision.realization
  let hN : 0 < 2^g := pow_pos (by norm_num) g
  let a := (Grid.enumeration Y.mesh X.order (2^g) hN).symm t
  let z := Grid.chainLabel Y.mesh X.order (2^g) hN a
  have he : Grid.bases Y.mesh X.order a.1 (2^g) hN z =
      orderedReferenceBasis (Grid.rawMesh Y X.order (2^g) hN)
        (Grid.inheritedOrder Y X.order (2^g) hN) t := by
    simpa only [a,z,Equiv.apply_symm_apply] using
      (Grid.inherited_orderedReferenceBasis Y X.order (2^g) hN a).symm
  obtain ⟨i,hi,hchain⟩ := hX a.1 ht
  refine ⟨i,hi,?_⟩
  change Chain _ _ (orderedReferenceBasis (Grid.rawMesh Y X.order (2^g) hN)
    (Grid.inheritedOrder Y X.order (2^g) hN) t)
  rw [← he]
  exact hchain.step g hg z

set_option maxHeartbeats 1000000 in
/-- Whole-boundary replacement preserves the basis with its order on
every exterior cell. Every inserted cell descends from the distinguished
original parent, even when the reservoir has shrunk many times. -/
theorem follows_step (hd : 0 < d) (X : ReservoirState I m)
    (hX : OrderedFollows I m X.subdivision X.order)
    (g : ℕ) (hg : 0 < g)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen (X.fine g).mesh (X.host g hg)))
    (hb : simplexBoundaryComplex
      (FixedChart.referenceBasis (X.fine g).mesh (X.host g hg)) ≤ N.complex) :
    OrderedFollows I (m+g) (X.step hd g hg N hb).subdivision (X.step hd g hg N hb).order := by
  let M := (X.fine g).realization
  let h := X.host g hg
  let O := X.fineOrder g
  intro t ht
  change (fineRaw X g).parent (FixedHost.parent M h N t) ≠ I.subdivision.parent I.cell at ht
  change ∃ i, I.subdivision.parent i = (fineRaw X g).parent (FixedHost.parent M h N t) ∧
    Chain (orderedReferenceBasis I.subdivision.mesh I.order i) (m+g)
      (orderedReferenceBasis (FixedHost.mesh M h N) (wholeBoundaryOrder M O h N) t)
  rcases FixedHost.index_cases M h N t with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · rw [FixedHost.parent_exterior] at ht
    rw [FixedHost.parent_exterior,wholeBoundaryOrder_orderedBasis_exterior]
    exact follows_fine X hX g hg a ht
  · rw [FixedHost.parent_inserted] at ht
    exact (ht (fineRaw_host_parent X g hg)).elim

end GridAncestry

open PolynomialHistory

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}
  {D : SeedGrid.Bank I K}

set_option maxHeartbeats 1800000 in
/-- Eliminate the equality of levels before reducing the projections
of advance. This keeps casts out of the dependent mesh indices. -/
theorem follows_advance {U : SeedGrid.Budget D} {i q : ℕ}
    (hi : I.support ⊆ (B : Set (E (n+1)))) (P : SeedGrid.Parameters)
    (X : SeedGrid.State U i q) (j : ℕ) (hij : i ≤ j) (hstrict : 0 < j → i < j)
    (g : ℕ) (hg : 0 < g) (u : ℕ) (he : q+g = u)
    (hX : OrderedFollows I q X.grid.subdivision X.grid.order) :
    let Y := (SeedGrid.advance hi P X j hij hstrict g hg u he).1
    OrderedFollows I u Y.grid.subdivision Y.grid.order := by
  subst u
  exact follows_step (Nat.succ_pos n) X.grid hX g hg
    (D.filling X.grid g hg j) (D.outer X.grid g hg j)

set_option maxHeartbeats 2400000 in
theorem follows_run (U : SeedGrid.Budget D)
    (hi : I.support ⊆ (B : Set (E (n+1)))) (P : SeedGrid.Parameters)
    (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0) (j : ℕ) :
    Follows I (r j) (U.raw hi P r hm hs j) := by
  refine ⟨(U.stream hi P r hm hs j).grid.order,?_⟩
  induction j with
  | zero =>
    exact follows_advance hi P (SeedGrid.State.start U) 0 le_rfl (by omega)
      (r 0) hs (r 0) (Nat.zero_add _) (follows_start I)
  | succ j ih =>
    exact follows_advance hi P (U.stream hi P r hm hs j).toState (j+1)
      (Nat.le_succ j) (by omega) (r (j+1)-r j)
      (Nat.sub_pos_of_lt (hm (Nat.lt_succ_self j))) (r (j+1))
      (Nat.add_sub_of_le (hm (Nat.lt_succ_self j)).le) ih

end RitzPk.Completion.Public.QualitativeFlow
