import RitzPk.StepV9Lineage

/-! The actual first mesh has an extra set of fresh cells, namely
the entire exterior. Thereafter freshness is local to the old active cell.
-/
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
variable {D : Bank I K} {G : LocalGrids I} {U : Prices D G}
  {i j m r a b : ℕ}

structure Stage (U : Prices D G) (hi : I.support ⊆ (B : Set (E (n+1))))
    (P : Parameters) (j m r : ℕ) extends Cursor U j m r where
  patch : RetainedPatch (U.rates.bounds.calibration I hi P) j m
    site.subdivision.mesh site.subdivision.mesh (Equiv.refl _)
  center_eq : patch.center = centerAt D m
  fresh : Set (Fin site.subdivision.mesh.n)
  initial : j = 0 → ∀ t, t ∈ fresh
  inserted : range patch.embed ⊆ fresh
  wrapper : ∀ t, t ∈ fresh → t ∉ range patch.embed →
    U.rates.creation * dyadic r ≤ diam (site.subdivision.mesh.T t).cell
  clear : ∀ t ∈ range patch.embed, Disjoint (site.subdivision.mesh.T t).cell
    (site.subdivision.mesh.T site.active).cell

structure Edge {hi : I.support ⊆ (B : Set (E (n+1)))} {P : Parameters} {m' r' : ℕ}
    (Y : Cursor U i m r) (Z : Stage U hi P j m' r') where
  history : ∃ a b, m+a = m' ∧ r+b = r' ∧ G.gap ≤ a ∧ a ≤ b ∧
    ∃ J : Jump Y.site a b G.lo G.up G.κ, HEq Z.site (J.result D j)
  step : Between k Y.site.subdivision.mesh Z.site.subdivision.mesh
  keep : ∀ t, t ∉ Z.fresh → stamp (Y.lineage (step.parent t)) = stamp (Z.lineage t)
  nested : (Z.site.subdivision.mesh.T Z.site.active).cell ⊆
    (Y.site.subdivision.mesh.T Y.site.active).cell
  localize : 0 < j → ∀ t, t ∈ Z.fresh →
    (Z.site.subdivision.mesh.T t).cell ⊆ (Y.site.subdivision.mesh.T Y.site.active).cell

set_option maxHeartbeats 1800000 in
theorem advance (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters)
    (Y : Cursor U i m r) (j : ℕ) (hij : i ≤ j)
    (hstart : j = 0 → ∀ t, U.l ≤ (stamp (Y.lineage t)).2)
    (a b : ℕ) (ha : G.gap ≤ a) (hab : a ≤ b)
    (m' r' : ℕ) (hm : m+a = m') (hr : r+b = r') :
    ∃ Z : Stage U hi P j m' r', Nonempty (Edge Y Z) := by
  subst m'
  subst r'
  obtain ⟨J⟩ := G.jump Y.site a b ha hab
  choose L hL hz hkeep using Y.child J j hij hab
  let X : Cursor U j (m+a) (r+b) :=
    ⟨J.result D j,L,Nat.add_le_add Y.before hab,hL,hz⟩
  let F : Set (Fin (J.output D j).n) := {t | j = 0 ∨ J.parent D j t = Y.site.active}
  have hw (t : Fin (J.output D j).n) (ht : t ∈ F) (he : t ∉ range (J.embedded D j)) :
      U.rates.creation * dyadic (r+b) ≤ diam ((J.output D j).T t).cell := by
    by_cases hp : J.parent D j t = Y.site.active
    · exact Y.allocation_lower J j hab t hp he
    · apply X.base_floor t
      change U.l ≤ (stamp (L t)).2
      rw [← hkeep t hp]
      exact hstart (Or.resolve_right ht hp) _
  let Z : Stage U hi P j (m+a) (r+b) := {
    toCursor := X
    patch := J.patch D j U.rates hi P
    center_eq := J.location_eq D
    fresh := F
    initial := fun he _ => Or.inl he
    inserted := fun _ h => Or.inr (J.born_parent D j (J.embedded_born D j h))
    wrapper := hw
    clear := fun _ h => J.packet_disjoint D j h }
  refine ⟨Z,⟨⟨⟨a,b,rfl,rfl,ha,hab,J,HEq.rfl⟩,J.step D j,?_,?_,?_⟩⟩⟩
  · intro t ht
    exact hkeep t (fun h => ht (Or.inr h))
  · change ((J.output D j).T (J.nextIndex D j)).cell ⊆ _
    rw [J.next_cell]
    exact J.kept_in
  · intro hj t ht
    have hp : J.parent D j t = Y.site.active := Or.resolve_left ht hj.ne'
    have h := J.subset D j t
    rw [hp] at h
    exact h

end RitzPk.Completion.Public.PolynomialHistory.Centered
