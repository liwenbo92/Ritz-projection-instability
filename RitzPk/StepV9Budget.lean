import RitzPk.StepV9Output
import RitzPk.Completion.Public.PersistentGridLedger
import RitzPk.Completion.Public.TwinBudget

/-! Use the boundary clock for the age of every exterior descendant.
The reference birth cap in those units can grow, in proportion to the
exact coarse-to-fine ratio. The lower global bound comes from the real
creation and inherited-cell clauses of Ledger. -/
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

/-- Maximum allowed birth stamp, in dyadic boundary units. -/
def cap (u : ℝ) (m r : ℕ) := u * dyadic m / dyadic r

theorem cap_mono {u : ℝ} (hu : 0 < u) {a b : ℕ} (hab : a ≤ b) (m r : ℕ) :
    cap u m r ≤ cap u (m+a) (r+b) := by
  unfold cap
  rw [div_le_div_iff₀ (dyadic_pos r) (dyadic_pos (r+b))]
  have hadd (s t : ℕ) : dyadic (s+t) = dyadic s * dyadic t := by
    unfold dyadic
    rw [pow_add]
  rw [hadd r b,hadd m a]
  calc
    _ ≤ u * dyadic m * (dyadic r * dyadic a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (dyadic_le_of_le hab) (dyadic_pos _).le)
        (mul_pos hu (dyadic_pos _)).le
    _ = _ := by ring

variable {D : Bank I K} {G : LocalGrids I}

structure Prices (D : Bank I K) (G : LocalGrids I) where
  (l u κ c : ℝ)
  l_pos : 0 < l
  u_pos : 0 < u
  κ_pos : 0 < κ
  c_pos : 0 < c
  initial : ∀ t, l ≤ diam (I.subdivision.mesh.T t).refCell ∧
    diam (I.subdivision.mesh.T t).refCell ≤ u ∧
    0 < physicalInradius (I.subdivision.mesh.T t).refCell ∧
    diam (I.subdivision.mesh.T t).refCell / physicalInradius (I.subdivision.mesh.T t).refCell ≤ κ
  low : l ≤ G.lo
  high : G.up ≤ u
  shape : max G.κ (D.chart.C^2 * D.κ) ≤ κ
  rates : Rates D
  root_cost : rates.creation ≤ c * l
  interface_cost : rates.creation ≤ l / FixedChart.commonChartBound R
  compare : ∀ {j m r : ℕ} (X : Active I m)
    (L : MeshLineage X.subdivision.realization X.order r),
    MeshBirthInvariant L j 0 (cap u m r) 1 κ → ∀ t,
      rates.descendant * diam (X.subdivision.mesh.T t).cell ≤ dyadic r * (c * (stamp (L t)).2) ∧
      dyadic r * (c * (stamp (L t)).2) ≤ diam (X.subdivision.mesh.T t).cell

theorem prices_exist (D : Bank I K) (G : LocalGrids I) : Nonempty (Prices D G) := by
  obtain ⟨l,u,κ,hl,hu,hκ,hinit⟩ := exists_initial_reference_bounds
    (by omega : 0 < n+1) I.subdivision.realization
  let l' := min l G.lo
  let κ' := max κ (max G.κ (D.chart.C^2 * D.κ))
  have hl' : 0 < l' := lt_min hl G.lo_pos
  have hκ' : 0 < κ' := hκ.trans_le (le_max_left _ _)
  obtain ⟨d,c,hd,hc,hsize⟩ := lineage_sizes (by omega : 0 < n+1) R κ' hκ'
  let s := AffineInsertionScale.minConstant (D.η*K.minimum) K.ratio K.intercept
  have hs : 0 < s := AffineInsertionScale.minConstant_pos _ (mul_pos D.η_pos K.minimum_pos)
    K.ratio_pos
  let L := FixedChart.commonChartBound R
  have hL : 0 < L := FixedChart.commonChartBound_pos R
  let Z : Rates D := {
    creation := min (min s D.w) (min (c*l') (l'/L))
    descendant := d
    creation_pos := lt_min (lt_min hs D.w_pos)
      (lt_min (mul_pos hc hl') (div_pos hl' hL))
    descendant_pos := hd
    seed := (min_le_left _ _).trans (min_le_left _ _)
    collar := (min_le_left _ _).trans (min_le_right _ _) }
  refine ⟨{
    l := l', u := max u G.up, κ := κ', c := c
    l_pos := hl', u_pos := hu.trans_le (le_max_left _ _), κ_pos := hκ', c_pos := hc
    initial := ?_, low := min_le_right _ _, high := le_max_right _ _
    shape := le_max_right _ _, rates := Z
    root_cost := (min_le_right _ _).trans (min_le_left _ _)
    interface_cost := (min_le_right _ _).trans (min_le_right _ _)
    compare := ?_ }⟩
  · intro t
    obtain ⟨h1,h2,h3,h4⟩ := hinit t
    exact ⟨(min_le_left _ _).trans h1,h2.trans (le_max_left _ _),h3,h4.trans (le_max_left _ _)⟩
  · intro j m r X Y hY
    exact hsize X.subdivision X.order Y hY

/-- A protected cell may be anywhere in the original reservoir. Its
original parent index is retained separately to prove whole-map affinity. -/
def Protected {m : ℕ} (X : Active I m) (t : Fin X.subdivision.mesh.n) : Prop :=
  (X.subdivision.mesh.T t).cell ⊆ I.support ∧
  X.subdivision.parent t = I.subdivision.parent I.cell

structure Cursor (U : Prices D G) (j m r : ℕ) where
  site : Active I m
  lineage : MeshLineage site.subdivision.realization site.order r
  before : m ≤ r
  invariant : MeshBirthInvariant lineage j 0 (cap U.u m r) 1 U.κ
  zone : ∀ t, Protected site t ∨
    (U.l ≤ (stamp (lineage t)).2 ∧ (stamp (lineage t)).2 ≤ U.u)

variable {U : Prices D G} {j m r : ℕ}

namespace Cursor
def start (U : Prices D G) : Cursor U 0 0 0 where
  site := Active.start I
  lineage := initialLineage I.subdivision.realization I.order
  before := le_rfl
  invariant := by
    intro t
    apply BirthInvariant.root
    · simpa only [orderedReferenceBasis_hull] using! (U.initial t).2.2.1
    · simpa only [orderedReferenceBasis_hull] using! (U.initial t).2.2.2
    · simp only [zero_mul]
      exact diam_nonneg
    · simpa only [cap,dyadic,pow_zero,mul_one,div_one,orderedReferenceBasis_hull]
        using! (U.initial t).2.1
  zone := by
    intro t
    right
    simpa only [initialLineage, CellLineage.root, stamp, dyadic,pow_zero,div_one,
      orderedReferenceBasis_hull] using! And.intro (U.initial t).1 (U.initial t).2.1

theorem start_floor (U : Prices D G) (t : Fin (Cursor.start U).site.subdivision.mesh.n) :
    U.l ≤ (stamp ((Cursor.start U).lineage t)).2 := by
  change U.l ≤ diam (affineBasisHull (orderedReferenceBasis I.subdivision.mesh I.order t)) / dyadic 0
  simpa only [orderedReferenceBasis_hull,dyadic,pow_zero,div_one] using (U.initial t).1

variable (Y : Cursor U j m r)

theorem compare (t : Fin Y.site.subdivision.mesh.n) :
    U.rates.descendant * diam (Y.site.subdivision.mesh.T t).cell ≤
      dyadic r * (U.c * (stamp (Y.lineage t)).2) ∧
    dyadic r * (U.c * (stamp (Y.lineage t)).2) ≤ diam (Y.site.subdivision.mesh.T t).cell :=
  U.compare Y.site Y.lineage Y.invariant t

theorem base_floor (t : Fin Y.site.subdivision.mesh.n) (h : U.l ≤ (stamp (Y.lineage t)).2) :
    U.rates.creation * dyadic r ≤ diam (Y.site.subdivision.mesh.T t).cell := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (U.root_cost.trans (mul_le_mul_of_nonneg_left h U.c_pos.le)) (dyadic_pos r).le).trans
      (Y.compare t).2

end Cursor

end RitzPk.Completion.Public.PolynomialHistory.Centered
