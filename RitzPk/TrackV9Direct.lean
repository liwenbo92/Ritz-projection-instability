import RitzPk.TrackV9Order
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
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

open RitzPk.FitV9.Tube.Fold
open RitzPk.FitV8.Step (p)
open Filter
open scoped Topology

structure Roots (I : Grid.InitialReservoir R) where
  order : Order R.mesh
  offset : ℕ
  chain : ∀ i, Chain (orderedReferenceBasis R.mesh order (I.subdivision.parent i)) offset
    (orderedReferenceBasis I.subdivision.mesh I.order i)

def Exterior (Z : Roots I) (r : ℕ → ℕ) (raw : ℕ → RawSubdivision R) :=
  ∀ j, ∃ P : Order (raw j).mesh, ∀ t, (raw j).parent t ≠ I.subdivision.parent I.cell →
    State.Direct Z.order (Z.offset + r j) (raw j) P t

variable {m r : ℕ → ℕ} {raw : ℕ → RawSubdivision R}

theorem Recorded.exterior (h : Recorded I k m r raw) (Z : Roots I) : Exterior Z r raw := by
  intro j
  obtain ⟨P,hP⟩ := h.inherited j
  refine ⟨P,fun t ht => State.direct_of_chain Z.order ?_⟩
  obtain ⟨i,hi,hc⟩ := hP t ht
  rw [← hi]
  exact (Z.chain i).append hc

def Physical (I : Grid.InitialReservoir R) (k : ℕ) (m r : ℕ → ℕ) (raw : ℕ → RawSubdivision R) : Prop :=
    ∃ (S : EnclosedSeed (n+1) k) (hk : 0 < k) (K : S.CanonicalInputs hk)
      (D : Bank I K) (G : LocalGrids I) (X : ∀ j, Active I (m j)),
      (∀ j, (X j).subdivision = raw j) ∧
      Placed D G 0 0 (r 0) (Active.start I) (X 0) ∧
      (∀ j, Placed D G (j+1) (r j) (r (j+1)) (X j) (X (j+1))) ∧
      (∀ i j, i < j → Disjoint (hostAt D.chart (m i)) (hostAt D.chart (m j))) ∧
      (∀ z : ℕ → E (n+1), (∀ j, z j ∈ hostAt D.chart (m j)) →
        Tendsto z atTop (𝓝 (chart D.chart p)))

theorem Recorded.full (h : Recorded I k m r raw) (Z : Roots I) :
    Physical I k m r raw ∧ Exterior Z r raw := ⟨h.physical,h.exterior Z⟩

end RitzPk.Completion.Public.PolynomialHistory.Centered
