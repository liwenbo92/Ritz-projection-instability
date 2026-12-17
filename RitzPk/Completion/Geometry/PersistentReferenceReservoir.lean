import RitzPk.Completion.Geometry.PersistentReferenceInterior
import RitzPk.Completion.Geometry.PersistentReplacementOrder
import RitzPk.Completion.Geometry.SuppliedNormalizedGeometry

/-!
# A constructed persistent reservoir step

The state records an actual current raw subdivision and an actual
reservoir cell whose ordered basis is a precise dyadic homothety of the
one initial interior basis. A step globally refines by its chosen dyadic
gap, inserts a legal whole-boundary filling in the actual sibling, and
retains the actual corner. Its order, raw ancestry, nested full spaces,
fixed compact support, and reservoir basis invariant are constructed.

The reference filling is an ordinary finite geometric input to this
local operation. Producing its instability certificate is a separate
H10 task; this module does not claim an unconditional infinite family.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement RitzMain.Analysis.ScaleSelection
open Set MeasureTheory
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}

namespace Grid.InitialReservoir

def basis (I : Grid.InitialReservoir R) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  orderedReferenceBasis I.subdivision.mesh I.order I.cell

def origin (I : Grid.InitialReservoir R) : E d := I.basis 0

end Grid.InitialReservoir

/-- Every geometric field will be produced by `start` and `step`. The
fixed original parent identity prevents silently changing charts while
the physical reservoir shrinks. -/
structure ReservoirState (I : Grid.InitialReservoir R) (level : ℕ) where
  subdivision : PersistentFixed.RawSubdivision R
  order : Order subdivision.mesh
  reservoir : Fin subdivision.mesh.n
  parent_eq : subdivision.parent reservoir = I.subdivision.parent I.cell
  basis_eq : ∀ a : Fin (d+1),
    orderedReferenceBasis subdivision.mesh order reservoir a =
      I.origin + dyadic level • (I.basis a-I.origin)
  support_subset : (subdivision.mesh.T reservoir).cell ⊆ I.support

namespace ReservoirState
variable {I : Grid.InitialReservoir R} {level : ℕ}

def start (I : Grid.InitialReservoir R) : ReservoirState I 0 where
  subdivision := I.subdivision
  order := I.order
  reservoir := I.cell
  parent_eq := rfl
  basis_eq a := by simp only [Grid.InitialReservoir.origin, dyadic, pow_zero, one_smul]; abel
  support_subset := Subset.rfl

def fine (S : ReservoirState I level) (q : ℕ) :
    PersistentFixed.RawSubdivision S.subdivision.realization :=
  Grid.rawFixedSubdivision S.subdivision.realization S.order (2^q) (pow_pos (by norm_num) q)

def fineOrder (S : ReservoirState I level) (q : ℕ) : Order (S.fine q).mesh :=
  Grid.inheritedOrder S.subdivision.realization S.order (2^q) (pow_pos (by norm_num) q)

theorem pow_two_ge_two (q : ℕ) (hq : 0 < q) : 2 ≤ 2^q := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hp : 0 < 2^m := pow_pos (by norm_num) m
  rw [pow_succ]
  omega

def corner (S : ReservoirState I level) (q : ℕ) : Fin (S.fine q).mesh.n :=
  Grid.reservoirIndex S.subdivision.realization S.order (2^q)
    (pow_pos (by norm_num) q) S.reservoir

def host (S : ReservoirState I level) (q : ℕ) (hq : 0 < q) : Fin (S.fine q).mesh.n :=
  Grid.siblingIndex S.subdivision.realization S.order (2^q)
    (pow_two_ge_two q hq) S.reservoir

theorem corner_ne_host (hd : 0 < d) (S : ReservoirState I level)
    (q : ℕ) (hq : 0 < q) : S.corner q ≠ S.host q hq :=
  Grid.reservoirIndex_ne_siblingIndex hd S.subdivision.realization S.order
    (2^q) (pow_two_ge_two q hq) S.reservoir

@[simp] theorem corner_parent (S : ReservoirState I level) (q : ℕ) :
    (S.fine q).parent (S.corner q) = S.reservoir :=
  Grid.labelIndex_parent _ _ _ _ _ _

@[simp] theorem host_parent (S : ReservoirState I level) (q : ℕ) (hq : 0 < q) :
    (S.fine q).parent (S.host q hq) = S.reservoir :=
  Grid.labelIndex_parent _ _ _ _ _ _

theorem corner_subset (S : ReservoirState I level) (q : ℕ) :
    ((S.fine q).mesh.T (S.corner q)).cell ⊆ (S.subdivision.mesh.T S.reservoir).cell := by
  simpa only [corner_parent] using! (S.fine q).physical_subset (S.corner q)

theorem host_subset (S : ReservoirState I level) (q : ℕ) (hq : 0 < q) :
    ((S.fine q).mesh.T (S.host q hq)).cell ⊆ (S.subdivision.mesh.T S.reservoir).cell := by
  simpa only [host_parent] using! (S.fine q).physical_subset (S.host q hq)

theorem host_inside_support (S : ReservoirState I level) (q : ℕ) (hq : 0 < q) :
    ((S.fine q).mesh.T (S.host q hq)).cell ⊆ I.support :=
  (S.host_subset q hq).trans S.support_subset

theorem host_inside_domain (S : ReservoirState I level) (q : ℕ) (hq : 0 < q) :
    ((S.fine q).mesh.T (S.host q hq)).cell ⊆ (D : Set (E d)) :=
  (S.host_inside_support q hq).trans I.support_inside

theorem origin_eq (S : ReservoirState I level) :
    orderedReferenceBasis S.subdivision.mesh S.order S.reservoir 0 = I.origin := by
  rw [S.basis_eq]
  simp only [Grid.InitialReservoir.origin, sub_self, smul_zero, add_zero]

/-- The reservoir accumulates only its exact scalar. -/
theorem corner_basis (S : ReservoirState I level) (q : ℕ) (a : Fin (d+1)) :
    orderedReferenceBasis (S.fine q).mesh (S.fineOrder q) (S.corner q) a =
      I.origin + dyadic (level+q) • (I.basis a-I.origin) := by
  change orderedReferenceBasis _ _
    (Grid.labelIndex S.subdivision.realization S.order (2^q) _ S.reservoir
      (cornerLabel (2^q) _)) a = _
  erw [Grid.labelIndex_basis, Grid.bases, corner_basis_apply, S.origin_eq, S.basis_eq]
  simp only [add_sub_cancel_left, smul_smul]
  have hscale : (((2^q : ℕ) : ℝ)⁻¹)*dyadic level = dyadic (level+q) := by
    simp only [dyadic, Nat.cast_pow, Nat.cast_ofNat, inv_pow, pow_add, one_div]
    ring
  rw [hscale]

/-- The fresh actual host is the declared fixed-basis similarity. This
identity provides the literal reference normalization needed by H10. -/
theorem host_basis (S : ReservoirState I level) (q : ℕ) (hq : 0 < q)
    (a : Fin (d+1)) :
    orderedReferenceBasis (S.fine q).mesh (S.fineOrder q) (S.host q hq) a =
      I.origin + dyadic (level+q) • (I.basis (Fin.last d)-I.origin) +
        dyadic (level+q) • (I.basis a-I.origin) := by
  change orderedReferenceBasis _ _
    (Grid.labelIndex S.subdivision.realization S.order (2^q) _ S.reservoir
      (siblingLabel (2^q) (pow_two_ge_two q hq))) a = _
  erw [Grid.labelIndex_basis, Grid.bases, sibling_basis_apply, S.origin_eq,
    S.basis_eq, S.basis_eq]
  simp only [add_sub_cancel_left, smul_smul]
  have hscale : (((2^q : ℕ) : ℝ)⁻¹)*dyadic level = dyadic (level+q) := by
    simp only [dyadic, Nat.cast_pow, Nat.cast_ofNat, inv_pow, pow_add, one_div]
    ring
  rw [hscale]

section Replacement
variable (hd : 0 < d) (S : ReservoirState I level) (q : ℕ) (hq : 0 < q)
  (P : BoundaryFittedMesh (FixedHost.referenceOpen (S.fine q).mesh (S.host q hq)))
  (hboundary : simplexBoundaryComplex
    (FixedChart.referenceBasis (S.fine q).mesh (S.host q hq)) ≤ P.complex)

def inserted : PersistentFixed.RawSubdivision (S.fine q).realization :=
  replacementRawSubdivision (S.fine q).realization (S.host q hq) P hboundary

def nextReservoir : Fin (S.inserted q hq P hboundary).mesh.n :=
  FixedHost.exteriorIndex (S.fine q).realization (S.host q hq) P (S.corner q)
    (S.corner_ne_host hd q hq)

@[simp] theorem nextReservoir_cell :
    ((S.inserted q hq P hboundary).mesh.T
      (S.nextReservoir hd q hq P hboundary)) = (S.fine q).mesh.T (S.corner q) :=
  FixedHost.exterior_cell _ _ _ _ _

/-- The complete next state, including its physical reservoir and exact
dyadic ordered basis, is produced from the actual current filling. -/
def step : ReservoirState I (level+q) where
  subdivision := S.subdivision.trans ((S.fine q).trans (S.inserted q hq P hboundary))
  order := wholeBoundaryOrder (S.fine q).realization (S.fineOrder q) (S.host q hq) P
  reservoir := S.nextReservoir hd q hq P hboundary
  parent_eq := by
    change S.subdivision.parent ((S.fine q).parent
      ((S.inserted q hq P hboundary).parent
        (S.nextReservoir hd q hq P hboundary))) = _
    rw [show (S.inserted q hq P hboundary).parent
        (S.nextReservoir hd q hq P hboundary) = S.corner q from
      FixedHost.parent_exterior _ _ _ _ _, S.corner_parent]
    exact S.parent_eq
  basis_eq a := by
    change orderedReferenceBasis (FixedHost.mesh (S.fine q).realization (S.host q hq) P)
      (wholeBoundaryOrder (S.fine q).realization (S.fineOrder q) (S.host q hq) P)
      (FixedHost.exteriorIndex _ _ _ _ (S.corner_ne_host hd q hq)) a = _
    rw [wholeBoundaryOrder_orderedBasis_exterior]
    exact S.corner_basis q a
  support_subset := by
    erw [S.nextReservoir_cell hd q hq P hboundary]
    exact (S.corner_subset q).trans S.support_subset

/-- Full degree-l spaces on the preceding and final meshes are nested
by the actual two geometric subdivisions. -/
def stepSubdivision (l : ℕ) :
    MappedSubdivision (fun _ => l) S.subdivision.mesh.T
      (fun _ => l) (S.step hd q hq P hboundary).subdivision.mesh.T :=
  ((S.fine q).fixedRefinement.subdivision l).trans
    ((S.inserted q hq P hboundary).fixedRefinement.subdivision l)

theorem step_reservoir_subset :
    ((S.step hd q hq P hboundary).subdivision.mesh.T
      (S.step hd q hq P hboundary).reservoir).cell ⊆
      (S.subdivision.mesh.T S.reservoir).cell := by
  change ((S.inserted q hq P hboundary).mesh.T
    (S.nextReservoir hd q hq P hboundary)).cell ⊆ _
  rw [S.nextReservoir_cell hd q hq P hboundary]
  exact S.corner_subset q

/-- The whole retained reservoir misses the interior of the freshly
replaced host. Later host cells are contained in this reservoir. -/
theorem step_reservoir_disjoint_host :
    Disjoint
      ((S.step hd q hq P hboundary).subdivision.mesh.T
        (S.step hd q hq P hboundary).reservoir).cell
      (interior ((S.fine q).mesh.T (S.host q hq)).cell) := by
  change Disjoint ((S.inserted q hq P hboundary).mesh.T
    (S.nextReservoir hd q hq P hboundary)).cell _
  rw [S.nextReservoir_cell hd q hq P hboundary]
  exact SuppliedNormalized.original_exterior_disjoint_interior
    (S.fine q).realization (S.host q hq) (S.corner q) (S.corner_ne_host hd q hq)

end Replacement
end ReservoirState
end RitzPk.Completion.Geometry.PersistentReference
