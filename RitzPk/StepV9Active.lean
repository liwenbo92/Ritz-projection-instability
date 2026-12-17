import RitzPk.FitV8Frame
import RitzPk.Completion.Geometry.PersistentReferenceReservoir

/-! A local step in the reference mesh with two independent dyadic jumps.
Only the active parent may use nonstandard children. No inserted packet,
future reference mesh, rate schedule or birth invariant is an input. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {m : ℕ}

open RitzPk.FitV8.Step (site Subdivision hull full)
def position (d m : ℕ) (t : Bool) : Fin d → ℝ := site m (if t then 2 else 0) 0

theorem position_zero : position d 0 false = 0 := by
  ext i
  simp [position,FitV8.Step.site,dyadic]

/-- This center is a reference translation, fixed before choosing the
schedule. The image of the zeroth vertex is the absolute grid origin. -/
def shiftAt (I : Grid.InitialReservoir R) (m : ℕ) (t : Bool) : E d :=
  macroReferenceMap I.basis (position d m t) - dyadic m • I.basis 0

theorem shift_zero (I : Grid.InitialReservoir R) : shiftAt I 0 false = 0 := by
  have hz : macroReferenceMap I.basis 0 = I.basis 0 := by
    simpa only [chainVertex_zero] using macroReferenceMap_chainVertex I.basis 0
  rw [shiftAt,position_zero,hz,dyadic,pow_zero,one_smul,sub_self]

structure Active (I : Grid.InitialReservoir R) (m : ℕ) where
  subdivision : RawSubdivision R
  order : PersistentReference.Order subdivision.mesh
  active : Fin subdivision.mesh.n
  parent_eq : subdivision.parent active = I.subdivision.parent I.cell
  offset : E d
  basis_eq : ∀ i : Fin (d+1), orderedReferenceBasis subdivision.mesh order active i =
    offset + dyadic m • I.basis i
  aligned : offset = shiftAt I m false
  inside : (subdivision.mesh.T active).cell ⊆ I.support

def Active.start (I : Grid.InitialReservoir R) : Active I 0 where
  subdivision := I.subdivision
  order := I.order
  active := I.cell
  parent_eq := rfl
  offset := 0
  basis_eq := by intro i; simp only [dyadic,pow_zero,one_smul,zero_add]; rfl
  aligned := (shift_zero I).symm
  inside := Subset.rfl

structure Jump (X : Active I m) (a b : ℕ) (lo up κ : ℝ) where
  grid : RawSubdivision X.subdivision.realization
  order : PersistentReference.Order grid.mesh
  kept : Fin grid.mesh.n
  host : Fin grid.mesh.n
  kept_parent : grid.parent kept = X.active
  host_parent : grid.parent host = X.active
  different : kept ≠ host
  offset : E d
  basis_eq : ∀ i : Fin (d+1), orderedReferenceBasis grid.mesh order kept i =
    offset + dyadic (m+a) • I.basis i
  shift : E d
  kept_aligned : offset = shiftAt I (m+a) false
  host_aligned : shift = shiftAt I (m+a) true
  host_eq : (grid.mesh.T host).refCell =
    (fun x => shift + dyadic (m+a) • x) '' affineBasisHull I.basis
  realized : ∃ (K : Transition.Mesh d) (M : ℝ), 0 < M ∧ Subdivision a b M K ∧
    ∀ S : Set (E d), (∃ j, grid.parent j = X.active ∧ (grid.mesh.T j).refCell = S) ↔
      ∃ s ∈ full K, macroReferenceMap
        (orderedReferenceBasis X.subdivision.mesh X.order X.active) '' hull s = S
  local_bounds : ∀ t, grid.parent t = X.active →
    lo * (dyadic m * dyadic b) ≤ diam (grid.mesh.T t).refCell ∧
    diam (grid.mesh.T t).refCell ≤ up * dyadic (m+a) ∧
    0 < physicalInradius (grid.mesh.T t).refCell ∧
    diam (grid.mesh.T t).refCell / physicalInradius (grid.mesh.T t).refCell ≤ κ
  exterior : ∀ t, grid.parent t ≠ X.active →
    ∃ (v : Fin d → Fin (2^b)) (σ : Equiv.Perm (Fin d)),
      orderedReferenceBasis grid.mesh order t =
        macroGridCellBasis
          (orderedReferenceBasis X.subdivision.mesh X.order (grid.parent t))
          (2^b) (pow_pos (by norm_num) b) v σ

structure LocalGrids (I : Grid.InitialReservoir R) where
  (lo up κ : ℝ)
  lo_pos : 0 < lo
  up_pos : 0 < up
  κ_pos : 0 < κ
  gap : ℕ
  gap_pos : 0 < gap
  jump : ∀ {m : ℕ} (X : Active I m) (a b : ℕ), gap ≤ a → a ≤ b →
    Nonempty (Jump X a b lo up κ)

end RitzPk.Completion.Public.PolynomialHistory.Centered
