import RitzPk.Completion.Geometry.PersistentReferenceSiblings
import RitzPk.Completion.Geometry.PersistentReferenceBounds

/-!
# An actual initial reservoir compactly inside the original domain

Choose one reference interior point of an original simplex. At a fixed
sufficiently fine ordered-grid resolution, every containing child has
its entire closed reference carrier in that original interior. The
actual original chart then sends it into the given open domain. This
single preliminary refinement precedes degree, grading and all later
instability depths. It supplies a compact physical support reservoir.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference.Grid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The whole closed child is in an original reference interior; merely
choosing a child with a nonempty interior intersection would be weaker. -/
theorem exists_reservoir_at_parent (hd : 0 < d)
    (R : FixedRealization D) (O : Order R.mesh) (parent : Fin R.mesh.n) :
    ∃ (N : ℕ) (hN : 0 < N) (i : Fin (rawMesh R O N hN).n),
      rawParent R O N hN i = parent ∧
      ((rawMesh R O N hN).T i).refCell ⊆
        interior (R.mesh.T (rawParent R O N hN i)).refCell ∧
      ((rawMesh R O N hN).T i).cell ⊆ (D : Set (E d)) := by
  classical
  have hne : (interior (R.mesh.T parent).refCell).Nonempty := by
    rw [← orderedReferenceBasis_hull R.mesh O parent]
    exact affineBasisHull_interior_nonempty (orderedReferenceBasis R.mesh O parent)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨a,b,κ,ha,hb,hκ,hsize⟩ := reference_bounds hd R.mesh O
  obtain ⟨N,hNgt⟩ := exists_nat_gt (max (b/r) 0)
  have hNreal : (0 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hNgt
  have hN : 0 < N := by exact_mod_cast hNreal
  have hsmall : b*(N : ℝ)⁻¹ < r := by
    have hquot : b/r < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNgt
    have hprod : b < (N : ℝ)*r := (div_lt_iff₀ hr).mp hquot
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hNreal).mpr (by simpa only [mul_comm] using hprod)
  have hxcover : x ∈ ⋃ s : simplicialTopCells (referenceMesh R.mesh O parent N hN).complex,
      simplicialTopCellHull (referenceMesh R.mesh O parent N hN).complex s := by
    rw [referenceCover]
    exact interior_subset hx
  obtain ⟨s,hxs⟩ := mem_iUnion.mp hxcover
  let index : Index R.mesh O N hN := ⟨parent,s⟩
  have hin : carrier R.mesh O N hN index ⊆ interior (R.mesh.T parent).refCell := by
    intro y hy
    apply hball
    have hdist : dist y x ≤ diam (carrier R.mesh O N hN index) :=
      dist_le_diam_of_mem (carrier_compact R.mesh O N hN index).isBounded hy hxs
    exact (hdist.trans (hsize N hN index).2.2.1).trans_lt hsmall
  refine ⟨N,hN,enumeration R.mesh O N hN index,?_,?_,?_⟩
  · simp only [rawParent,Equiv.symm_apply_apply,index]
  · simpa only [rawMesh, rawParent, cell, Host.restrictCell,
      Equiv.symm_apply_apply, index] using hin
  · change (cell R.mesh O N hN
      ((enumeration R.mesh O N hN).symm (enumeration R.mesh O N hN index))).cell ⊆ _
    rw [Equiv.symm_apply_apply]
    rintro y ⟨z,hz,rfl⟩
    exact R.mesh.interiorsFit parent
      (FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted parent (hin hz))

theorem exists_initial_interior_reservoir (hd : 0 < d)
    (R : FixedRealization D) (O : Order R.mesh) :
    ∃ (N : ℕ) (hN : 0 < N) (i : Fin (rawMesh R O N hN).n),
      ((rawMesh R O N hN).T i).refCell ⊆
        interior (R.mesh.T (rawParent R O N hN i)).refCell ∧
      ((rawMesh R O N hN).T i).cell ⊆ (D : Set (E d)) := by
  obtain ⟨N,hN,i,_,href,hphys⟩ := exists_reservoir_at_parent hd R O ⟨0,R.mesh.nPos⟩
  exact ⟨N,hN,i,href,hphys⟩

/-- This is the actual produced initial geometry, with no seed, source,
approximation or asymptotic bound supplied as a field. -/
structure InitialReservoir (R : FixedRealization D) where
  subdivision : PersistentFixed.RawSubdivision R
  order : Order subdivision.mesh
  cell : Fin subdivision.mesh.n
  reference_inside : (subdivision.mesh.T cell).refCell ⊆
    interior (R.mesh.T (subdivision.parent cell)).refCell
  physical_inside : (subdivision.mesh.T cell).cell ⊆ (D : Set (E d))

/-- The chosen parent survives the preliminary whole-mesh refinement. -/
theorem initialReservoir_at (hd : 0 < d) (R : FixedRealization D) (p : Fin R.mesh.n) :
    ∃ I : InitialReservoir R, I.subdivision.parent I.cell = p := by
  let O := initialOrder R.mesh
  obtain ⟨N,hN,i,he,href,hphys⟩ := exists_reservoir_at_parent hd R O p
  exact ⟨⟨rawFixedSubdivision R O N hN,inheritedOrder R O N hN,i,href,hphys⟩,he⟩

def initialReservoir (hd : 0 < d) (R : FixedRealization D) : InitialReservoir R :=
  Classical.choice (by
    let O := initialOrder R.mesh
    obtain ⟨N,hN,i,href,hphys⟩ := exists_initial_interior_reservoir hd R O
    exact ⟨⟨rawFixedSubdivision R O N hN,inheritedOrder R O N hN,i,href,hphys⟩⟩)

namespace InitialReservoir

def support {R : FixedRealization D} (I : InitialReservoir R) : Set (E d) :=
  (I.subdivision.mesh.T I.cell).cell

theorem support_compact {R : FixedRealization D} (I : InitialReservoir R) :
    IsCompact I.support := (I.subdivision.mesh.T I.cell).compactCell

theorem support_inside {R : FixedRealization D} (I : InitialReservoir R) :
    I.support ⊆ (D : Set (E d)) := I.physical_inside

end InitialReservoir
end RitzPk.Completion.Geometry.PersistentReference.Grid
