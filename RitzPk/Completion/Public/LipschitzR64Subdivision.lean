import RitzPk.Completion.Public.AnnularIncidence
import RitzPk.Completion.Geometry.PersistentReferenceBounds
import RitzPk.Completion.Geometry.ProxyNodal

/-!
# Reproduction at the interfaces of the ordered annuli

Work with the two literal volume grids. A separate triangulation of each
sheet, or a match between its projected vertices and a prescribed proxy
hierarchy, is unnecessary. The parent argument covers closed cells, so
it also applies when the sheet meets a simplex only in a low face.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set
open RitzPk.Completion.Geometry PersistentReference
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- All fine cells use the original reference coordinates. -/
def Restricts (M N : MappedMesh Ω) : Prop :=
  ∀ j, ∃ i, (N.T j).refCell ⊆ (M.T i).refCell ∧
    EqOn (N.T j).forward (M.T i).forward (N.T j).refCell

/-- The closed union is specified pointwise, without a chosen ownership
at the common faces. -/
def Tiled (M : MappedMesh Ω) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, ∃ i, x ∈ (M.T i).cell ∧ (M.T i).cell ⊆ U

variable {M N : MappedMesh Ω} {U : Set (E d)}

theorem cell_dense (M : MappedMesh Ω) (i : Fin M.n) :
    (M.T i).cell ⊆ closure ((M.T i).forward '' interior (M.T i).refCell) := by
  have h : closure (interior (M.T i).refCell) = (M.T i).refCell := by
    rw [← FixedChart.referenceBasis_hull]
    exact Subset.antisymm
      ((closure_mono interior_subset).trans_eq
        (affineBasisHull_isCompact (FixedChart.referenceBasis M i)).isClosed.closure_eq)
      (affineBasisHull_subset_closure_interior (FixedChart.referenceBasis M i))
  have hi := ((M.T i).forwardCont.mono h.subset).image_closure
  rw [h,FixedChart.forward_image] at hi
  exact hi

/-- Each old cell either stays inside the specified closed union or
misses its designated open part. -/
theorem Tiled.exclude (h : Tiled M (closure U)) (hf : M.FaceToFace)
    (ho : IsOpen U) (i : Fin M.n) (hi : ¬ (M.T i).cell ⊆ closure U) :
    (M.T i).cell ⊆ Uᶜ := by
  intro x hx hu
  obtain ⟨_,hv,t,ht,rfl⟩ := mem_closure_iff.mp (cell_dense M i hx) U ho hu
  obtain ⟨j,hj,hj'⟩ := h _ (subset_closure hv)
  by_cases he : i = j
  · subst j
    exact hi hj'
  exact FixedChart.referenceInterior_misses_other M hf i j he ht hj

theorem chart_subset {i : Fin M.n} {j : Fin N.n}
    (hr : (N.T j).refCell ⊆ (M.T i).refCell)
    (he : EqOn (N.T j).forward (M.T i).forward (N.T j).refCell) :
    (N.T j).cell ⊆ (M.T i).cell := by
  intro x hx
  have hv := (N.T j).mapsInverse hx
  have hm := (M.T i).mapsForward (hr hv)
  rwa [← he hv,(N.T j).rightInverse hx] at hm

theorem Restricts.parent (h : Restricts M N) (j : Fin N.n) :
    ∃ i, (N.T j).cell ⊆ (M.T i).cell := by
  obtain ⟨i,hr,he⟩ := h j
  exact ⟨i,chart_subset hr he⟩

/-- The refinement supplies children through *every* old point. The
parent assignment itself would give only the other containment. -/
theorem Restricts.fills (h : Restricts M N) (hf : M.FaceToFace) (i : Fin M.n) :
    Tiled N (M.T i).cell := by
  let S := {j : Fin N.n | (N.T j).cell ⊆ (M.T i).cell}
  let K := ⋃ j : S, (N.T j.val).cell
  have hc : IsClosed K := isClosed_iUnion_of_finite (fun j : S => (N.T j.val).compactCell.isClosed)
  have hi : (M.T i).forward '' interior (M.T i).refCell ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    have hv : (M.T i).forward x ∈ closure (Ω : Set (E d)) := by
      rw [M.cover]
      exact mem_iUnion.mpr ⟨i,(M.T i).mapsForward (interior_subset hx)⟩
    rw [N.cover] at hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    obtain ⟨k,hk⟩ := h.parent j
    have e : i = k := by
      by_contra hne
      exact FixedChart.referenceInterior_misses_other M hf i k hne hx (hk hj)
    subst k
    exact mem_iUnion.mpr ⟨⟨j,hk⟩,hj⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (closure_minimal hi hc (cell_dense M i hx))
  exact ⟨j.val,hj,j.property⟩

theorem Tiled.restrict (h : Tiled M U) (hf : M.FaceToFace) (hstep : Restricts M N) :
    Tiled N U := by
  intro x hx
  obtain ⟨i,hi,hs⟩ := h x hx
  obtain ⟨j,hj,hj'⟩ := hstep.fills hf i x hi
  exact ⟨j,hj,hj'.trans hs⟩

/-- On a tiled set where the new data are the preceding interpolant,
interpolating on the fine grid reproduces it exactly. -/
theorem Restricts.reproduce (h : Restricts M N) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (hf' : N.FaceToFace) (hc' : N.CompatibleMaps) (ht : Tiled N U)
    (f g : E d → E d) (he : EqOn g (ProxyNodal.assembled M f) U) :
    EqOn (ProxyNodal.assembled N g) (ProxyNodal.assembled M f) U := by
  intro x hx
  obtain ⟨j,hj,hs⟩ := ht x hx
  obtain ⟨i,hr,hw⟩ := h j
  refine Eq.trans ?_ (he hx)
  refine ProxyNodal.exact_on_cell N hf' hc' j g (ProxyNodal.referenceSecant M f i) ?_ hj
  intro u hu
  rw [Function.comp_apply,he (hs ((N.T j).mapsForward hu)),hw hu]
  exact ProxyNodal.assembly_on_ref M hf hc i f (hr hu)

/-- On a cell carrying only unperturbed samples, the two assembled
maps agree regardless of the data off this cell. -/
theorem plain_on_cell (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (g : E d → E d) (he : EqOn g id (M.T i).cell) :
    EqOn (ProxyNodal.assembled M g) (ProxyNodal.assembled M id) (M.T i).cell := by
  have hv : g ∘ CompatibleNodal.physicalVertex M i = id ∘ CompatibleNodal.physicalVertex M i :=
    funext fun v => he (CompatibleNodal.physicalVertex_mem M i v)
  intro x hx
  rw [ProxyNodal.assembled_on_cell M hf hc i g hx,
    ProxyNodal.assembled_on_cell M hf hc i id hx]
  unfold ProxyNodal.referenceSecant
  rw [hv]

local instance gridLabels (N : ℕ) (hn : 0 < N) :
    Fintype (OrderedGridCellLabel d N hn) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

/-- Between two nonzero depths, use the stable remainder ordering in
the actual cumulative coordinates of the prescribed global order. -/
theorem raw_restricts (R : FixedRealization Ω) (O : Order R.mesh)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    Restricts (Grid.rawMesh R O n hn) (Grid.rawMesh R O (n*k) (Nat.mul_pos hn hk)) := by
  intro i
  let a := (Grid.enumeration R.mesh O (n*k) (Nat.mul_pos hn hk)).symm i
  obtain ⟨q,hq⟩ := Grid.carrier_eq_grid_hull R.mesh O (n*k) (Nat.mul_pos hn hk) a
  let q₀ := OrderedGridParents.coarseLabel hn hk q
  let b : Grid.Index R.mesh O n hn :=
    ⟨a.1,basisTopIndex (Grid.bases R.mesh O a.1 n hn)
      (macroGridBases_inter (orderedReferenceBasis R.mesh O a.1) n hn) q₀⟩
  have hb : Grid.carrier R.mesh O n hn b = affineBasisHull (Grid.bases R.mesh O a.1 n hn q₀) := by
    change simplicialTopCellHull (Grid.referenceMesh R.mesh O a.1 n hn).complex
      (basisTopIndex (Grid.bases R.mesh O a.1 n hn)
        (macroGridBases_inter (orderedReferenceBasis R.mesh O a.1) n hn) q₀) = _
    exact basisTopIndex_hull (Grid.bases R.mesh O a.1 n hn)
      (macroGridBases_inter (orderedReferenceBasis R.mesh O a.1) n hn) q₀
  let e := Grid.enumeration R.mesh O n hn
  refine ⟨e b,?_⟩
  change Grid.carrier R.mesh O (n*k) (Nat.mul_pos hn hk) a ⊆
    Grid.carrier R.mesh O n hn (e.symm (e b)) ∧
    EqOn (R.mesh.T a.1).forward (R.mesh.T (e.symm (e b)).1).forward _
  rw [Equiv.symm_apply_apply]
  refine ⟨?_,fun _ _ => rfl⟩
  rw [hq,hb]
  exact OrderedGridParents.macro_fine_subset_coarse (orderedReferenceBasis R.mesh O a.1) hn hk q

end RitzPk.Completion.Public.Annular
