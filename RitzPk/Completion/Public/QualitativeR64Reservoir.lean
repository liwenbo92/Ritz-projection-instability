import RitzPk.Completion.Public.QualitativeR64Descendants
import RitzPk.Completion.Geometry.PersistentReferenceInterior
import RitzMain.Realization.ScaleSelection

/-!
# Starting a persistent run from the original ordered mesh

The preliminary grid has a common dyadic level on all original cells.
Its order comes from the original physical heights. Hence the exact
ordered basis at the start of a run can be traced back to the original
mesh, including for cells outside the chosen reservoir parent.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentReference
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

private theorem dyadic_chain (R : FixedRealization Ω) (O : PersistentReference.Order R.mesh)
    (m : ℕ) (hm : 0 < m) (hN : 0 < 2^m) (i : Fin (Grid.rawMesh R O (2^m) hN).n) :
    Chain (orderedReferenceBasis R.mesh O (Grid.rawParent R O (2^m) hN i)) m
      (orderedReferenceBasis (Grid.rawMesh R O (2^m) hN)
        (Grid.inheritedOrder R O (2^m) hN) i) := by
  let s := (Grid.enumeration R.mesh O (2^m) hN).symm i
  let z := Grid.chainLabel R.mesh O (2^m) hN s
  have he : orderedReferenceBasis (Grid.rawMesh R O (2^m) hN)
        (Grid.inheritedOrder R O (2^m) hN) i =
      Grid.bases R.mesh O s.1 (2^m) hN z := by
    simpa only [s,z,Equiv.apply_symm_apply] using
      Grid.inherited_orderedReferenceBasis R O (2^m) hN s
  rw [he]
  let b := orderedReferenceBasis R.mesh O s.1
  have h : Chain b 0 b := Chain.root
  have hk := h.step m hm z
  rw [Nat.zero_add] at hk
  exact hk

/-- Select a closed grid carrier strictly inside the designated parent.
Only one point in the parent interior is needed. At large dyadic levels
the diameter bound places the entire carrier inside its clearance ball. -/
private theorem dyadic_interior (hd : 0 < d) (R : FixedRealization Ω)
    (O : PersistentReference.Order R.mesh) (p : Fin R.mesh.n) :
    ∃ (m : ℕ) (_ : 0 < m) (hN : 0 < 2^m) (s : Grid.Index R.mesh O (2^m) hN),
      s.1 = p ∧ Grid.carrier R.mesh O (2^m) hN s ⊆ interior (R.mesh.T s.1).refCell := by
  have hne : (interior (R.mesh.T p).refCell).Nonempty := by
    rw [← orderedReferenceBasis_hull R.mesh O p]
    exact affineBasisHull_interior_nonempty (orderedReferenceBasis R.mesh O p)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨_,b,_,_,_,_,hsize⟩ := Grid.reference_bounds hd R.mesh O
  have ht : Tendsto (fun m : ℕ => b * ((↑(2^m : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [dyadic,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,mul_zero] using
      dyadic_tendsto_zero.const_mul b
  obtain ⟨m,hm,hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually (gt_mem_nhds hr))).exists
  have hN : 0 < 2^m := by positivity
  have hcover : x ∈ ⋃ t : simplicialTopCells (Grid.referenceMesh R.mesh O p (2^m) hN).complex,
      simplicialTopCellHull (Grid.referenceMesh R.mesh O p (2^m) hN).complex t := by
    rw [Grid.referenceCover]
    exact interior_subset hx
  obtain ⟨t,hxt⟩ := mem_iUnion.mp hcover
  let s : Grid.Index R.mesh O (2^m) hN := ⟨p,t⟩
  refine ⟨m,hm,hN,s,rfl,?_⟩
  intro y hy
  apply hball
  have hdist : dist y x ≤ diam (Grid.carrier R.mesh O (2^m) hN s) :=
    dist_le_diam_of_mem (Grid.carrier_compact R.mesh O (2^m) hN s).isBounded hy hxt
  exact mem_ball.mpr ((hdist.trans (hsize (2^m) hN s).2.2.1).trans_lt hsmall)

set_option maxHeartbeats 1000000 in
/-- The caller specifies only the original order and parent. One
preliminary dyadic subdivision provides the compact reservoir and records
the ordered ancestry of every cell at the same offset. -/
theorem initial_dyadic (hd : 0 < d) (R : FixedRealization Ω)
    (O : PersistentReference.Order R.mesh) (p : Fin R.mesh.n) :
    ∃ (I : Grid.InitialReservoir R) (offset : ℕ), I.subdivision.parent I.cell = p ∧
      ∀ i, Chain (orderedReferenceBasis R.mesh O (I.subdivision.parent i)) offset
        (orderedReferenceBasis I.subdivision.mesh I.order i) := by
  obtain ⟨m,hm,hN,s,hp,hin⟩ := dyadic_interior hd R O p
  let T := Grid.rawFixedSubdivision R O (2^m) hN
  let i : Fin T.mesh.n := Grid.enumeration R.mesh O (2^m) hN s
  have hi : (Grid.enumeration R.mesh O (2^m) hN).symm i = s :=
    (Grid.enumeration R.mesh O (2^m) hN).symm_apply_apply s
  have hparent : T.parent i = s.1 := by
    change ((Grid.enumeration R.mesh O (2^m) hN).symm i).1 = s.1
    rw [hi]
  have href : (T.mesh.T i).refCell ⊆ interior (R.mesh.T (T.parent i)).refCell := by
    rw [hparent]
    change Grid.carrier R.mesh O (2^m) hN ((Grid.enumeration R.mesh O (2^m) hN).symm i) ⊆ _
    rw [hi]
    exact hin
  have hphys : (T.mesh.T i).cell ⊆ (Ω : Set (E d)) := by
    change (R.mesh.T (T.parent i)).forward '' (T.mesh.T i).refCell ⊆ _
    rintro _ ⟨z,hz,rfl⟩
    exact R.mesh.interiorsFit (T.parent i)
      (FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted
        (T.parent i) (href hz))
  exact ⟨⟨T,Grid.inheritedOrder R O (2^m) hN,i,href,hphys⟩,
    m,hparent.trans hp,dyadic_chain R O m hm hN⟩

end RitzPk.Completion.Public.QualitativeFlow
