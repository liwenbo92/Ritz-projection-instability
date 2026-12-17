import RitzPk.TrackV9Main
import RitzPk.Completion.Public.RegularLocalization
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularLocalization
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement RitzMain.Analysis.ScaleSelection Set Metric Filter
open RitzPk.Completion.Geometry.PersistentReference
open RitzPk.Completion.Geometry.PersistentReference.Grid
open scoped Classical Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {R : FixedRealization Ω}

set_option maxHeartbeats 2400000
open RitzPk.Completion.Geometry QualitativeFlow PolynomialHistory.Centered

private theorem root_chain (R : FixedRealization Ω) (O : PersistentReference.Order R.mesh)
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

theorem root_inside {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))} (hd : 0 < n+1) (R : FixedRealization Ω) {U : Set (E (n+1))}
    (hu : (interior U).Nonempty) (hin : U ⊆ (Ω : Set (E (n+1)))) :
    ∃ I : InitialReservoir R, I.support ⊆ interior U ∧ Nonempty (Roots I) := by
  let O := initialOrder R.mesh
  obtain ⟨p,x,r,hr,hball⟩ := reference_ball R hu hin
  obtain ⟨a,b,κ,ha,hb,hκ,hsize⟩ := reference_bounds hd R.mesh O
  have ht : Tendsto (fun m : ℕ => b * ((↑(2^m : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [dyadic,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow,mul_zero] using
      dyadic_tendsto_zero.const_mul b
  obtain ⟨m,hm,hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (ht.eventually (gt_mem_nhds hr))).exists
  have hN : 0 < 2^m := by positivity
  let N := 2^m
  have hcover : x ∈ ⋃ s : simplicialTopCells (referenceMesh R.mesh O p N hN).complex,
      simplicialTopCellHull (referenceMesh R.mesh O p N hN).complex s := by
    rw [referenceCover]
    exact interior_subset (hball (mem_ball_self hr)).1
  obtain ⟨s,hxs⟩ := mem_iUnion.mp hcover
  let index : Index R.mesh O N hN := ⟨p,s⟩
  have hall (y : E (n+1)) (hy : y ∈ carrier R.mesh O N hN index) :
      y ∈ interior (R.mesh.T p).refCell ∩ (R.mesh.T p).forward ⁻¹' interior U := by
    apply hball
    have hdist : dist y x ≤ diam (carrier R.mesh O N hN index) :=
      dist_le_diam_of_mem (carrier_compact R.mesh O N hN index).isBounded hy hxs
    exact (hdist.trans (hsize N hN index).2.2.1).trans_lt hsmall
  let i := enumeration R.mesh O N hN index
  have href : ((rawMesh R O N hN).T i).refCell ⊆
      interior (R.mesh.T (rawParent R O N hN i)).refCell := by
    have hsub : carrier R.mesh O N hN index ⊆ interior (R.mesh.T p).refCell :=
      fun y hy => (hall y hy).1
    simpa only [i,rawMesh,rawParent,cell,Geometry.Host.restrictCell,
      Equiv.symm_apply_apply,index] using hsub
  have hphys : ((rawMesh R O N hN).T i).cell ⊆ interior U := by
    change (cell R.mesh O N hN
      ((enumeration R.mesh O N hN).symm (enumeration R.mesh O N hN index))).cell ⊆ _
    rw [Equiv.symm_apply_apply]
    rintro _ ⟨y,hy,rfl⟩
    exact (hall y hy).2
  exact ⟨⟨rawFixedSubdivision R O N hN,inheritedOrder R O N hN,i,href,
    hphys.trans (interior_subset.trans hin)⟩,hphys,⟨⟨O,m,root_chain R O m hm hN⟩⟩⟩

end RitzPk.Completion.Public.RegularLocalization
end
