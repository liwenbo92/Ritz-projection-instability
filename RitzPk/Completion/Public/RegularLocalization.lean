import RitzPk.Completion.Geometry.PersistentFixedHistory
import RitzPk.Completion.Core.PersistentFixedFamily

/-!
# A prescribed physical support for the exact persistent construction

The preliminary grid may be chosen inside any target with nonempty
interior contained in the open set. Its closure lies in the target's
interior. The target need not itself be a physical cell, convex or open.
The same choice works before the degree and the grading clock.
-/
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

/-- Find an open reference ball whose entire forward image stays in
the prescribed interior. The center need not have been given in affine
coordinates. -/
theorem reference_ball (R : FixedRealization Ω) {U : Set (E d)}
    (hu : (interior U).Nonempty) (hin : U ⊆ (Ω : Set (E d))) :
    ∃ (p : Fin R.mesh.n) (x : E d) (r : ℝ), 0 < r ∧
      ball x r ⊆ interior (R.mesh.T p).refCell ∩
        (R.mesh.T p).forward ⁻¹' interior U := by
  obtain ⟨u,hu⟩ := hu
  have h := subset_closure (hin (interior_subset hu))
  rw [R.mesh.cover] at h
  obtain ⟨p,hp⟩ := mem_iUnion.mp h
  have he : closure (interior (R.mesh.T p).refCell) = (R.mesh.T p).refCell := by
    rw [← Geometry.FixedChart.referenceBasis_hull]
    exact Set.Subset.antisymm
      ((closure_mono interior_subset).trans_eq
        (affineBasisHull_isCompact (Geometry.FixedChart.referenceBasis R.mesh p)).isClosed.closure_eq)
      (affineBasisHull_subset_closure_interior (Geometry.FixedChart.referenceBasis R.mesh p))
  have hc := ((R.mesh.T p).forwardCont.mono he.subset).image_closure
  rw [he,Geometry.FixedChart.forward_image] at hc
  obtain ⟨_,hz,x,hx,rfl⟩ := mem_closure_iff.mp (hc hp) _ isOpen_interior hu
  have hc' : ContinuousAt (R.mesh.T p).forward x :=
    ((R.mesh.T p).forwardCont x (interior_subset hx)).continuousAt
      (mem_interior_iff_mem_nhds.mp hx)
  have hv : (R.mesh.T p).forward ⁻¹' interior U ∈ 𝓝 x := hc' (isOpen_interior.mem_nhds hz)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_interior.mem_nhds hx) hv)
  exact ⟨p,x,r,hr,hball⟩

theorem initial_inside (hd : 0 < d) (R : FixedRealization Ω) {U : Set (E d)}
    (hu : (interior U).Nonempty) (hin : U ⊆ (Ω : Set (E d))) :
    ∃ I : InitialReservoir R, I.support ⊆ interior U := by
  let O := initialOrder R.mesh
  obtain ⟨p,x,r,hr,hball⟩ := reference_ball R hu hin
  obtain ⟨a,b,κ,ha,hb,hκ,hsize⟩ := reference_bounds hd R.mesh O
  obtain ⟨N,hNgt⟩ := exists_nat_gt (max (b/r) 0)
  have hNr : (0 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hNgt
  have hN : 0 < N := by exact_mod_cast hNr
  have hsmall : b*(N : ℝ)⁻¹ < r := by
    have hq : b/r < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNgt
    have hb' := (div_lt_iff₀ hr).mp hq
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hNr).mpr (by simpa only [mul_comm] using hb')
  have hcover : x ∈ ⋃ s : simplicialTopCells (referenceMesh R.mesh O p N hN).complex,
      simplicialTopCellHull (referenceMesh R.mesh O p N hN).complex s := by
    rw [referenceCover]
    exact interior_subset (hball (mem_ball_self hr)).1
  obtain ⟨s,hxs⟩ := mem_iUnion.mp hcover
  let index : Index R.mesh O N hN := ⟨p,s⟩
  have hall (y : E d) (hy : y ∈ carrier R.mesh O N hN index) :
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
    hphys.trans (interior_subset.trans hin)⟩,hphys⟩

/-- The true maximal diameter obeys the smallness gate even at stage
zero. It is unnecessary to shift the source depth or discard stages. -/
theorem size {C : PersistentFixed.Constants Ω} {Λ ν : ℝ} {start : ℕ}
    (W : PersistentFixed.Clock C Λ ν start) (H : PersistentFixed.History R k C W.level)
    (J : ℕ) : (H.mesh J).maxDiameter ≤ 1 := by
  have hl : W.admissibleStart ≤ W.level J := W.offset_ready.trans (Nat.le_add_right _ _)
  have hdy : dyadic (W.level J) ≤ dyadic W.admissibleStart :=
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hl
  exact (H.maximum J).trans ((mul_le_mul_of_nonneg_left hdy C.b_pos.le).trans
    (W.small.trans (by norm_num)))

/-- The geometry for this statement can be curved. The support
identity and the smallness bound are simultaneous for every clock. -/
theorem histories (hd : 2 ≤ d) (I : InitialReservoir R)
    (seed : EnclosedSeed d k) (hk : 1 ≤ k) :
    ∃ C : PersistentFixed.Constants Ω, C.support = I.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ W : PersistentFixed.Clock C Λ ν 0,
        ∃ H : PersistentFixed.History R k C W.level, ∀ J, (H.mesh J).maxDiameter ≤ 1 := by
  obtain ⟨C,hC,_,_,hp⟩ := Geometry.PersistentFixed.exists_persistent_raw_histories_at hd R I seed hk
  refine ⟨C,hC,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := PersistentFixed.clock_exists C Λ ν hΛ hν 0
  obtain ⟨H,_⟩ := hp W.level W.strictly_increasing (W.level_positive 0)
  exact ⟨W,H,size W H⟩

end RitzPk.Completion.Public.RegularLocalization
