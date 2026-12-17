import RitzPk.Completion.Core.ExceptionalClusterNodalFields
import RitzPk.Completion.Geometry.ExceptionalClusterStarVolume

/-!
# Support buffers and full-component nodal bounds

All component cardinalities here are the original ENTIRE components.
A small actual maximum diameter localizes every component incident to
the inner support compact inside the previously fixed outer compact.
Only then is the local neighbor-comparability bound applied along its
complete simple path. The constants therefore precede the later mesh
index and no truncated component is substituted.

The global value estimate needs only cardinality and the actual maximum.
The affine gradient estimate instead uses each cell's own diameter and
the actual local neighbor ratio. This is why arbitrarily strong grading
away from neighbors creates no maximum/minimum ratio loss.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.ExceptionalClusterNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal

variable {d N : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem component_card_of_point_nonzero (M : MappedMesh Ω) (f : E d → ℝ)
    (K : Set (E d)) (hfK : tsupport f ⊆ K)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩K).Nonempty →
      (exceptionalCluster M a).card ≤ N)
    (a : BadCell M) (ha : f (point M a)≠0) : (exceptionalCluster M a).card ≤ N := by
  have hp : linked M a (representative M a) :=
    (mem_cluster M a _).mp (representative_mem M a)
  rw [cluster_eq_of_linked M hp]
  exact hcard (representative M a) ⟨point M a,point_mem M a,hfK (subset_closure ha)⟩

/-- Uniform value perturbation, even though the scalar assignment is
not claimed to be continuous away from the actual physical nodes. -/
theorem assigned_value_error (M : MappedMesh Ω) (f : E d → ℝ)
    {B : ℝ≥0} (hf : LipschitzWith B f) {H : ℝ} (hH : 0≤H)
    (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    (K : Set (E d)) (hfK : tsupport f ⊆ K)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩K).Nonempty →
      (exceptionalCluster M a).card ≤ N) (x : E d) :
    ‖assigned M f x-f x‖ ≤ (B : ℝ)*(N : ℝ)*H := by
  obtain he | ⟨a,v,hv,he⟩ := assigned_cases M f x
  · rw [he,sub_self,norm_zero]
    positivity
  have hx : x∈(M.T a.val).cell := hv ▸ physicalVertex_mem M a.val v
  by_cases hsame : f (point M a)=f x
  · rw [he,hsame,sub_self,norm_zero]
    positivity
  have hcount : (exceptionalCluster M a).card ≤ N := by
    by_cases hfx : f x=0
    · apply component_card_of_point_nonzero M f K hfK hcard a
      intro hp
      exact hsame (hp.trans hfx.symm)
    · exact hcard a ⟨x,hx,hfK (subset_closure hfx)⟩
  have hdist := cluster_distance_le_maximum M a (representative M a)
    (representative_mem M a) hcount hH hdiam hx (point_mem M a)
  rw [he,← dist_eq_norm]
  calc
    _ ≤ (B : ℝ)*dist (point M a) x := hf.dist_le_mul _ _
    _ ≤ (B : ℝ)*((N : ℝ)*H) :=
      mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using hdist) B.coe_nonneg
    _ = _ := by ring

theorem assigned_active_cell_subset (M : MappedMesh Ω) (f : E d → ℝ)
    {H r : ℝ} (hH : 0≤H) (hsmall : ((N : ℝ)+1)*H ≤ r)
    (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    (K : Set (E d)) (hfK : tsupport f ⊆ K)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩K).Nonempty →
      (exceptionalCluster M a).card ≤ N)
    (i : Fin M.n) (v : Fin (d+1)) (ha : assigned M f (physicalVertex M i v)≠0) :
    (M.T i).cell ⊆ cthickening r (tsupport f) := by
  intro x hx
  have hxv : dist x (physicalVertex M i v) ≤ H :=
    (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx (physicalVertex_mem M i v)).trans (hdiam i)
  obtain he | ⟨a,w,hw,he⟩ := assigned_cases M f (physicalVertex M i v)
  · have hv : f (physicalVertex M i v)≠0 := he ▸ ha
    apply mem_cthickening_of_dist_le x (physicalVertex M i v) r (tsupport f) (subset_closure hv)
    exact hxv.trans ((by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hH] :
      H≤((N : ℝ)+1)*H).trans hsmall)
  · have hp : f (point M a)≠0 := he ▸ ha
    have hcount := component_card_of_point_nonzero M f K hfK hcard a hp
    have hv : physicalVertex M i v∈(M.T a.val).cell := hw ▸ physicalVertex_mem M a.val w
    have hdist := cluster_distance_le_maximum M a (representative M a)
      (representative_mem M a) hcount hH hdiam hv (point_mem M a)
    apply mem_cthickening_of_dist_le x (point M a) r (tsupport f) (subset_closure hp)
    exact (dist_triangle x (physicalVertex M i v) (point M a)).trans
      ((add_le_add hxv hdist).trans (by nlinarith [hsmall]))

/-- Every complete component incident to an inner-buffer cell lies in
the outer buffer before any local Q estimate is used. -/
theorem incident_component_in_outer (M : MappedMesh Ω) (S : Set (E d)) (hS : IsCompact S)
    {r δ H : ℝ} (hr : 0≤r) (hH : 0≤H) (hsmall : r+((N : ℝ)+1)*H≤δ)
    (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩cthickening δ S).Nonempty →
      (exceptionalCluster M a).card ≤ N)
    (i : Fin M.n) (a : BadCell M)
    (hmeet : ((M.T i).cell∩cthickening r S).Nonempty)
    (hia : VertexNeighbors M i a.val) :
    (exceptionalCluster M a).card ≤ N ∧
      ∀ b∈exceptionalCluster M a, (M.T b.val).cell ⊆ cthickening δ S := by
  obtain ⟨x,hxi,hxr⟩ := hmeet
  obtain ⟨v,hvi,hva⟩ := vertexNeighbors_intersection M hia
  have hvx : dist v x≤H :=
    (dist_le_diam_of_mem (M.T i).compactCell.isBounded hvi hxi).trans (hdiam i)
  have hbase : r+H≤δ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hH]
  have hvK : v∈cthickening δ S :=
    cthickening_mono hbase S (near_cthickening S hS hr hxr hvx)
  have hcount := hcard a ⟨v,hva,hvK⟩
  refine ⟨hcount,?_⟩
  intro b hb y hy
  have hvy := cluster_distance_le_maximum M a b hb hcount hH hdiam hva hy
  have hyx : dist y x ≤ ((N : ℝ)+1)*H := by
    calc
      _ ≤ dist y v+dist v x := dist_triangle _ _ _
      _ ≤ (N : ℝ)*H+H := add_le_add (by simpa only [dist_comm] using hvy) hvx
      _ = _ := by ring
  exact cthickening_mono hsmall S (near_cthickening S hS hr hxr hyx)

theorem assigned_local_nodal_change (M : MappedMesh Ω) (f : E d → ℝ)
    {B : ℝ≥0} (hf : LipschitzWith B f) (S : Set (E d)) (hS : IsCompact S)
    {r δ H Q : ℝ} (hr : 0≤r) (hH : 0≤H) (hQ : 1≤Q)
    (hsmall : r+((N : ℝ)+1)*H≤δ) (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩cthickening δ S).Nonempty →
      (exceptionalCluster M a).card ≤ N)
    (hneighbor : ∀ i t, ((M.T i).cell∩cthickening δ S).Nonempty → VertexNeighbors M i t →
      diam (M.T t).cell ≤ Q*diam (M.T i).cell)
    (i : Fin M.n) (hmeet : ((M.T i).cell∩cthickening r S).Nonempty) (v : Fin (d+1)) :
    ‖assigned M f (physicalVertex M i v)-f (physicalVertex M i v)‖ ≤
      ((B : ℝ)*(N : ℝ)*Q^(N+1))*diam (M.T i).cell := by
  have hQ0 : 0≤Q := (by norm_num : (0 : ℝ)≤1).trans hQ
  obtain he | ⟨a,w,hw,he⟩ := assigned_cases M f (physicalVertex M i v)
  · rw [he,sub_self,norm_zero]
    positivity
  have hia : VertexNeighbors M i a.val := ⟨v,w,hw.symm⟩
  obtain ⟨hcount,hinside⟩ := incident_component_in_outer M S hS hr hH hsmall hdiam hcard i a hmeet hia
  have hlocal : ∀ b∈exceptionalCluster M a, ∀ c∈exceptionalCluster M a,
      VertexNeighbors M b.val c.val → diam (M.T c.val).cell≤Q*diam (M.T b.val).cell := by
    intro b hb c hc hbc
    let z := physicalVertex M b.val ⟨0,Nat.zero_lt_succ d⟩
    have hz : z∈(M.T b.val).cell := physicalVertex_mem M _ _
    exact hneighbor b.val c.val ⟨z,hz,hinside b hb hz⟩ hbc
  have hpoint := cluster_distance_le_comparable M a (representative M a)
    (representative_mem M a) hcount hQ hlocal
    (show physicalVertex M i v∈(M.T a.val).cell from hw ▸ physicalVertex_mem M a.val w)
    (point_mem M a)
  have hrδ : r≤δ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hH]
  have hmeetδ : ((M.T i).cell∩cthickening δ S).Nonempty := by
    obtain ⟨x,hx,hxr⟩ := hmeet
    exact ⟨x,hx,cthickening_mono hrδ S hxr⟩
  have hratio := hneighbor i a.val hmeetδ hia
  have hdist : dist (point M a) (physicalVertex M i v)≤
      (N : ℝ)*Q^(N+1)*diam (M.T i).cell := by
    calc
      _ ≤ (N : ℝ)*Q^N*diam (M.T a.val).cell := by simpa only [dist_comm] using hpoint
      _ ≤ (N : ℝ)*Q^N*(Q*diam (M.T i).cell) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by rw [pow_succ]; ring
  rw [he,← dist_eq_norm]
  exact (hf.dist_le_mul _ _).trans
    (by convert mul_le_mul_of_nonneg_left hdist B.coe_nonneg using 1 <;> ring)

theorem assigned_nodes_eq_of_outside_influence (M : MappedMesh Ω) (f : E d → ℝ)
    (S : Set (E d)) (hS : IsCompact S) {r δ H : ℝ}
    (hr : 0≤r) (hH : 0≤H) (hsmall : r+((N : ℝ)+1)*H≤δ)
    (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩cthickening δ S).Nonempty →
      (exceptionalCluster M a).card ≤ N)
    (i : Fin M.n) {x : E d} (hxi : x∈(M.T i).cell) (hxr : x∈cthickening r S)
    (hxU : x∉influenceRegion M (cthickening δ S)) :
    ∀ v, assigned M f (physicalVertex M i v)=f (physicalVertex M i v) := by
  intro v
  apply assigned_of_not_incident M f
  rintro ⟨a,w,hw⟩
  have hia : VertexNeighbors M i a.val := ⟨v,w,hw.symm⟩
  have hinside := (incident_component_in_outer M S hS hr hH hsmall hdiam hcard
    i a ⟨x,hxi,hxr⟩ hia).2 a (cluster_self M a)
  exact hxU (cell_subset_influence M _ a hinside (vertexNeighbors_symm M hia) hxi)

theorem bad_cell_subset_influence_of_inner_meeting (M : MappedMesh Ω)
    (S : Set (E d)) (hS : IsCompact S) {r δ H : ℝ}
    (hr : 0≤r) (hH : 0≤H) (hsmall : r+((N : ℝ)+1)*H≤δ)
    (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    (hcard : ∀ a : BadCell M, ((M.T a.val).cell∩cthickening δ S).Nonempty →
      (exceptionalCluster M a).card ≤ N)
    (a : BadCell M) (hmeet : ((M.T a.val).cell∩cthickening r S).Nonempty) :
    (M.T a.val).cell⊆influenceRegion M (cthickening δ S) := by
  have hinside := (incident_component_in_outer M S hS hr hH hsmall hdiam hcard
    a.val a hmeet (vertexNeighbors_refl M a.val)).2 a (cluster_self M a)
  exact cell_subset_influence M _ a hinside (vertexNeighbors_refl M a.val)

end RitzPk.Completion.ExceptionalClusterNodal
