import RitzPk.Completion.Public.SuppliedApproximationData
import RitzPk.Completion.Core.CompatibleNodalAssembly
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.ExceptionalClusters
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Relation
open Public CompatibleNodal
open scoped Classical BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

abbrev BadCell (M : MappedMesh Ω) := {i : Fin M.n // ¬ M.WholeMapAffine i}

theorem vertexNeighbors_symm (M : MappedMesh Ω) {i j : Fin M.n}
    (h : VertexNeighbors M i j) : VertexNeighbors M j i := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨b,a,hab.symm⟩

theorem vertexNeighbors_intersection (M : MappedMesh Ω) {i j : Fin M.n}
    (h : VertexNeighbors M i j) : ((M.T i).cell∩(M.T j).cell).Nonempty := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨physicalVertex M i a,physicalVertex_mem M i a,?_⟩
  change physicalVertex M i a=physicalVertex M j b at hab
  rw [hab]
  exact physicalVertex_mem M j b

def linked (M : MappedMesh Ω) (a b : BadCell M) : Prop :=
  ReflTransGen (fun u v : BadCell M => VertexNeighbors M u.val v.val) a b

@[simp] theorem mem_cluster (M : MappedMesh Ω) (a b : BadCell M) :
    b∈exceptionalCluster M a ↔ linked M a b := by
  simp only [exceptionalCluster,Finset.mem_filter,Finset.mem_univ,true_and,linked]

theorem linked_symm (M : MappedMesh Ω) {a b : BadCell M} (h : linked M a b) :
    linked M b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (vertexNeighbors_symm M hbc) ih

theorem cluster_self (M : MappedMesh Ω) (a : BadCell M) : a∈exceptionalCluster M a :=
  (mem_cluster M a a).mpr .refl

theorem cluster_nonempty (M : MappedMesh Ω) (a : BadCell M) :
    (exceptionalCluster M a).Nonempty := ⟨a,cluster_self M a⟩

theorem cluster_eq_of_linked (M : MappedMesh Ω) {a b : BadCell M}
    (h : linked M a b) : exceptionalCluster M a=exceptionalCluster M b := by
  ext c
  rw [mem_cluster,mem_cluster]
  constructor
  · exact fun hc => (linked_symm M h).trans hc
  · exact fun hc => h.trans hc

def representative (M : MappedMesh Ω) (a : BadCell M) : BadCell M :=
  (exceptionalCluster M a).min' (cluster_nonempty M a)

theorem representative_mem (M : MappedMesh Ω) (a : BadCell M) :
    representative M a∈exceptionalCluster M a :=
  Finset.min'_mem _ _

theorem representative_eq_of_linked (M : MappedMesh Ω) {a b : BadCell M}
    (h : linked M a b) : representative M a=representative M b := by
  unfold representative
  simp only [cluster_eq_of_linked M h]

def point (M : MappedMesh Ω) (a : BadCell M) : E d :=
  physicalVertex M (representative M a).val ⟨0,Nat.zero_lt_succ d⟩

theorem point_mem (M : MappedMesh Ω) (a : BadCell M) :
    point M a∈(M.T (representative M a).val).cell :=
  physicalVertex_mem M _ _

theorem point_eq_of_linked (M : MappedMesh Ω) {a b : BadCell M}
    (h : linked M a b) : point M a=point M b := by
  simp only [point,representative_eq_of_linked M h]

abbrev ClusterIndex (M : MappedMesh Ω) (a : BadCell M) :=
  {b : BadCell M // b∈exceptionalCluster M a}

def clusterGraph (M : MappedMesh Ω) (a : BadCell M) : SimpleGraph (ClusterIndex M a) where
  Adj b c := b≠c ∧ VertexNeighbors M b.val.val c.val.val
  symm := by constructor; rintro b c ⟨hne,h⟩; exact ⟨hne.symm,vertexNeighbors_symm M h⟩
  loopless := by constructor; rintro b ⟨h,_⟩; exact h rfl

/-- Every literal original reachability proof lifts to the graph on the
whole finite component. Self-links are harmless and produce no edge. -/
theorem cluster_walk_exists (M : MappedMesh Ω) (a b : BadCell M)
    (hb : b∈exceptionalCluster M a) :
    Nonempty ((clusterGraph M a).Walk ⟨a,cluster_self M a⟩ ⟨b,hb⟩) := by
  have aux : ∀ {b : BadCell M}, linked M a b →
      ∀ hb : b∈exceptionalCluster M a,
        Nonempty ((clusterGraph M a).Walk ⟨a,cluster_self M a⟩ ⟨b,hb⟩) := by
    intro b h
    induction h with
    | refl => intro hb; exact ⟨.nil⟩
    | @tail b c hab hbc ih =>
      intro hc
      have hb : b∈exceptionalCluster M a := (mem_cluster M a b).mpr hab
      obtain ⟨p⟩ := ih hb
      by_cases he : b=c
      · subst c
        exact ⟨p⟩
      · refine ⟨p.concat ?_⟩
        exact ⟨fun h => he (congrArg Subtype.val h),hbc⟩
  exact aux ((mem_cluster M a b).mp hb) hb

/-- Loop erasure gives a path shorter than the cardinality of the
ENTIRE component, not a truncated intersection or selected subgraph. -/
theorem cluster_short_path (M : MappedMesh Ω) (a b : BadCell M)
    (hb : b∈exceptionalCluster M a) :
    ∃ p : (clusterGraph M a).Walk ⟨a,cluster_self M a⟩ ⟨b,hb⟩,
      p.length+1 ≤ (exceptionalCluster M a).card := by
  obtain ⟨p⟩ := cluster_walk_exists M a b hb
  refine ⟨p.bypass,?_⟩
  have h := Nat.succ_le_of_lt p.bypass_isPath.length_lt
  simpa only [ClusterIndex,Fintype.card_coe] using h

theorem walk_distance_le_maximum (M : MappedMesh Ω) (a : BadCell M)
    {u v : ClusterIndex M a} (p : (clusterGraph M a).Walk u v)
    {H : ℝ} (hH : 0 ≤ H)
    (hdiam : ∀ b : ClusterIndex M a, diam (M.T b.val.val).cell ≤ H) :
    ∀ x∈(M.T u.val.val).cell, ∀ y∈(M.T v.val.val).cell,
      dist x y ≤ ((p.length : ℝ)+1)*H := by
  induction p with
  | nil =>
    intro x hx y hy
    simpa only [SimpleGraph.Walk.length_nil,Nat.cast_zero,zero_add,one_mul] using
      (dist_le_diam_of_mem (M.T _).compactCell.isBounded hx hy).trans (hdiam _)
  | @cons u v w h p ih =>
    intro x hx y hy
    obtain ⟨z,hzu,hzv⟩ := vertexNeighbors_intersection M h.2
    calc
      dist x y ≤ dist x z+dist z y := dist_triangle _ _ _
      _ ≤ H+((p.length : ℝ)+1)*H := add_le_add
        ((dist_le_diam_of_mem (M.T u.val.val).compactCell.isBounded hx hzu).trans (hdiam u))
        (ih z hzv y hy)
      _ = _ := by simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]; ring

theorem cluster_distance_le_maximum (M : MappedMesh Ω) (a b : BadCell M)
    (hb : b∈exceptionalCluster M a) {N : ℕ} (hcard : (exceptionalCluster M a).card ≤ N)
    {H : ℝ} (hH : 0 ≤ H) (hdiam : ∀ i, diam (M.T i).cell ≤ H)
    {x y : E d} (hx : x∈(M.T a.val).cell) (hy : y∈(M.T b.val).cell) :
    dist x y ≤ (N : ℝ)*H := by
  obtain ⟨p,hp⟩ := cluster_short_path M a b hb
  have hpN : (p.length : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast hp.trans hcard
  exact (walk_distance_le_maximum M a p hH (fun b => hdiam b.val.val) x hx y hy).trans
    (mul_le_mul_of_nonneg_right hpN hH)

/-- The ratio bound is along the actual full component path. Each
application of the local neighbor hypothesis is explicit in `hneighbor`.
No arbitrary global maximum/minimum ratio is substituted. -/
theorem walk_distance_le_comparable (M : MappedMesh Ω) (a : BadCell M)
    {u v : ClusterIndex M a} (p : (clusterGraph M a).Walk u v)
    {Q : ℝ} (hQ : 1 ≤ Q)
    (hneighbor : ∀ b c : ClusterIndex M a, VertexNeighbors M b.val.val c.val.val →
      diam (M.T c.val.val).cell ≤ Q*diam (M.T b.val.val).cell) :
    ∀ x∈(M.T u.val.val).cell, ∀ y∈(M.T v.val.val).cell,
      dist x y ≤ ((p.length : ℝ)+1)*Q^p.length*diam (M.T u.val.val).cell := by
  have hQ0 : 0 ≤ Q := (by norm_num : (0 : ℝ) ≤ 1).trans hQ
  induction p with
  | nil =>
    intro x hx y hy
    simpa only [SimpleGraph.Walk.length_nil,Nat.cast_zero,zero_add,pow_zero,one_mul] using
      dist_le_diam_of_mem (M.T _).compactCell.isBounded hx hy
  | @cons u v w h p ih =>
    intro x hx y hy
    obtain ⟨z,hzu,hzv⟩ := vertexNeighbors_intersection M h.2
    have hfirst : diam (M.T u.val.val).cell ≤
        Q^(p.length+1)*diam (M.T u.val.val).cell :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        (one_le_pow₀ hQ) diam_nonneg)
    have htail : ((p.length : ℝ)+1)*Q^p.length*diam (M.T v.val.val).cell ≤
        ((p.length : ℝ)+1)*Q^(p.length+1)*diam (M.T u.val.val).cell := by
      calc
        _ ≤ ((p.length : ℝ)+1)*Q^p.length*(Q*diam (M.T u.val.val).cell) :=
          mul_le_mul_of_nonneg_left (hneighbor u v h.2) (by positivity)
        _ = _ := by rw [pow_succ]; ring
    calc
      dist x y ≤ dist x z+dist z y := dist_triangle _ _ _
      _ ≤ diam (M.T u.val.val).cell+
          ((p.length : ℝ)+1)*Q^p.length*diam (M.T v.val.val).cell :=
        add_le_add (dist_le_diam_of_mem (M.T u.val.val).compactCell.isBounded hx hzu)
          (ih z hzv y hy)
      _ ≤ Q^(p.length+1)*diam (M.T u.val.val).cell+
          ((p.length : ℝ)+1)*Q^(p.length+1)*diam (M.T u.val.val).cell :=
        add_le_add hfirst htail
      _ = _ := by simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]; ring

theorem cluster_distance_le_comparable (M : MappedMesh Ω) (a b : BadCell M)
    (hb : b∈exceptionalCluster M a) {N : ℕ} (hcard : (exceptionalCluster M a).card ≤ N)
    {Q : ℝ} (hQ : 1 ≤ Q)
    (hneighbor : ∀ u∈exceptionalCluster M a, ∀ v∈exceptionalCluster M a,
      VertexNeighbors M u.val v.val → diam (M.T v.val).cell ≤ Q*diam (M.T u.val).cell)
    {x y : E d} (hx : x∈(M.T a.val).cell) (hy : y∈(M.T b.val).cell) :
    dist x y ≤ (N : ℝ)*Q^N*diam (M.T a.val).cell := by
  obtain ⟨p,hp⟩ := cluster_short_path M a b hb
  have hQ0 : 0 ≤ Q := (by norm_num : (0 : ℝ) ≤ 1).trans hQ
  have hpN : (p.length : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast hp.trans hcard
  have hpow : Q^p.length ≤ Q^N := pow_le_pow_right₀ hQ (by omega)
  have hprod : ((p.length : ℝ)+1)*Q^p.length ≤ (N : ℝ)*Q^N :=
    mul_le_mul hpN hpow (pow_nonneg hQ0 _) (Nat.cast_nonneg N)
  exact (walk_distance_le_comparable M a p hQ
    (fun u v h => hneighbor u.val u.property v.val v.property h) x hx y hy).trans
      (mul_le_mul_of_nonneg_right hprod diam_nonneg)

/-- Compact-thickening transport is used with an actual support buffer,
including the case of a zero test with empty support. -/
theorem near_cthickening (S : Set (E d)) (hS : IsCompact S)
    {r t : ℝ} (hr : 0 ≤ r) {x y : E d}
    (hx : x∈cthickening r S) (hyx : dist y x ≤ t) : y∈cthickening (r+t) S := by
  rw [hS.cthickening_eq_biUnion_closedBall hr] at hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
  apply mem_cthickening_of_dist_le y z (r+t) S hz
  have hxz' : dist x z ≤ r := hxz
  exact (dist_triangle y x z).trans (by linarith)

end RitzPk.Completion.Geometry.ExceptionalClusters
