import RitzPk.Completion.Geometry.ConnectedFiniteComponents
import RitzPk.Completion.Geometry.ConnectedClearanceShift

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure ConnectedFiniteClearanceHierarchy (Ω : TopologicalSpace.Opens (E d)) where
  base : UnboundedClearanceHierarchy Ω
  partition : ConnectedOpenPartition Ω
  seed : Fin partition.count → E d
  seedInside : ∀ i, seed i ∈ (base.domain 0 : Set (E d))
  seedPart : ∀ i, seed i ∈ (partition.component i : Set (E d))

namespace ConnectedFiniteClearanceHierarchy
variable (Q : ConnectedFiniteClearanceHierarchy Ω)

def a : ℝ := Q.base.a
def b : ℝ := Q.base.b
def shape : ℝ := Q.base.shape
def start : ℕ := Q.base.start
def skip : ℕ := Q.base.skip
def level (n : ℕ) : ℕ := linearLevel Q.start Q.skip n
def scale (n : ℕ) : ℝ := dyadic (Q.level n)

theorem a_pos : 0 < Q.a := Q.base.a_pos
theorem b_pos : 0 < Q.b := Q.base.b_pos
theorem shape_pos : 0 < Q.shape := Q.base.shape_pos
include Q in
theorem dimension_pos : 0 < d := Q.base.dimension_pos
theorem skip_pos : 1 ≤ Q.skip := Q.base.skip_pos
theorem scale_pos (n : ℕ) : 0 < Q.scale n := Q.base.scale_pos n
theorem scale_succ (n : ℕ) : Q.scale (n+1)=Q.scale n*dyadic Q.skip := Q.base.scale_succ n
theorem scale_tends : Tendsto Q.scale atTop (𝓝 0) := Q.base.scale_tends
theorem seed_in_base (n : ℕ) (i : Fin Q.partition.count) :
    Q.seed i ∈ (Q.base.domain n : Set (E d)) :=
  Q.base.domain_mono (Nat.zero_le n) (Q.seedInside i)
theorem seed_in_ambient (i : Fin Q.partition.count) : Q.seed i ∈ (Ω : Set (E d)) :=
  Q.partition.component_subset i (Q.seedPart i)

def firstLabel : Fin Q.partition.count := ⟨0,Q.partition.positive⟩

local instance expandingLabelsFintype (m : ℕ) :
    Fintype (OrderedGridCellLabel d (dyadicResolution (m+m))
      (dyadicResolution_pos (m+m))) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

def originalBases (n : ℕ) :=
  clearanceBases (Q.base.reference.bases Q.base.center (Q.level n))
    (Q.base.truncation n) (Q.scale n)

theorem originalBases_inter (n : ℕ) (i j) :
    basisHull (Q.originalBases n) i ∩ basisHull (Q.originalBases n) j =
      convexHull ℝ (range (Q.originalBases n i) ∩ range (Q.originalBases n j)) :=
  macroGridBases_inter (Q.base.reference.expandingBasis Q.base.center (Q.level n))
    (dyadicResolution (Q.level n+Q.level n))
    (dyadicResolution_pos (Q.level n+Q.level n)) i.val j.val

def componentDomain (n : ℕ) (i : Fin Q.partition.count) :
    TopologicalSpace.Opens (E d) := openComponent (Q.base.domain n) (Q.seed i)

def domain (n : ℕ) : TopologicalSpace.Opens (E d) :=
  labelledConnectedCellDomain (Q.originalBases n) Q.seed

def mesh (n : ℕ) : BoundaryFittedMesh (Q.domain n) :=
  labelledConnectedCellMesh (Q.originalBases n) Q.seed (Q.originalBases_inter n)

theorem domain_eq_union (n : ℕ) :
    (Q.domain n : Set (E d)) = ⋃ i, (Q.componentDomain n i : Set (E d)) :=
  labelledConnectedCellDomain_eq _ _

theorem domain_subset_base (n : ℕ) :
    (Q.domain n : Set (E d)) ⊆ (Q.base.domain n : Set (E d)) := by
  rw [Q.domain_eq_union]
  exact iUnion_subset (fun i => openComponent_subset _ _)

theorem component_connected (n : ℕ) (i : Fin Q.partition.count) :
    IsConnected (Q.componentDomain n i : Set (E d)) :=
  openComponent_connected _ (Q.seed_in_base n i)

theorem component_in_part (n : ℕ) (i : Fin Q.partition.count) :
    (Q.componentDomain n i : Set (E d)) ⊆ (Q.partition.component i : Set (E d)) :=
  Q.partition.selected_component_subset (Q.base.domain n)
    (subset_closure.trans (Q.base.inside n)) i (Q.seed_in_base n i) (Q.seedPart i)

theorem component_disjoint (n : ℕ) :
    Pairwise (fun i j => Disjoint (Q.componentDomain n i : Set (E d))
      (Q.componentDomain n j : Set (E d))) := by
  intro i j hij
  exact (Q.partition.disjoint hij).mono (Q.component_in_part n i) (Q.component_in_part n j)

theorem seed_in_domain (n : ℕ) (i : Fin Q.partition.count) :
    Q.seed i ∈ (Q.domain n : Set (E d)) := by
  rw [Q.domain_eq_union]
  exact mem_iUnion.mpr ⟨i,mem_connectedComponentIn (Q.seed_in_base n i)⟩

theorem domain_nonempty (n : ℕ) : (Q.domain n : Set (E d)).Nonempty :=
  ⟨Q.seed Q.firstLabel,Q.seed_in_domain n Q.firstLabel⟩

theorem compact (n : ℕ) : IsCompact (closure (Q.domain n : Set (E d))) :=
  (Q.base.compact n).of_isClosed_subset isClosed_closure
    (closure_mono (Q.domain_subset_base n))

theorem domain_bounded (n : ℕ) : Bornology.IsBounded (Q.domain n : Set (E d)) :=
  (Q.compact n).isBounded.subset subset_closure

theorem inside (n : ℕ) : closure (Q.domain n : Set (E d)) ⊆ (Ω : Set (E d)) :=
  (closure_mono (Q.domain_subset_base n)).trans (Q.base.inside n)

theorem domain_frontier_nonempty (n : ℕ) :
    (frontier (Q.domain n : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos (Q.domain n)
    (Q.domain_bounded n) (Q.domain_nonempty n)

theorem component_strictNested (n : ℕ) (i : Fin Q.partition.count) :
    closure (Q.componentDomain n i : Set (E d)) ⊆
      (Q.componentDomain (n+1) i : Set (E d)) :=
  openComponent_strictNested (Q.seed_in_base n i) (Q.base.strictNested n)

theorem strictNested (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ (Q.domain (n+1) : Set (E d)) := by
  intro x hx
  rw [domain,labelledConnectedCellDomain_closure] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hxC : x ∈ closure (Q.componentDomain n i.1 : Set (E d)) :=
    connectedCellHull_subset_closure (Q.originalBases n) (Q.seed i.1) i.2 hi
  rw [Q.domain_eq_union]
  exact mem_iUnion.mpr ⟨i.1,Q.component_strictNested n i.1 hxC⟩

theorem domain_mono : Monotone (fun n => (Q.domain n : Set (E d))) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_closure.trans (Q.strictNested n)

theorem strictNested_of_lt {i j : ℕ} (hij : i < j) :
    closure (Q.domain i : Set (E d)) ⊆ (Q.domain j : Set (E d)) :=
  (Q.strictNested i).trans (Q.domain_mono (Nat.succ_le_of_lt hij))

theorem mesh_bounds (n : ℕ) :
    (∀ s : simplicialTopCells (Q.mesh n).complex,
      Q.a*Q.scale n ≤ diam (simplicialTopCellHull _ s) ∧
        diam (simplicialTopCellHull _ s) ≤ Q.b*Q.scale n) ∧
      (Q.mesh n).ShapeBound Q.shape := by
  apply labelledConnectedCellMesh_bounds (Q.originalBases n) Q.seed (Q.originalBases_inter n)
  intro i
  exact Q.base.reference.bases_bounds Q.base.center (Q.level n) i.val

theorem extrema (n : ℕ) :
    (Q.mesh n).minDiameter ≤ (Q.mesh n).maxDiameter ∧
      Q.a*Q.scale n ≤ (Q.mesh n).minDiameter ∧
      (Q.mesh n).maxDiameter ≤ Q.b*Q.scale n :=
  (Q.mesh n).diameter_extrema_bounds (Q.domain_nonempty n)
    (Q.a*Q.scale n) (Q.b*Q.scale n) (Q.mesh_bounds n).1

theorem maximum_lower (n : ℕ) : Q.a*Q.scale n ≤ (Q.mesh n).maxDiameter :=
  (Q.extrema n).2.1.trans (Q.extrema n).1

theorem maximum_pos (n : ℕ) : 0 < (Q.mesh n).maxDiameter :=
  (mul_pos Q.a_pos (Q.scale_pos n)).trans_le (Q.maximum_lower n)

theorem maximum_tends : Tendsto (fun n => (Q.mesh n).maxDiameter) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (Q.maximum_pos n).le)
    (fun n => (Q.extrema n).2.2)
  simpa only [mul_zero] using Q.scale_tends.const_mul Q.b

theorem exhausts (K : Set (E d)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ n in atTop, K ⊆ (Q.domain n : Set (E d)) := by
  have hcover : (Ω : Set (E d)) ⊆ ⋃ n, (Q.domain n : Set (E d)) := by
    intro x hx
    rw [← Q.partition.union_eq] at hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    have h := Q.partition.selected_component_exhausts Q.base.domain Q.base.domain_mono
      Q.base.exhausts i (Q.seed i) (fun n => Q.seed_in_base n i) (Q.seedPart i)
      {x} isCompact_singleton (singleton_subset_iff.mpr hxi)
    obtain ⟨n,hn⟩ := Filter.Eventually.exists h
    apply mem_iUnion.mpr ⟨n,?_⟩
    rw [Q.domain_eq_union]
    exact mem_iUnion.mpr ⟨i,hn (mem_singleton x)⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun n => (Q.domain n : Set (E d)))
    (fun n => (Q.domain n).isOpen) (hKΩ.trans hcover)
  refine eventually_atTop.mpr ⟨s.sup id,?_⟩
  intro n hn x hx
  obtain ⟨i,his,hxi⟩ := mem_iUnion₂.mp (hs hx)
  exact Q.domain_mono ((Finset.le_sup his).trans hn) hxi

/-- One actual compact reservoir and one whole original host in the
labelled submesh.  The amplifier uses its first actual component. -/
theorem fixed_hosts :
    ∃ (x : E d) (r : ℝ) (start : ℕ), 0 < r ∧
      IsCompact (closedBall x r) ∧ closedBall x r ⊆ (Ω : Set (E d)) ∧
      ∀ n, start ≤ n →
        closedBall x r ⊆ (Q.domain n : Set (E d)) ∧
        ∃ s : simplicialTopCells (Q.mesh n).complex,
          simplicialTopCellHull (Q.mesh n).complex s ⊆ ball x r ∧
          Q.a*Q.scale n ≤ diam (simplicialTopCellHull (Q.mesh n).complex s) ∧
          diam (simplicialTopCellHull (Q.mesh n).complex s) ≤ Q.b*Q.scale n ∧
          (Q.a/Q.shape)*Q.scale n ≤
            physicalInradius (simplicialTopCellHull (Q.mesh n).complex s) := by
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (Q.seed_in_ambient Q.firstLabel))
  have hsize : ∀ᶠ n in atTop, Q.b*Q.scale n < r := by
    have ht : Tendsto (fun n => Q.b*Q.scale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using Q.scale_tends.const_mul Q.b
    exact ht.eventually (Iio_mem_nhds hr)
  obtain ⟨start,hstart⟩ := eventually_atTop.mp
    ((Q.exhausts (closedBall (Q.seed Q.firstLabel) r) (isCompact_closedBall _ _) hball).and hsize)
  refine ⟨Q.seed Q.firstLabel,r,start,hr,isCompact_closedBall _ _,hball,?_⟩
  intro n hn
  have hKD := (hstart n hn).1
  have hxD := hKD (mem_closedBall_self hr.le)
  obtain ⟨s,hxs⟩ := (Q.mesh n).exists_top_cell_of_closure (subset_closure hxD)
  have hdiam := (Q.mesh_bounds n).1 s
  have hshape := (Q.mesh_bounds n).2 s
  refine ⟨hKD,s,?_,hdiam.1,hdiam.2,?_⟩
  · intro y hy
    have hdist := dist_le_diam_of_mem
      (simplicialTopCellHull_isBounded (Q.mesh n).complex s) hy hxs
    exact (hdist.trans hdiam.2).trans_lt (hstart n hn).2
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Q.shape_pos).mpr
    calc
      Q.a*Q.scale n ≤ diam (simplicialTopCellHull (Q.mesh n).complex s) := hdiam.1
      _ ≤ Q.shape*physicalInradius (simplicialTopCellHull (Q.mesh n).complex s) :=
        (div_le_iff₀ hshape.1).mp hshape.2
      _ = _ := mul_comm _ _

end ConnectedFiniteClearanceHierarchy

/-- One fixed physical shape ceiling precedes the domain and its finite
number of labels.  A finite onset is then chosen to contain every seed. -/
theorem uniform_connected_finite_clearance_hierarchy_exists (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Ω : TopologicalSpace.Opens (E d),
      ∀ parts : ConnectedOpenPartition Ω,
      ∃ Q : ConnectedFiniteClearanceHierarchy Ω, Q.partition=parts ∧ Q.shape=κ := by
  obtain ⟨κ,hκ,hQ⟩ := uniform_unbounded_clearance_hierarchy_exists hd
  refine ⟨κ,hκ,?_⟩
  intro Ω parts
  obtain ⟨Q,hshape⟩ := hQ Ω parts.nonempty
  choose p hp using fun i => (parts.connected i).nonempty
  have hinside : range p ⊆ (Ω : Set (E d)) := by
    rintro x ⟨i,rfl⟩
    exact parts.component_subset i (hp i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Q.exhausts (range p) (finite_range p).isCompact hinside)
  let Q' := Q.finiteShift N
  have hseed (i : Fin parts.count) : p i ∈ (Q'.domain 0 : Set (E d)) := by
    rw [show Q'.domain 0=Q.domain (N+0) from Q.finiteShift_domain N 0,Nat.add_zero]
    exact hN N le_rfl (mem_range_self i)
  exact ⟨⟨Q',parts,p,hseed,hp⟩,rfl,hshape⟩

end RitzPk.Completion.Geometry
