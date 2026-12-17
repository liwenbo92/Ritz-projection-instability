import RitzPk.Completion.Public.SuppliedApproximationData
import RitzPk.Completion.Core.CompatibleNodalAssembly

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Public CompatibleNodal
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The original vertex-neighbor relation, with no restriction to a
selected compact set or to a subset of the neighboring cells. -/
abbrev StarCell (M : MappedMesh Ω) (t : Fin M.n) :=
  {i : Fin M.n // VertexNeighbors M t i}

def star (M : MappedMesh Ω) (t : Fin M.n) : Set (E d) :=
  ⋃ i : StarCell M t, (M.T i.val).cell

theorem mem_star (M : MappedMesh Ω) (t : Fin M.n) (x : E d) :
    x ∈ star M t ↔ ∃ i : Fin M.n, VertexNeighbors M t i ∧ x ∈ (M.T i).cell := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨i.val,i.property,hi⟩
  · rintro ⟨i,hi,hx⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

theorem star_compact (M : MappedMesh Ω) (t : Fin M.n) : IsCompact (star M t) :=
  isCompact_iUnion (fun i : StarCell M t => (M.T i.val).compactCell)

theorem star_measurable (M : MappedMesh Ω) (t : Fin M.n) :
    MeasurableSet (star M t) := (star_compact M t).measurableSet

theorem cell_subset_star (M : MappedMesh Ω) {t i : Fin M.n}
    (hi : VertexNeighbors M t i) : (M.T i).cell ⊆ star M t :=
  fun x hx => (mem_star M t x).mpr ⟨i,hi,hx⟩

theorem central_subset_star (M : MappedMesh Ω) (t : Fin M.n) :
    (M.T t).cell ⊆ star M t :=
  cell_subset_star M ⟨⟨0,Nat.zero_lt_succ d⟩,⟨0,Nat.zero_lt_succ d⟩,rfl⟩

theorem neighbor_intersection (M : MappedMesh Ω) {t i : Fin M.n}
    (hi : VertexNeighbors M t i) : ((M.T t).cell ∩ (M.T i).cell).Nonempty := by
  obtain ⟨a,b,hab⟩ := hi
  refine ⟨physicalVertex M t a,physicalVertex_mem M t a,?_⟩
  change physicalVertex M t a = physicalVertex M i b at hab
  rw [hab]
  exact physicalVertex_mem M i b

theorem star_subset_cthickening (M : MappedMesh Ω)
    {K : Set (E d)} {δ : ℝ} (hmax : M.maxDiameter ≤ δ/2)
    (t : Fin M.n) (hmeet : ((M.T t).cell ∩ K).Nonempty) :
    star M t ⊆ cthickening δ K := by
  obtain ⟨z,hzt,hzK⟩ := hmeet
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (mem_star M t x).mp hx
  obtain ⟨v,hvt,hvi⟩ := neighbor_intersection M hi
  apply mem_cthickening_of_dist_le x z δ K hzK
  calc
    dist x z ≤ dist x v + dist v z := dist_triangle _ _ _
    _ ≤ diam (M.T i).cell + diam (M.T t).cell := add_le_add
      (dist_le_diam_of_mem (M.T i).compactCell.isBounded hxi hvi)
      (dist_le_diam_of_mem (M.T t).compactCell.isBounded hvt hzt)
    _ ≤ M.maxDiameter + M.maxDiameter := add_le_add
      (cell_diameter_le_maximum M i) (cell_diameter_le_maximum M t)
    _ ≤ δ := by linarith

/-- The upper neighbor comparison supplies a ball containing the entire
star, independently of its cardinality and of the chart derivatives. -/
theorem star_subset_closedBall (M : MappedMesh Ω) (t : Fin M.n)
    {Q : ℝ} (hneighbor : ∀ i, VertexNeighbors M t i →
      diam (M.T i).cell ≤ Q * diam (M.T t).cell)
    {z : E d} (hz : z ∈ (M.T t).cell) :
    star M t ⊆ closedBall z ((1+Q) * diam (M.T t).cell) := by
  intro x hx
  obtain ⟨i,hi,hxi⟩ := (mem_star M t x).mp hx
  obtain ⟨v,hvt,hvi⟩ := neighbor_intersection M hi
  change dist x z ≤ _
  calc
    dist x z ≤ dist x v + dist v z := dist_triangle _ _ _
    _ ≤ Q * diam (M.T t).cell + diam (M.T t).cell := add_le_add
      ((dist_le_diam_of_mem (M.T i).compactCell.isBounded hxi hvi).trans (hneighbor i hi))
      (dist_le_diam_of_mem (M.T t).compactCell.isBounded hvt hz)
    _ = _ := by ring

/-- The buffer precedes the family constants.  A later small maximum
diameter puts every cell in the ENTIRE original star inside it. -/
theorem exists_compact_star_buffer (K : Set (E d))
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set (E d),
      IsCompact U ∧ U ⊆ (Ω : Set (E d)) ∧ K ⊆ U ∧
      ∀ M : MappedMesh Ω, M.maxDiameter ≤ δ → ∀ t,
        ((M.T t).cell ∩ K).Nonempty → star M t ⊆ U := by
  obtain ⟨a,ha,hinside⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨b,hb,hcompact⟩ := hK.exists_isCompact_cthickening
  let w : ℝ := min a b
  have hw : 0 < w := lt_min ha hb
  let U : Set (E d) := cthickening w K
  have hU : IsCompact U := hcompact.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right a b) K)
  have hUΩ : U ⊆ (Ω : Set (E d)) :=
    (cthickening_mono (min_le_left a b) K).trans hinside
  refine ⟨w/2,div_pos hw (by norm_num),U,hU,hUΩ,self_subset_cthickening K,?_⟩
  intro M hmax t hmeet
  exact star_subset_cthickening M hmax t hmeet

end RitzPk.Completion.InverseNeighbor
