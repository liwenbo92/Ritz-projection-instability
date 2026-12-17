import RitzPk.Completion.Geometry.ExceptionalClusterPaths
import RitzPk.Completion.Geometry.NormalizedReferenceMeasure

/-!
# Physical volume of the affected vertex stars

For each actual bad cell wholly contained in the fixed support buffer,
all of its physical vertex neighbors lie in a ball with radius
(1+Q) times that bad cell's measured diameter. Physical shape supplies
an actual contained ball of radius h/(2 Gamma). Haar scaling compares
the two ball volumes before the bad cells are summed.

The original cells are almost everywhere disjoint. Consequently the
volume of ALL affected stars is bounded by a fixed constant times the
actual bad volume in the buffer. There is no cell-count, component-count,
vertex-valence or global maximum/minimum diameter factor.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.ExceptionalClusters
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open Public CompatibleNodal
open scoped Classical BigOperators ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem vertexNeighbors_refl (M : MappedMesh Ω) (i : Fin M.n) : VertexNeighbors M i i :=
  ⟨⟨0,Nat.zero_lt_succ d⟩,⟨0,Nat.zero_lt_succ d⟩,rfl⟩

def cellStar (M : MappedMesh Ω) (a : Fin M.n) : Set (E d) :=
  ⋃ i : Fin M.n, ⋃ _h : VertexNeighbors M a i, (M.T i).cell

theorem cellStar_measurable (M : MappedMesh Ω) (a : Fin M.n) :
    MeasurableSet (cellStar M a) :=
  MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => (M.T i).compactCell.measurableSet))

theorem cell_subset_star (M : MappedMesh Ω) {a i : Fin M.n}
    (hai : VertexNeighbors M a i) : (M.T i).cell ⊆ cellStar M a :=
  fun _ hx => mem_iUnion₂.mpr ⟨i,hai,hx⟩

/-- The index is a WHOLE bad cell contained in the compact buffer. It
does not truncate the original connected component or its nodal value. -/
abbrev ContainedBad (M : MappedMesh Ω) (K : Set (E d)) :=
  {a : BadCell M // (M.T a.val).cell ⊆ K}

def influenceRegion (M : MappedMesh Ω) (K : Set (E d)) : Set (E d) :=
  ⋃ a : ContainedBad M K, cellStar M a.val.val

theorem influenceRegion_measurable (M : MappedMesh Ω) (K : Set (E d)) :
    MeasurableSet (influenceRegion M K) :=
  MeasurableSet.iUnion (fun a => cellStar_measurable M a.val.val)

theorem cell_subset_influence (M : MappedMesh Ω) (K : Set (E d))
    (a : BadCell M) (haK : (M.T a.val).cell ⊆ K) {i : Fin M.n}
    (hai : VertexNeighbors M a.val i) : (M.T i).cell ⊆ influenceRegion M K :=
  fun _ hx => mem_iUnion.mpr ⟨⟨a,haK⟩,cell_subset_star M hai hx⟩

def starVolumeFactor (d : ℕ) (Γ Q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2*Γ*(1+Q))^(Module.finrank ℝ (E d)))

@[simp] theorem starVolumeFactor_ne_top (d : ℕ) (Γ Q : ℝ) :
    starVolumeFactor d Γ Q ≠ ⊤ := ENNReal.ofReal_ne_top

theorem cellStar_subset_ball (M : MappedMesh Ω) (a : Fin M.n)
    {Q : ℝ} (hneighbor : ∀ i, VertexNeighbors M a i →
      diam (M.T i).cell ≤ Q*diam (M.T a).cell) :
    cellStar M a ⊆ closedBall (physicalVertex M a ⟨0,Nat.zero_lt_succ d⟩)
      ((1+Q)*diam (M.T a).cell) := by
  intro x hx
  obtain ⟨i,hai,hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨z,hza,hzi⟩ := vertexNeighbors_intersection M hai
  change dist x (physicalVertex M a ⟨0,Nat.zero_lt_succ d⟩) ≤ _
  calc
    _ ≤ dist x z+dist z (physicalVertex M a ⟨0,Nat.zero_lt_succ d⟩) := dist_triangle _ _ _
    _ ≤ Q*diam (M.T a).cell+diam (M.T a).cell := add_le_add
      ((dist_le_diam_of_mem (M.T i).compactCell.isBounded hxi hzi).trans (hneighbor i hai))
      (dist_le_diam_of_mem (M.T a).compactCell.isBounded hza (physicalVertex_mem M a _))
    _ = _ := by ring

theorem cellStar_volume_le (hd : 0<d) (M : MappedMesh Ω)
    {Γ Q : ℝ} (hΓ : 0<Γ) (hQ : 1≤Q) (hshape : M.ShapeBound Γ)
    (a : Fin M.n) (hneighbor : ∀ i, VertexNeighbors M a i →
      diam (M.T i).cell ≤ Q*diam (M.T a).cell) :
    volume (cellStar M a) ≤ starVolumeFactor d Γ Q*volume (M.T a).cell := by
  obtain ⟨c,hball⟩ := NormalizedReference.physical_ball_of_shape hd (M.T a) hΓ
    (FixedChart.cell_diameter_pos hd M a) (hshape a).1 (hshape a).2
  have hscale : (1+Q)*diam (M.T a).cell=
      (2*Γ*(1+Q))*(diam (M.T a).cell/(2*Γ)) := by field_simp [hΓ.ne'] <;> ring
  have hQ0 : 0≤Q := (by norm_num : (0 : ℝ)≤1).trans hQ
  have hfactor : 0 < 2*Γ*(1+Q) := by positivity
  calc
    volume (cellStar M a) ≤ volume (closedBall
        (physicalVertex M a ⟨0,Nat.zero_lt_succ d⟩) ((1+Q)*diam (M.T a).cell)) :=
      measure_mono (cellStar_subset_ball M a hneighbor)
    _ = starVolumeFactor d Γ Q*volume (closedBall c (diam (M.T a).cell/(2*Γ))) := by
      rw [hscale,Measure.addHaar_closedBall_mul_of_pos volume _ hfactor,
        Measure.addHaar_closedBall_center volume c]
      rfl
    _ ≤ starVolumeFactor d Γ Q*volume (M.T a).cell :=
      mul_le_mul_left' (measure_mono hball) _

/-- Sum actual disjoint cell volumes once; the exceptional chart
distortions and the number of neighbors do not enter this estimate. -/
theorem influenceRegion_volume_le (hd : 0<d) (M : MappedMesh Ω) (K : Set (E d))
    {Γ Q : ℝ} (hΓ : 0<Γ) (hQ : 1≤Q) (hshape : M.ShapeBound Γ)
    (hneighbor : ∀ a i, ((M.T a).cell∩K).Nonempty → VertexNeighbors M a i →
      diam (M.T i).cell ≤ Q*diam (M.T a).cell) :
    volume (influenceRegion M K) ≤
      starVolumeFactor d Γ Q*volume (K∩exceptionalRegion M) := by
  have hcell (a : ContainedBad M K) : (M.T a.val.val).cell ⊆ K∩exceptionalRegion M := by
    intro x hx
    refine ⟨a.property hx,mem_iUnion₂.mpr ⟨a.val.val,?_,hx⟩⟩
    simpa only [exceptionalCells,Finset.mem_filter,Finset.mem_univ,true_and] using a.val.property
  have hdj : Pairwise (fun a b : ContainedBad M K => AEDisjoint volume
      (M.T a.val.val).cell (M.T b.val.val).cell) := by
    intro a b hab
    apply M.aeDisjoint
    intro he
    apply hab
    exact Subtype.ext (Subtype.ext he)
  have hsum : (∑ a : ContainedBad M K, volume (M.T a.val.val).cell) ≤
      volume (K∩exceptionalRegion M) := by
    calc
      _ = volume (⋃ a : ContainedBad M K, (M.T a.val.val).cell) := by
        rw [measure_iUnion₀ hdj
          (fun a => (M.T a.val.val).compactCell.measurableSet.nullMeasurableSet),tsum_fintype]
      _ ≤ _ := measure_mono (iUnion_subset hcell)
  calc
    volume (influenceRegion M K) ≤ ∑ a : ContainedBad M K, volume (cellStar M a.val.val) := by
      simpa only [influenceRegion,tsum_fintype] using
        measure_iUnion_le (fun a : ContainedBad M K => cellStar M a.val.val)
    _ ≤ ∑ a : ContainedBad M K, starVolumeFactor d Γ Q*volume (M.T a.val.val).cell := by
      apply Finset.sum_le_sum
      intro a _
      apply cellStar_volume_le hd M hΓ hQ hshape a.val.val
      intro i hai
      let v := physicalVertex M a.val.val ⟨0,Nat.zero_lt_succ d⟩
      have hv : v∈(M.T a.val.val).cell := physicalVertex_mem M _ _
      exact hneighbor a.val.val i ⟨v,hv,a.property hv⟩ hai
    _ = starVolumeFactor d Γ Q*(∑ a : ContainedBad M K, volume (M.T a.val.val).cell) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_left' hsum _

end RitzPk.Completion.Geometry.ExceptionalClusters
