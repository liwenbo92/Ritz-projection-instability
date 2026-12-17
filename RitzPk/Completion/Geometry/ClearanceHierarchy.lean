import RitzPk.Completion.Geometry.ClearanceDyadicGrids
import RitzPk.Completion.Geometry.ClearanceBoundaryComparison

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Public Set Metric Filter
open scoped Classical Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

local instance clearanceHierarchyLabelsFintype (m : ℕ) :
    Fintype (OrderedGridCellLabel d (dyadicResolution m) (dyadicResolution_pos m)) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

theorem linearLevel_dyadic_succ (start skip n : ℕ) :
    dyadic (linearLevel start skip (n+1)) =
      dyadic (linearLevel start skip n)*dyadic skip := by
  simp only [linearLevel, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, dyadic, pow_add]

/-- Geometry only: every field below is constructed from the actual
bounded open set, before degree, seed, source, depth or grading. -/
structure DyadicClearanceHierarchy (Ω : TopologicalSpace.Opens (E d)) where
  dimension_pos : 0 < d
  bounded : Bornology.IsBounded (Ω : Set (E d))
  nonempty : (Ω : Set (E d)).Nonempty
  enclosing : AffineBasis (Fin (d+1)) ℝ (E d)
  covers : (Ω : Set (E d)) ⊆ affineBasisHull enclosing
  (a b shape : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  gridDiameter : ∀ m, fullFacePhysicalDiamBounds (enclosingDyadicGrid enclosing m)
    (a*dyadic m) (b*dyadic m)
  gridShape : ∀ m, fullFacePhysicalShapeBound d (enclosingDyadicGrid enclosing m) shape
  (start skip : ℕ)
  skip_pos : 1 ≤ skip
  skipMaximum : b*dyadic skip ≤ a
  skipCore : (b+1)*dyadic skip < 1
  coreNonempty : ∀ n,
    (deepInterior (Ω : Set (E d)) ((b+1)*dyadic (linearLevel start skip n))).Nonempty

namespace DyadicClearanceHierarchy
variable (Q : DyadicClearanceHierarchy Ω)

def level (n : ℕ) : ℕ := linearLevel Q.start Q.skip n

def scale (n : ℕ) : ℝ := dyadic (Q.level n)

def domain (n : ℕ) : TopologicalSpace.Opens (E d) :=
  dyadicClearanceDomain Q.enclosing Ω (Q.level n)

def mesh (n : ℕ) : BoundaryFittedMesh (Q.domain n) :=
  dyadicClearanceMesh Q.enclosing Ω (Q.level n)

theorem scale_pos (n : ℕ) : 0 < Q.scale n := dyadic_pos _

theorem scale_succ (n : ℕ) : Q.scale (n+1) = Q.scale n*dyadic Q.skip :=
  linearLevel_dyadic_succ Q.start Q.skip n

theorem scale_tends : Tendsto Q.scale atTop (𝓝 0) :=
  dyadic_tendsto_zero.comp (linearLevel_tendsto Q.start Q.skip Q.skip_pos)

include Q in
theorem frontier_nonempty : (frontier (Ω : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos Ω Q.bounded Q.nonempty

theorem compact (n : ℕ) : IsCompact (closure (Q.domain n : Set (E d))) :=
  dyadicClearanceDomain_compact Q.enclosing Ω (Q.level n)

theorem domain_bounded (n : ℕ) : Bornology.IsBounded (Q.domain n : Set (E d)) :=
  (Q.compact n).isBounded.subset subset_closure

theorem inside (n : ℕ) : closure (Q.domain n : Set (E d)) ⊆ (Ω : Set (E d)) :=
  dyadicClearanceDomain_inside Q.enclosing Ω (Q.level n)

theorem clearance (n : ℕ) {x : E d}
    (hx : x ∈ closure (Q.domain n : Set (E d))) :
    Q.scale n ≤ infDist x (frontier (Ω : Set (E d))) :=
  clearanceDomain_clearance (dyadicClearanceBases Q.enclosing (Q.level n))
    Ω (Q.scale n) hx

theorem strictClearance (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ deepInterior (Ω : Set (E d)) (Q.scale n/2) := by
  intro x hx
  exact ⟨Q.inside n hx, (half_lt_self (Q.scale_pos n)).trans_le (Q.clearance n hx)⟩

theorem deepCore (n : ℕ) :
    deepInterior (Ω : Set (E d)) ((Q.b+1)*Q.scale n) ⊆ (Q.domain n : Set (E d)) := by
  have hcover : (Ω : Set (E d)) ⊆ basisUnion (dyadicClearanceBases Q.enclosing (Q.level n)) := by
    rw [dyadicClearanceBases_union]
    exact Q.covers
  have hdiam := fun i =>
    (dyadicClearanceBases_bounds Q.enclosing (Q.level n)
      (Q.gridDiameter (Q.level n)) (Q.gridShape (Q.level n)) i).2.1
  simpa only [add_mul, one_mul] using!
    deepInterior_subset_clearanceDomain (dyadicClearanceBases Q.enclosing (Q.level n))
      Ω (Q.scale n) Q.frontier_nonempty hcover hdiam (Q.scale_pos n).le

theorem domain_nonempty (n : ℕ) : (Q.domain n : Set (E d)).Nonempty :=
  (Q.coreNonempty n).mono (Q.deepCore n)

theorem domain_frontier_nonempty (n : ℕ) :
    (frontier (Q.domain n : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos (Q.domain n)
    ((Q.compact n).isBounded.subset subset_closure) (Q.domain_nonempty n)

/-- A single fixed geometric skip gives genuine closure nesting.
There is no appeal to refinement of independently selected cell sets. -/
theorem strictNested (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ (Q.domain (n+1) : Set (E d)) := by
  intro x hx
  apply Q.deepCore (n+1)
  refine ⟨Q.inside n hx, ?_⟩
  have hgap : (Q.b+1)*Q.scale (n+1) < Q.scale n := by
    rw [Q.scale_succ]
    have h := mul_lt_mul_of_pos_right Q.skipCore (Q.scale_pos n)
    nlinarith
  exact hgap.trans_le (Q.clearance n hx)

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
      (Q.mesh n).ShapeBound Q.shape :=
  dyadicClearanceMesh_bounds Q.enclosing Ω (Q.level n)
    (Q.gridDiameter (Q.level n)) (Q.gridShape (Q.level n))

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

theorem maximum_antitone : Antitone (fun n => (Q.mesh n).maxDiameter) := by
  apply antitone_nat_of_succ_le
  intro n
  calc
    (Q.mesh (n+1)).maxDiameter ≤ Q.b*Q.scale (n+1) := (Q.extrema (n+1)).2.2
    _ = (Q.b*dyadic Q.skip)*Q.scale n := by rw [Q.scale_succ]; ring
    _ ≤ Q.a*Q.scale n := mul_le_mul_of_nonneg_right Q.skipMaximum (Q.scale_pos n).le
    _ ≤ (Q.mesh n).maxDiameter := Q.maximum_lower n

theorem maximum_tends : Tendsto (fun n => (Q.mesh n).maxDiameter) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (Q.maximum_pos n).le)
    (fun n => (Q.extrema n).2.2)
  simpa only [mul_zero] using Q.scale_tends.const_mul Q.b

theorem successor_ratio (n : ℕ) :
    (Q.mesh n).maxDiameter ≤
      max 1 (Q.b/(Q.a*dyadic Q.skip))*(Q.mesh (n+1)).maxDiameter := by
  have hR : 0 ≤ Q.b/(Q.a*dyadic Q.skip) := by
    exact (div_pos Q.b_pos (mul_pos Q.a_pos (dyadic_pos _))).le
  have h := mul_le_mul_of_nonneg_left (Q.maximum_lower (n+1)) hR
  have heq : (Q.b/(Q.a*dyadic Q.skip))*(Q.a*Q.scale (n+1)) = Q.b*Q.scale n := by
    rw [Q.scale_succ]
    field_simp [Q.a_pos.ne', (dyadic_pos Q.skip).ne'] <;> ring
  rw [heq] at h
  exact ((Q.extrema n).2.2.trans h).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Q.maximum_pos (n+1)).le)

theorem exhausts (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ n in atTop, K ⊆ (Q.domain n : Set (E d)) := by
  apply compact_exhaustion_of_clearance Q.frontier_nonempty
    (fun n => (Q.domain n : Set (E d))) (fun n => (Q.b+1)*Q.scale n)
    (by simpa only [mul_zero] using Q.scale_tends.const_mul (Q.b+1))
    (Filter.Eventually.of_forall Q.deepCore) K hK hKΩ

theorem boundary_gauge (n : ℕ) :
    thicknessGauge Ω (Q.scale n/2) ≤
        hausdorffDist (frontier (Q.domain n : Set (E d))) (frontier (Ω : Set (E d))) ∧
      hausdorffDist (frontier (Q.domain n : Set (E d))) (frontier (Ω : Set (E d))) ≤
        thicknessGauge Ω ((Q.b+1)*Q.scale n) :=
  clearance_boundary_gauge_sandwich Q.bounded Q.frontier_nonempty
    (Q.compact n) (Q.domain_frontier_nonempty n) (Q.strictClearance n)
    (Q.deepCore n) (Q.coreNonempty n)

theorem boundary_tends :
    Tendsto (fun n => hausdorffDist (frontier (Q.domain n : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) :=
  boundary_tendsto_zero_of_deepCores Q.bounded Q.frontier_nonempty Q.domain
    (fun n => (Q.b+1)*Q.scale n)
    (by simpa only [mul_zero] using Q.scale_tends.const_mul (Q.b+1))
    Q.inside Q.deepCore Q.coreNonempty

end DyadicClearanceHierarchy

/-- An actual hierarchy is produced without assuming any domain, mesh,
boundary-distance sequence, or final certificate as input. -/
theorem dyadicClearanceHierarchy_exists (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    Nonempty (DyadicClearanceHierarchy Ω) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB⟩ := exists_simplex_enclosing_bounded (Ω : Set (E d)) hΩ
  obtain ⟨a, b, κ, ha, hb, hκ, hgrid⟩ := exists_enclosingDyadicGrid_physical_bounds B
  let a' : ℝ := min a (b/(2*(b+1)))
  have ha' : 0 < a' := lt_min ha (div_pos hb (by linarith))
  obtain ⟨L, hL, hmax, _⟩ := dyadic_envelope_clock ha' hb
  have hcoreSkip : (b+1)*dyadic L < 1 := by
    have hsmall := hmax.trans (min_le_right a (b/(2*(b+1))))
    have hmul := (le_div_iff₀ (by linarith : 0 < 2*(b+1))).mp hsmall
    have hhalf : (b+1)*dyadic L ≤ 1/2 := by
      apply (mul_le_mul_iff_right₀ hb).mp
      nlinarith [hmul]
    linarith
  have hfront := bounded_open_frontier_nonempty hd Ω hΩ hne
  obtain ⟨δ, hδ, hcores⟩ := small_deepInterior_nonempty hfront hne
  have ht : Tendsto (fun m => (b+1)*dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (b+1)
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hδ))
  refine ⟨{
    dimension_pos := hd
    bounded := hΩ
    nonempty := hne
    enclosing := B
    covers := fun x hx => interior_subset (hB hx)
    a := a'
    b := b
    shape := κ
    a_pos := ha'
    b_pos := hb
    shape_pos := hκ
    gridDiameter := ?_
    gridShape := fun m => (hgrid m).2
    start := start
    skip := L
    skip_pos := hL
    skipMaximum := hmax
    skipCore := hcoreSkip
    coreNonempty := ?_
  }⟩
  · intro m s hs hcard
    have h := (hgrid m).1 s hs hcard
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a (b/(2*(b+1))))
      (dyadic_pos m).le).trans h.1, h.2⟩
  · intro n
    exact hcores _ (hstart _ (Nat.le_add_right _ _))

end RitzPk.Completion.Geometry
