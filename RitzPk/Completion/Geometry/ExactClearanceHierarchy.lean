import RitzPk.Completion.Geometry.ExactClearanceSubmesh
import RitzPk.Completion.Geometry.ClearanceHierarchy

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.Public Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure ExactClearanceHierarchy (Ω : TopologicalSpace.Opens (E d)) where
  dimension_pos : 0 < d
  bounded : Bornology.IsBounded (Ω : Set (E d))
  nonempty : (Ω : Set (E d)).Nonempty
  shape : ℝ
  shape_pos : 0 < shape
  start : ℕ
  skip : ℕ
  skip_pos : 1 ≤ skip
  skipCore : (1+Real.sqrt (d:ℝ))*dyadic skip < 1
  coreNonempty : ∀ n, (deepInterior (Ω : Set (E d))
    ((1+Real.sqrt (d:ℝ))*dyadic (linearLevel start skip n))).Nonempty
  data : ∀ n, ExactClearanceStage Ω (dyadic (linearLevel start skip n)) shape

namespace ExactClearanceHierarchy
variable (Q : ExactClearanceHierarchy Ω)

-- These two coefficients allow the same exterior and insertion estimates
-- as in the variable-size hierarchy. Here the interval is a singleton.
def a (_Q : ExactClearanceHierarchy Ω) : ℝ := Real.sqrt (d:ℝ)
def b (_Q : ExactClearanceHierarchy Ω) : ℝ := Real.sqrt (d:ℝ)
theorem a_pos : 0 < Q.a := Real.sqrt_pos.mpr (by exact_mod_cast Q.dimension_pos)
theorem b_pos : 0 < Q.b := Q.a_pos

def level (n : ℕ) : ℕ := linearLevel Q.start Q.skip n
def scale (n : ℕ) : ℝ := dyadic (Q.level n)
def domain (n : ℕ) := (Q.data n).domain
def mesh (n : ℕ) : BoundaryFittedMesh (Q.domain n) := (Q.data n).mesh

theorem scale_pos (n : ℕ) : 0 < Q.scale n := dyadic_pos _
theorem scale_succ (n : ℕ) : Q.scale (n+1) = Q.scale n * dyadic Q.skip :=
  linearLevel_dyadic_succ _ _ _
theorem scale_tends : Tendsto Q.scale atTop (𝓝 0) :=
  dyadic_tendsto_zero.comp (linearLevel_tendsto Q.start Q.skip Q.skip_pos)

include Q in
theorem frontier_nonempty : (frontier (Ω : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos Ω Q.bounded Q.nonempty

theorem compact (n : ℕ) : IsCompact (closure (Q.domain n : Set (E d))) :=
  (Q.data n).compact

theorem cubeCover (n : ℕ) :
    ∃ C : Set (E d), C.Finite ∧
      closure (Q.domain n : Set (E d)) = ⋃ c ∈ C, ExactCube.cube c (Q.scale n) :=
  (Q.data n).cubeCover

theorem domain_bounded (n : ℕ) : Bornology.IsBounded (Q.domain n : Set (E d)) :=
  (Q.compact n).isBounded.subset subset_closure

theorem strictClearance (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ deepInterior (Ω : Set (E d)) (Q.scale n) :=
  (Q.data n).strict

theorem inside (n : ℕ) : closure (Q.domain n : Set (E d)) ⊆ (Ω : Set (E d)) :=
  fun _ hx => (Q.strictClearance n hx).1

theorem deepCore (n : ℕ) :
    deepInterior (Ω : Set (E d)) ((1+Real.sqrt (d:ℝ))*Q.scale n) ⊆
      (Q.domain n : Set (E d)) := (Q.data n).core

theorem domain_nonempty (n : ℕ) : (Q.domain n : Set (E d)).Nonempty :=
  (Q.coreNonempty n).mono (Q.deepCore n)

theorem domain_frontier_nonempty (n : ℕ) :
    (frontier (Q.domain n : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos (Q.domain n)
    (Q.domain_bounded n) (Q.domain_nonempty n)

theorem mesh_bounds (n : ℕ) :
    (∀ s : simplicialTopCells (Q.mesh n).complex,
      Q.a*Q.scale n ≤ diam (simplicialTopCellHull _ s) ∧
        diam (simplicialTopCellHull _ s) ≤ Q.b*Q.scale n) ∧
      (Q.mesh n).ShapeBound Q.shape :=
  ⟨fun s => ⟨((Q.data n).diameter s).ge,((Q.data n).diameter s).le⟩,(Q.data n).shape⟩

theorem strictNested (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ (Q.domain (n+1) : Set (E d)) := by
  have hgap : (1+Real.sqrt (d:ℝ))*Q.scale (n+1) < Q.scale n := by
    rw [Q.scale_succ,mul_comm (Q.scale n),← mul_assoc]
    exact (mul_lt_mul_of_pos_right Q.skipCore (Q.scale_pos n)).trans_eq (one_mul _)
  intro x hx
  exact Q.deepCore (n+1) ⟨Q.inside n hx,hgap.trans (Q.strictClearance n hx).2⟩

theorem domain_mono : Monotone (fun n => (Q.domain n : Set (E d))) :=
  monotone_nat_of_le_succ (fun n => subset_closure.trans (Q.strictNested n))

theorem strictNested_of_lt {i j : ℕ} (hij : i < j) :
    closure (Q.domain i : Set (E d)) ⊆ (Q.domain j : Set (E d)) :=
  (Q.strictNested i).trans (Q.domain_mono (Nat.succ_le_of_lt hij))

theorem exhausts (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ n in atTop, K ⊆ (Q.domain n : Set (E d)) := by
  apply compact_exhaustion_of_clearance Q.frontier_nonempty
    (fun n => (Q.domain n : Set (E d))) (fun n => (1+Real.sqrt (d:ℝ))*Q.scale n)
    (by simpa only [mul_zero] using Q.scale_tends.const_mul (1+Real.sqrt (d:ℝ)))
    (Filter.Eventually.of_forall Q.deepCore) K hK hKΩ

theorem reverse_distance (n : ℕ) {y : E d} (hy : y ∈ frontier (Ω : Set (E d))) :
    infDist y (frontier (Q.domain n : Set (E d))) =
      infDist y (Q.domain n : Set (E d)) := by
  apply exterior_distance_eq_frontier _ (Q.domain_nonempty n) (Q.domain_frontier_nonempty n)
  intro hyU
  exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen))
    hy (Q.inside n (subset_closure hyU))

theorem boundary_gauge (n : ℕ) :
    thicknessGauge Ω (Q.scale n) ≤
        hausdorffDist (frontier (Q.domain n : Set (E d))) (frontier (Ω : Set (E d))) ∧
      hausdorffDist (frontier (Q.domain n : Set (E d))) (frontier (Ω : Set (E d))) ≤
        thicknessGauge Ω ((1+Real.sqrt (d:ℝ))*Q.scale n) :=
  clearance_boundary_gauge_sandwich Q.bounded Q.frontier_nonempty
    (Q.compact n) (Q.domain_frontier_nonempty n) (Q.strictClearance n)
    (Q.deepCore n) (Q.coreNonempty n)

theorem boundary_tends :
    Tendsto (fun n => hausdorffDist (frontier (Q.domain n : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) :=
  boundary_tendsto_zero_of_deepCores Q.bounded Q.frontier_nonempty Q.domain
    (fun n => (1+Real.sqrt (d:ℝ))*Q.scale n)
    (by simpa only [mul_zero] using Q.scale_tends.const_mul (1+Real.sqrt (d:ℝ)))
    Q.inside Q.deepCore Q.coreNonempty

end ExactClearanceHierarchy

theorem exactClearanceHierarchy_exists (hd : 0 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    Nonempty (ExactClearanceHierarchy Ω) := by
  obtain ⟨κ,hκ,hgrid⟩ := exact_cube_grids_grouped hd (Ω : Set (E d)) hΩ
  have hfront := bounded_open_frontier_nonempty hd Ω hΩ hne
  obtain ⟨δ,hδ,hcore⟩ := small_deepInterior_nonempty hfront hne
  have ht : Tendsto (fun m => (1+Real.sqrt (d:ℝ))*dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (1+Real.sqrt (d:ℝ))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (lt_min zero_lt_one hδ)))
  refine ⟨{
    dimension_pos := hd
    bounded := hΩ
    nonempty := hne
    shape := κ
    shape_pos := hκ
    start := L
    skip := L+1
    skip_pos := by omega
    skipCore := (lt_min_iff.mp (hL (L+1) (Nat.le_succ L))).1
    coreNonempty := fun n => hcore _
      (lt_min_iff.mp (hL (linearLevel L (L+1) n) (Nat.le_add_right _ _))).2
    data := ?_ }⟩
  intro n
  apply Classical.choice
  let m := linearLevel L (L+1) n
  obtain ⟨I,hI,b,box,hc,hcov,hb,hgroup⟩ := hgrid m
  letI : Fintype I := hI
  exact strict_box_stage (dyadic_pos m) hfront b box hc hcov hb hgroup

end RitzPk.Completion.Geometry
