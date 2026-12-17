import RitzPk.Completion.Geometry.UnboundedClearanceGeometry
import RitzPk.Completion.Core.BackgroundInsertionGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure UnboundedClearanceHierarchy (Ω : TopologicalSpace.Opens (E d)) where
  reference : UnboundedClearanceReference d
  center : E d
  centerInside : center ∈ (Ω : Set (E d))
  (start skip : ℕ)
  skip_pos : 1 ≤ skip
  skipMaximum : reference.b*dyadic skip ≤ reference.a
  skipCore : (reference.b+1)*dyadic skip < 1
  domainNonempty : ∀ n,
    (reference.domain Ω center (linearLevel start skip n) : Set (E d)).Nonempty

namespace UnboundedClearanceHierarchy
variable (Q : UnboundedClearanceHierarchy Ω)

def a : ℝ := Q.reference.a
def b : ℝ := Q.reference.b
def shape : ℝ := Q.reference.shape
theorem a_pos : 0 < Q.a := Q.reference.a_pos
theorem b_pos : 0 < Q.b := Q.reference.b_pos
theorem shape_pos : 0 < Q.shape := Q.reference.shape_pos
include Q in
theorem dimension_pos : 0 < d := Q.reference.dimension_pos
include Q in
theorem nonempty : (Ω : Set (E d)).Nonempty := ⟨Q.center,Q.centerInside⟩

def level (n : ℕ) : ℕ := linearLevel Q.start Q.skip n
def scale (n : ℕ) : ℝ := dyadic (Q.level n)
def truncation (n : ℕ) : TopologicalSpace.Opens (E d) :=
  UnboundedClearance.truncation Ω Q.center (Q.level n)
def domain (n : ℕ) : TopologicalSpace.Opens (E d) :=
  Q.reference.domain Ω Q.center (Q.level n)
def mesh (n : ℕ) : BoundaryFittedMesh (Q.domain n) :=
  Q.reference.mesh Ω Q.center (Q.level n)

theorem scale_pos (n : ℕ) : 0 < Q.scale n := dyadic_pos _
theorem scale_succ (n : ℕ) : Q.scale (n+1)=Q.scale n*dyadic Q.skip :=
  linearLevel_dyadic_succ Q.start Q.skip n
theorem level_tends : Tendsto Q.level atTop atTop :=
  linearLevel_tendsto Q.start Q.skip Q.skip_pos
theorem scale_tends : Tendsto Q.scale atTop (𝓝 0) :=
  dyadic_tendsto_zero.comp Q.level_tends

theorem level_mono : Monotone Q.level := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_left Q.skip hij) Q.start

theorem truncation_frontier_nonempty (n : ℕ) :
    (frontier (Q.truncation n : Set (E d))).Nonempty :=
  UnboundedClearance.truncation_frontier_nonempty Q.dimension_pos Ω Q.centerInside _

theorem compact (n : ℕ) : IsCompact (closure (Q.domain n : Set (E d))) :=
  Q.reference.compact Ω Q.center _
theorem domain_bounded (n : ℕ) : Bornology.IsBounded (Q.domain n : Set (E d)) :=
  (Q.compact n).isBounded.subset subset_closure
theorem inside_truncation (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ (Q.truncation n : Set (E d)) :=
  Q.reference.inside_truncation Ω Q.center _
theorem inside (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ (Ω : Set (E d)) :=
  Q.reference.inside Ω Q.center _
theorem clearance (n : ℕ) {x : E d}
    (hx : x ∈ closure (Q.domain n : Set (E d))) :
    Q.scale n ≤ infDist x (frontier (Q.truncation n : Set (E d))) :=
  Q.reference.clearance Ω Q.center _ hx
theorem deepCore (n : ℕ) :
    deepInterior (Q.truncation n : Set (E d)) ((Q.b+1)*Q.scale n) ⊆
      (Q.domain n : Set (E d)) :=
  Q.reference.deepCore Ω Q.centerInside _
theorem domain_nonempty (n : ℕ) : (Q.domain n : Set (E d)).Nonempty :=
  Q.domainNonempty n
theorem domain_frontier_nonempty (n : ℕ) :
    (frontier (Q.domain n : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.dimension_pos _ (Q.domain_bounded n)
    (Q.domain_nonempty n)

/-- The old closure has positive clearance in the old bounded
truncation. Inclusion of truncations preserves that same lower bound;
the fixed skip pays the next full-cell diameter allowance. -/
theorem strictNested (n : ℕ) :
    closure (Q.domain n : Set (E d)) ⊆ (Q.domain (n+1) : Set (E d)) := by
  intro x hx
  have htrunc : (Q.truncation n : Set (E d)) ⊆
      (Q.truncation (n+1) : Set (E d)) :=
    UnboundedClearance.truncation_mono Ω Q.center
      (Q.level_mono (Nat.le_succ n))
  apply Q.deepCore (n+1)
  refine ⟨htrunc (Q.inside_truncation n hx),?_⟩
  have hgap : (Q.b+1)*Q.scale (n+1)<Q.scale n := by
    rw [Q.scale_succ]
    have h := mul_lt_mul_of_pos_right Q.skipCore (Q.scale_pos n)
    change (Q.b+1)*dyadic Q.skip*Q.scale n < 1*Q.scale n at h
    nlinarith
  exact (hgap.trans_le (Q.clearance n hx)).trans_le
    (UnboundedClearance.frontier_clearance_mono
      (Q.truncation_frontier_nonempty n) (Q.truncation_frontier_nonempty (n+1))
      htrunc (Q.inside_truncation n hx))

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
  Q.reference.mesh_bounds Ω Q.center _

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
    _ ≤ Q.a*Q.scale n :=
      mul_le_mul_of_nonneg_right Q.skipMaximum (Q.scale_pos n).le
    _ ≤ (Q.mesh n).maxDiameter := Q.maximum_lower n

theorem maximum_tends : Tendsto (fun n => (Q.mesh n).maxDiameter) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (Q.maximum_pos n).le) (fun n => (Q.extrema n).2.2)
  simpa only [mul_zero] using Q.scale_tends.const_mul Q.b

theorem exhausts (K : Set (E d)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ n in atTop, K ⊆ (Q.domain n : Set (E d)) :=
  Q.level_tends.eventually (Q.reference.exhausts Ω Q.centerInside K hK hKΩ)

/-- One fixed compact ball and a whole interior host are available on
every sufficiently late actual mesh, before canonical generation or
grading is selected. The ambient frontier is not used to choose the ball. -/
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
    (Ω.isOpen.mem_nhds Q.centerInside)
  have hsize : ∀ᶠ n in atTop, Q.b*Q.scale n < r := by
    have ht : Tendsto (fun n => Q.b*Q.scale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using Q.scale_tends.const_mul Q.b
    exact ht.eventually (Iio_mem_nhds hr)
  obtain ⟨start,hstart⟩ := eventually_atTop.mp
    ((Q.exhausts (closedBall Q.center r) (isCompact_closedBall _ _) hball).and hsize)
  refine ⟨Q.center,r,start,hr,isCompact_closedBall _ _,hball,?_⟩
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

end UnboundedClearanceHierarchy

/-- The reference, including all of its diameter and shape numbers, is
already fixed when the arbitrary nonempty open domain is supplied. -/
theorem UnboundedClearanceReference.hierarchy_exists
    (G : UnboundedClearanceReference d) (Ω : TopologicalSpace.Opens (E d))
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ Q : UnboundedClearanceHierarchy Ω, Q.reference=G := by
  obtain ⟨x,hx⟩ := hne
  let a' := min G.a (G.b/(2*(G.b+1)))
  have ha' : 0 < a' := lt_min G.a_pos (div_pos G.b_pos (by linarith [G.b_pos]))
  obtain ⟨L,hL,hmax,_⟩ := dyadic_envelope_clock ha' G.b_pos
  have hcoreSkip : (G.b+1)*dyadic L<1 := by
    have hsmall := hmax.trans (min_le_right G.a (G.b/(2*(G.b+1))))
    have hmul := (le_div_iff₀ (by linarith [G.b_pos] : 0<2*(G.b+1))).mp hsmall
    have hhalf : (G.b+1)*dyadic L≤1/2 := by
      apply (mul_le_mul_iff_right₀ G.b_pos).mp
      nlinarith [hmul]
    linarith
  have hex := G.exhausts Ω hx {x} (isCompact_singleton) (singleton_subset_iff.mpr hx)
  obtain ⟨start,hstart⟩ := eventually_atTop.mp hex
  refine ⟨{
    reference := G
    center := x
    centerInside := hx
    start := start
    skip := L
    skip_pos := hL
    skipMaximum := hmax.trans (min_le_left G.a (G.b/(2*(G.b+1))))
    skipCore := hcoreSkip
    domainNonempty := ?_ },rfl⟩
  intro n
  exact ⟨x,hstart _ (Nat.le_add_right _ _) (mem_singleton x)⟩

/-- The physical shape constant is chosen before *every* nonempty open
set. Neither boundedness nor nonempty ambient frontier is a premise. -/
theorem uniform_unbounded_clearance_hierarchy_exists (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Ω : TopologicalSpace.Opens (E d),
      (Ω : Set (E d)).Nonempty →
      ∃ Q : UnboundedClearanceHierarchy Ω, Q.shape=κ := by
  obtain ⟨G⟩ := unboundedClearanceReference_exists hd
  refine ⟨G.shape,G.shape_pos,?_⟩
  intro Ω hne
  obtain ⟨Q,hQ⟩ := G.hierarchy_exists Ω hne
  exact ⟨Q,by simp only [UnboundedClearanceHierarchy.shape,hQ]⟩

end RitzPk.Completion.Geometry
