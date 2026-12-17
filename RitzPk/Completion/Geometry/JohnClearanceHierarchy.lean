import RitzPk.Completion.Geometry.ConnectedClearanceHierarchy
import RitzPk.Completion.Geometry.ConnectedClearanceShift
import RitzPk.Completion.Geometry.JohnPaths

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzPk.Completion.Public Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure JohnClearanceHierarchy (Ω : TopologicalSpace.Opens (E d)) where
  grid : ConnectedClearanceHierarchy Ω
  paths : JohnPathData Ω
  bounded : Bornology.IsBounded (Ω : Set (E d))
  seed_eq : grid.seed=paths.center
  truncation_eq : ∀ n, grid.base.truncation n=Ω
  (gaugeConstant gaugeThreshold : ℝ)
  gaugeConstant_pos : 0 < gaugeConstant
  gaugeThreshold_pos : 0 < gaugeThreshold
  gauge : ∀ t, 0<t → t<gaugeThreshold → thicknessGauge Ω t≤gaugeConstant*t
  smallThreshold : ∀ n,
    paths.coreFactor*(grid.b+1)*grid.scale n<gaugeThreshold
  smallCenter : ∀ n,
    paths.coreFactor*(grid.b+1)*grid.scale n <
      infDist paths.center (frontier (Ω : Set (E d)))

namespace JohnClearanceHierarchy
variable (Q : JohnClearanceHierarchy Ω)

def coreCoefficient : ℝ := Q.paths.coreFactor*(Q.grid.b+1)

theorem coreCoefficient_pos : 0 < Q.coreCoefficient :=
  mul_pos Q.paths.coreFactor_pos (by linarith [Q.grid.b_pos])

include Q in
theorem frontier_nonempty : (frontier (Ω : Set (E d))).Nonempty :=
  bounded_open_frontier_nonempty Q.grid.dimension_pos Ω Q.bounded
    ⟨Q.paths.center,Q.paths.centerInside⟩

theorem full_deep (n : ℕ) :
    deepInterior (Ω : Set (E d)) ((Q.grid.b+1)*Q.grid.scale n) ⊆
      (Q.grid.base.domain n : Set (E d)) := by
  have h := Q.grid.base.deepCore n
  simpa only [Q.truncation_eq n] using! h

theorem deep (n : ℕ) :
    deepInterior (Ω : Set (E d)) (Q.coreCoefficient*Q.grid.scale n) ⊆
      (Q.grid.domain n : Set (E d)) := by
  rw [Q.grid.domain_eq_component n,Q.seed_eq]
  simpa only [coreCoefficient,mul_assoc] using
    Q.paths.deepCore_subset_component Q.frontier_nonempty (Q.grid.base.domain n)
      ((Q.grid.b+1)*Q.grid.scale n) (Q.full_deep n)

theorem core_nonempty (n : ℕ) :
    (deepInterior (Ω : Set (E d)) (Q.coreCoefficient*Q.grid.scale n)).Nonempty :=
  ⟨Q.paths.center,Q.paths.centerInside,Q.smallCenter n⟩

theorem oneSided (n : ℕ) {x : E d}
    (hx : x ∈ frontier (Q.grid.domain n : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) ≤ Q.coreCoefficient*Q.grid.scale n :=
  frontier_clearance_le_of_deepCore (Q.grid.inside n) (Q.deep n) hx

theorem reverse (n : ℕ) {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) :
    infDist x (frontier (Q.grid.domain n : Set (E d))) ≤
      (Q.gaugeConstant*Q.coreCoefficient)*Q.grid.scale n := by
  calc
    _ ≤ infDist x (deepInterior (Ω : Set (E d)) (Q.coreCoefficient*Q.grid.scale n)) :=
      frontier_infDist_le_deepCore_infDist (Q.grid.inside n) (Q.deep n)
        (Q.core_nonempty n) hx
    _ ≤ thicknessGauge Ω (Q.coreCoefficient*Q.grid.scale n) :=
      infDist_le_thicknessGauge Q.bounded _ hx
    _ ≤ Q.gaugeConstant*(Q.coreCoefficient*Q.grid.scale n) :=
      Q.gauge _ (mul_pos Q.coreCoefficient_pos (Q.grid.scale_pos n)) (Q.smallThreshold n)
    _ = _ := by ring

theorem twoSided (n : ℕ) :
    hausdorffDist (frontier (Q.grid.domain n : Set (E d))) (frontier (Ω : Set (E d))) ≤
      (Q.gaugeConstant*Q.coreCoefficient)*Q.grid.scale n := by
  have h := hausdorffDist_le_thicknessGauge_of_deepCore Q.bounded Q.frontier_nonempty
    (Q.grid.inside n) (Q.deep n) (Q.core_nonempty n)
  have hg := Q.gauge _ (mul_pos Q.coreCoefficient_pos (Q.grid.scale_pos n))
    (Q.smallThreshold n)
  exact h.trans (by simpa only [mul_assoc] using hg)

theorem boundary_tends : Tendsto
    (fun n => hausdorffDist (frontier (Q.grid.domain n : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => hausdorffDist_nonneg) Q.twoSided
  simpa only [mul_zero] using Q.grid.scale_tends.const_mul
    (Q.gaugeConstant*Q.coreCoefficient)

end JohnClearanceHierarchy

theorem uniform_john_clearance_hierarchy_exists (hd : 2 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Ω : TopologicalSpace.Opens (E d),
      Bornology.IsBounded (Ω : Set (E d)) → ∀ D : JohnPathData Ω,
      ∃ Q : JohnClearanceHierarchy Ω, Q.grid.shape=κ := by
  obtain ⟨κ,hκ,hgrid⟩ := uniform_unbounded_clearance_hierarchy_exists (by omega : 0<d)
  refine ⟨κ,hκ,?_⟩
  intro Ω hΩ D
  obtain ⟨Q,hQ⟩ := hgrid Ω ⟨D.center,D.centerInside⟩
  obtain ⟨B,t0,hB,ht0,hgauge⟩ := D.linear_thickness_gauge hd hΩ
  have hfront := bounded_open_frontier_nonempty (by omega : 0<d) Ω hΩ
    ⟨D.center,D.centerInside⟩
  let δ := infDist D.center (frontier (Ω : Set (E d)))
  have hδ : 0 < δ := interior_clearance_pos hfront D.centerInside
  have hsmall : ∀ᶠ n in atTop,
      D.coreFactor*(Q.b+1)*Q.scale n < min t0 δ := by
    have ht : Tendsto (fun n => D.coreFactor*(Q.b+1)*Q.scale n) atTop (𝓝 0) := by
      simpa only [mul_zero] using Q.scale_tends.const_mul (D.coreFactor*(Q.b+1))
    exact ht.eventually (Iio_mem_nhds (lt_min ht0 hδ))
  have hseed : ∀ᶠ n in atTop, D.center ∈ (Q.domain n : Set (E d)) := by
    filter_upwards [Q.exhausts {D.center} isCompact_singleton
      (singleton_subset_iff.mpr D.centerInside)] with n hn
    exact hn (mem_singleton _)
  have hcover : ∀ᶠ n in atTop,
      (Ω : Set (E d)) ⊆ ball Q.center (UnboundedClearance.radius (Q.level n)) := by
    obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball Q.center).mp hΩ
    obtain ⟨M,hM⟩ := exists_nat_gt R
    filter_upwards [Q.level_tends.eventually (eventually_ge_atTop M)] with n hn
    apply hR.trans
    apply ball_subset_ball
    have hMn : (M : ℝ) ≤ Q.level n := by exact_mod_cast hn
    exact (by linarith : R ≤ (Q.level n : ℝ)+1).trans
      (UnboundedClearance.nat_succ_le_radius _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hseed.and hsmall).and hcover)
  let Q' := Q.finiteShift N
  have hp : D.center ∈ (Q'.domain 0 : Set (E d)) := by
    rw [show Q'.domain 0=Q.domain (N+0) from Q.finiteShift_domain N 0,Nat.add_zero]
    exact (hN N le_rfl).1.1
  let C : ConnectedClearanceHierarchy Ω := ⟨Q',D.connected,D.center,hp⟩
  have htrunc (n : ℕ) : C.base.truncation n=Ω := by
    apply TopologicalSpace.Opens.ext
    ext x
    change (x ∈ (Ω : Set (E d)) ∧
      x ∈ ball Q.center (UnboundedClearance.radius ((Q.finiteShift N).level n))) ↔ _
    rw [Q.finiteShift_level]
    exact ⟨And.left,fun hx => ⟨hx,(hN (N+n) (Nat.le_add_right _ _)).2 hx⟩⟩
  have hs (n : ℕ) : D.coreFactor*(C.b+1)*C.scale n < min t0 δ := by
    change D.coreFactor*(Q.b+1)*(Q.finiteShift N).scale n < _
    rw [Q.finiteShift_scale]
    exact (hN (N+n) (Nat.le_add_right _ _)).1.2
  exact ⟨{
    grid := C
    paths := D
    bounded := hΩ
    seed_eq := rfl
    truncation_eq := htrunc
    gaugeConstant := B
    gaugeThreshold := t0
    gaugeConstant_pos := hB
    gaugeThreshold_pos := ht0
    gauge := hgauge
    smallThreshold := fun n => (hs n).trans_le (min_le_left _ _)
    smallCenter := fun n => (hs n).trans_le (min_le_right _ _) },hQ⟩

end RitzPk.Completion.Geometry
