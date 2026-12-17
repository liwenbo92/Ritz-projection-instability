import RitzPk.HatV5Nodal
import RitzPk.HatV5Graph
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Geometry.Cut
open scoped Classical NNReal ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

theorem nodal_space (v : E d → ℝ) (hv : ∀ x ∈ frontier (Ω : Set (E d)), v x = 0) :
    ∃ u : F, rep hΩ M u = physicalNodalInterpolant M.complex v ∧
      (∀ s : T, EqOn (rep hΩ M u) (physicalCellNodalAffine M.complex v s) (cell s)) ∧
      ∀ s : T, ∀ x ∈ s.val, rep hΩ M u x = v x := by
  obtain ⟨L,hL⟩ := nodal_lip M v hv
  obtain ⟨w,hw⟩ := graph_zero hΩ hL (boundary_zero M v hv)
  have hm : w ∈ F := by
    rw [simplicialFullPk_one_eq,mem_simplicialFullP1_iff]
    intro s hface hcard
    let S : T := ⟨s,hface,hcard⟩
    refine ⟨physicalCellNodalAffine M.complex v S,?_⟩
    refine (hw.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_
    exact (ae_restrict_iff' (simplicialTopCellHull_measurableSet M.complex S)).mpr
      (Eventually.of_forall (fun z hz => physicalNodalInterpolant_on_cell M.complex v S hz))
  let u : F := ⟨w,hm⟩
  obtain ⟨h1,h2⟩ := (rep_exists M u hΩ).choose_spec
  have he : rep hΩ M u = physicalNodalInterpolant M.complex v :=
    Measure.eq_of_ae_eq (h2.symm.trans hw) h1 hL.continuous
  refine ⟨u,he,?_,?_⟩
  · rw [he]
    exact physicalNodalInterpolant_on_cell M.complex v
  · rw [he]
    intro s x hx
    exact (physicalNodalInterpolant_on_cell _ v s (subset_convexHull ℝ _ hx)).trans
      (physicalCellNodalAffine_at_vertex _ _ _ hx)

theorem interior_hat {z : E d} (hz : z ∈ Ω) (s : T) (hs : z ∈ s.val) :
    ∃ φ : F, rep hΩ M φ z = 1 ∧
      (∀ t : T, ∀ x ∈ t.val, x ≠ z → rep hΩ M φ x = 0) ∧
      (∀ t : T, z ∉ t.val → EqOn (rep hΩ M φ) 0 (cell t)) := by
  let v := fun x : E d => if x = z then (1:ℝ) else 0
  have hv (x) (hx : x ∈ frontier (Ω : Set (E d))) : v x = 0 := by
    apply if_neg
    rintro rfl
    exact hx.2 (Ω.isOpen.interior_eq.symm ▸ hz)
  obtain ⟨u,_,hu,hx⟩ := nodal_space hΩ M v hv
  refine ⟨u,(hx s z hs).trans (if_pos rfl),fun t x h h' => (hx t x h).trans
    (if_neg h'),?_⟩
  intro t ht y hy
  rw [hu t hy]
  refine convexHull_min ?_ ((convex_singleton (0:ℝ)).affine_preimage
    (physicalCellNodalAffine M.complex v t)) hy
  intro x h
  exact (physicalCellNodalAffine_at_vertex _ _ _ h).trans (if_neg (by rintro rfl; exact ht h))

end RitzPk.CornerV5
