import RitzPk.EdgesV9Main
import RitzPk.TileV5Unit
import RitzPk.LogCounterexample

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open CornerV5 CornerV5.Placing PlanarV5 PlanarV5.Regular.Reduce
open scoped Classical Topology Distributions ENNReal
local notation "V" => E 2

def squareMesh : BoundaryFittedMesh (box 2) := by
  let v : Option (bits 0) → V := fun t => t.elim 0 Subtype.val
  refine boxed (m:=0) (net v (order 0)) (Placing.finite _ _) ?_
  rw [Placing.space _ (order_inj _)]
  refine Set.Subset.antisymm (convexHull_min (Set.range_subset_iff.mpr ?_) (convex_cube 0 1))
    (fun _ hx => convexHull_mono ?_ (cube_hull hx))
  · rintro (_ | i) j
    · change (0:ℝ) ≤ 0 ∧ (0:ℝ) ≤ 1
      exact ⟨le_rfl,zero_le_one⟩
    · change 0 ≤ i.val j ∧ i.val j ≤ 1
      rcases i.property.1 j with h|h <;> rw [h] <;> norm_num
  · rintro x (rfl|h)
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨x,h⟩,rfl⟩

def side (p : Fin 2 × Bool) : V :=
  EuclideanSpace.single p.1 (if p.2 then -1 else 1)

theorem squareCuts : Cuts (box 2) side (fun p => if p.2 then -1 else 0) := by
  intro x
  constructor
  · intro h
    rintro ⟨i,b⟩
    have hi := h i
    cases b <;> simp [side,EuclideanSpace.inner_single_left,hi.1,hi.2]
  · intro h i
    constructor
    · simpa [side,EuclideanSpace.inner_single_left] using h (i,false)
    · simpa [side,EuclideanSpace.inner_single_left] using h (i,true)

theorem area_of_grade {Ω : TopologicalSpace.Opens V} (hne : (Ω : Set V).Nonempty)
    {κ Λ ν : ℝ} (hk : 0 < κ) (hl : 0 < Λ) (M : BoundaryFittedMesh Ω)
    (h : M.ShapeBound κ) (hg : Λ*M.maxDiameter^ν ≤ M.minDiameter)
    (s : simplicialTopCells M.complex) :
    (Λ^2 * unitArea / (2*κ)^2) * M.maxDiameter^(2*ν) ≤
      volume.real (simplicialTopCellHull M.complex s) := by
  have hs := area_shape (simplicialTopCellHull_isCompact _ _)
    ((triangle_interior M s).mono interior_subset) (h s).1 (h s).2
  have hm : M.minDiameter ≤ diam (simplicialTopCellHull M.complex s) :=
    (M.minDiameter_isLeast hne).2 ⟨s,rfl⟩
  have hp : 0 ≤ M.maxDiameter := diam_nonneg.trans ((M.maxDiameter_isGreatest hne).2 ⟨s,rfl⟩)
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg hl.le (Real.rpow_nonneg hp ν)) (hg.trans hm) 2) area_unit_pos.le
  rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity : 0 < (2*κ)^2)]
  refine le_trans (le_of_eq ?_) (ht.trans hs)
  rw [mul_comm (2:ℝ) ν,Real.rpow_mul hp,Real.rpow_two]
  ring

end RitzPk.V09Audit
end
