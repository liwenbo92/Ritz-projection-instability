import RitzMain.Realization.SmoothPatchedNodalSigns
import RitzMain.Realization.PhysicalNodalGluing

/-! Every actually cut simplex has a bounded signed height vector after normalization. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric RitzMain.Analysis.Sobolev
open AffineInterpolation
open scoped NNReal

variable {d : ℕ} {Ω : Set (E d)} {hC2 : HasOneSidedC2Boundary Ω}

theorem simplicialNodalInterpolant_eq_physicalCellNodalAffine
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (u : E d → ℝ) (s : simplicialTopCells Q) :
    EqOn (simplicialNodalInterpolant Q u) (physicalCellNodalAffine Q u s) (simplicialTopCellHull Q s) := by
  intro x hx
  have he := nodal_eq_on_shared_vertices_hull (fullPhysicalCellBasis Q s) (physicalTopCellBasis Q s) u
  rw [fullPhysicalCellBasis_range, range_physicalTopCellBasis, inter_self] at he
  exact (simplicialNodalInterpolant_on_cell Q u s hx).trans (he hx)

theorem patchedVertexHeight_bound_on_mixed_cell
    (D : C2LevelRayData Ω hC2) (hΩ : IsOpen Ω) (hΓ : (frontier Ω).Nonempty)
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (A H B : ℝ)
    (hSides : ∀ y : E d, D.innerRadius / 4 ≤ infDist y (frontier Ω) →
      (D.patchedVertexHeight A H y < 0 ↔ y ∈ Ω) ∧
        (0 < D.patchedVertexHeight A H y ↔ y ∉ closure Ω))
    (hDiameter : ∀ s : simplicialTopCells Q, diam (simplicialTopCellHull Q s) ≤ D.innerRadius / 4)
    (s : simplicialTopCells Q) (hB : diam (simplicialTopCellHull Q s) ≤ B * H)
    (hNeg : ∃ z ∈ s.val, D.patchedVertexHeight A H z < 0)
    (hPos : ∃ z ∈ s.val, 0 < D.patchedVertexHeight A H z) :
    ∀ z ∈ s.val, |D.patchedVertexHeight A H z| ≤ ((D.ρLip : ℝ) * B) * H := by
  let T := simplicialTopCellHull Q s
  let u := D.patchedVertexHeight A H
  let a := physicalCellNodalAffine Q u s
  obtain ⟨v, hv, hvNeg⟩ := hNeg
  obtain ⟨w, hw, hwPos⟩ := hPos
  have haV : a v = u v := physicalCellNodalAffine_at_vertex Q u s hv
  have haW : a w = u w := physicalCellNodalAffine_at_vertex Q u s hw
  have hvT : v ∈ T := subset_convexHull ℝ _ hv
  have hwT : w ∈ T := subset_convexHull ℝ _ hw
  have hImg : Convex ℝ (a '' T) :=
    (convex_convexHull ℝ (s.val : Set (E d))).affine_image a
  have hZero : (0 : ℝ) ∈ a '' T := hImg.ordConnected.out
    ⟨v, hvT, haV⟩ ⟨w, hwT, haW⟩ ⟨hvNeg.le, hwPos.le⟩
  obtain ⟨x, hx, hxa⟩ := hZero
  have hZero' : simplicialNodalInterpolant Q u x = 0 :=
    (simplicialNodalInterpolant_eq_physicalCellNodalAffine Q u s hx).trans hxa
  have hNear : x ∈ thickening (D.innerRadius / 2) (frontier Ω) := by
    by_contra hFar
    exact (D.patchedNodal_signs_on_far hΩ hΓ Q A H hSides hDiameter s hx hFar).2.2 hZero'
  have hPatch := D.cell_inside_vertex_patch hΓ (simplicialTopCellHull_isBounded Q s)
    (hDiameter s) hx hNear
  have hValues (z : E d) (hz : z ∈ T) : u z = D.ρ z + A * H ^ 2 := by
    dsimp only [u, patchedVertexHeight]
    rw [if_pos (hPatch hz)]
  have hLip (y z : E d) (hy : y ∈ T) (hz : z ∈ T) :
      |u y - u z| ≤ ((D.ρLip : ℝ) * B) * H := by
    rw [hValues _ hy, hValues _ hz, add_sub_add_right_eq_sub]
    calc
      _ ≤ (D.ρLip : ℝ) * dist y z := by simpa only [Real.dist_eq] using D.ρ_lip.dist_le_mul y z
      _ ≤ (D.ρLip : ℝ) * (B * H) := mul_le_mul_of_nonneg_left
        ((dist_le_diam_of_mem (simplicialTopCellHull_isBounded Q s) hy hz).trans hB) D.ρLip.coe_nonneg
      _ = _ := by ring
  intro z hz
  have hzT : z ∈ T := subset_convexHull ℝ _ hz
  have hlo := (le_abs_self (u w - u z)).trans (hLip w z hwT hzT)
  have hhi := (le_abs_self (u z - u v)).trans (hLip z v hzT hvT)
  change |u z| ≤ _
  have hv' : u v < 0 := hvNeg
  have hw' : 0 < u w := hwPos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RitzMain.Geometry.C2LevelRayData
