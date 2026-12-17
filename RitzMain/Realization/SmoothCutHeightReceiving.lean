import RitzMain.Realization.UniformGridAffineCutMesh
import RitzMain.Realization.SmoothPatchedCutDomain

/-! The shifted height predicate on retained physical cut cells. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry.SmoothCut

variable {d : ℕ} {Ω : Set (E d)} {hC2 : HasOneSidedC2Boundary Ω}

theorem gridNegativeSet_eq_simplicialNodal
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (hQ : Q.faces.Finite)
    {P : Set (E d)} (hP : Convex ℝ P) (hInt : (interior P).Nonempty)
    (hQP : Q.space = P) (u : E d → ℝ) :
    gridNegativeSet Q u = {x ∈ P | simplicialNodalInterpolant Q u x < 0} := by
  have hCover := physicalCellHulls_cover_convex_carrier Q hQ hP hInt hQP
  ext x
  change (x ∈ Q.space ∧ physicalNodalInterpolant Q u x < 0) ↔
    x ∈ P ∧ simplicialNodalInterpolant Q u x < 0
  rw [hQP]
  apply and_congr_right
  intro hx
  obtain ⟨s, hs⟩ := mem_iUnion.mp (hCover ▸ hx)
  rw [physicalNodalInterpolant_on_cell Q u s hs,
    simplicialNodalInterpolant_eq_physicalCellNodalAffine Q u s hs]

theorem patchedGridCutCellHeightBounds
    (D : C2LevelRayData Ω hC2) (hΩ : IsOpen Ω) (hΓ : (frontier Ω).Nonempty)
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (A H B δ Bheight : ℝ)
    (hH : 0 < H) (hδ : 0 < δ) (hHeightUpper : (D.ρLip : ℝ) * B ≤ Bheight)
    (hSides : ∀ y : E d, D.innerRadius / 4 ≤ infDist y (frontier Ω) →
      (D.patchedVertexHeight A H y < 0 ↔ y ∈ Ω) ∧
        (0 < D.patchedVertexHeight A H y ↔ y ∉ closure Ω))
    (hDiameter : ∀ s : simplicialTopCells Q, diam (simplicialTopCellHull Q s) ≤ D.innerRadius / 4)
    (hB : ∀ s : simplicialTopCells Q, diam (simplicialTopCellHull Q s) ≤ B * H)
    (hGap : ∀ s ∈ Q.faces, ∀ y ∈ s, δ * H ≤ |D.patchedVertexHeight A H y|) :
    GridCutCellHeightBounds Q (D.patchedVertexHeight A H) H δ Bheight := by
  let v := D.patchedVertexHeight A H
  have hnz (y : E d) (hy : y ∈ Q.vertices) : v y ≠ 0 := by
    have hs := Q.mem_vertices.mp hy
    have h := hGap {y} hs y (Finset.mem_singleton_self y)
    intro hz
    rw [show D.patchedVertexHeight A H y = 0 from hz, abs_zero] at h
    exact (not_le_of_gt (mul_pos hδ hH)) h
  intro s hRetained
  let p := physicalTopCellBasis Q s
  let q := gridCutHeightTuple Q v s
  have hp (i : Fin (d + 1)) : p i ∈ s.val := by
    change p i ∈ (s.val : Set (E d))
    rw [← range_physicalTopCellBasis Q s]
    exact mem_range_self i
  by_cases hAll : ∀ i, q i < 0
  · exact Or.inr hAll
  · obtain ⟨i, hi⟩ : ∃ i, 0 ≤ q i := by push_neg at hAll; exact hAll
    have hip : 0 < v (p i) :=
      lt_of_le_of_ne hi (gridCutHeightTuple_ne_zero Q v hnz s i).symm
    obtain ⟨x, hx, hxa⟩ := hRetained
    obtain ⟨z, hz, hza⟩ := exists_negative_vertex_of_affine_nonpositive_hull s.val
      (physicalCellNodalAffine Q v s)
      (fun _ hz => physicalCellNodalAffine_ne_zero_at_vertex Q v hnz s hz) hx hxa
    have hzn : v z < 0 := (physicalCellNodalAffine_at_vertex Q v s hz) ▸ hza
    have hMixed := D.patchedVertexHeight_bound_on_mixed_cell hΩ hΓ Q A H B hSides hDiameter
      s (hB s) ⟨z, hz, hzn⟩ ⟨p i, hp i, hip⟩
    refine Or.inl (fun j => ?_)
    exact ⟨hGap s.val s.property.1 (p j) (hp j),
      (hMixed (p j) (hp j)).trans (mul_le_mul_of_nonneg_right hHeightUpper hH.le)⟩

end RitzMain.Geometry.C2LevelRayData
