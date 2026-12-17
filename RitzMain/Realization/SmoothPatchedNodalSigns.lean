import RitzMain.Realization.SmoothPatchedVertexSides
import RitzMain.Realization.ConvexCellLevelClassification
import RitzMain.Realization.PhysicalMeshNodalInterpolation

/-! Literal affine interpolation of the patched heights and its true-side signs. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric RitzMain.Analysis.Sobolev
open AffineInterpolation
open scoped NNReal

variable {d : ℕ} {Ω : Set (E d)} {hC2 : HasOneSidedC2Boundary Ω}

theorem infDist_le_infDist_add_dist_same_set (S : Set (E d)) (x y : E d) :
    infDist x S ≤ infDist y S + dist x y := by
  have h := (lipschitz_infDist_pt S).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  linarith [le_abs_self (infDist x S - infDist y S)]

theorem cell_inside_vertex_patch
    (D : C2LevelRayData Ω hC2) (hΓ : (frontier Ω).Nonempty)
    {T : Set (E d)} (hT : Bornology.IsBounded T) (hDiam : diam T ≤ D.innerRadius / 4)
    {x : E d} (hx : x ∈ T) (hxNear : x ∈ thickening (D.innerRadius / 2) (frontier Ω)) :
    T ⊆ thickening (3 * D.innerRadius / 4) (frontier Ω) := by
  intro y hy
  apply (mem_thickening_iff_infDist_lt hΓ).mpr
  have hx' := (mem_thickening_iff_infDist_lt hΓ).mp hxNear
  have hDist := (dist_le_diam_of_mem hT hy hx).trans hDiam
  linarith [infDist_le_infDist_add_dist_same_set (frontier Ω) y x]

theorem affine_nodal_mem_convex {ι : Type*} [Fintype ι]
    (b : AffineBasis ι ℝ (E d)) (u : ι → ℝ)
    {T : Set ℝ} (hT : Convex ℝ T) (hu : ∀ i, u i ∈ T)
    {x : E d} (hx : x ∈ convexHull ℝ (range b)) : nodal b u x ∈ T := by
  let a := nodal b u
  have hi : a '' range b ⊆ T := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa only [a, nodal_vertex] using hu i
  have h := convexHull_min hi hT
  rw [← a.image_convexHull] at h
  exact h ⟨x, hx, rfl⟩

theorem patchedNodal_eq_on_near
    (D : C2LevelRayData Ω hC2) (hΓ : (frontier Ω).Nonempty)
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (A H : ℝ)
    (hDiameter : ∀ s : simplicialTopCells Q, diam (simplicialTopCellHull Q s) ≤ D.innerRadius / 4)
    {x : E d} (s : simplicialTopCells Q) (hx : x ∈ simplicialTopCellHull Q s)
    (hNear : x ∈ thickening (D.innerRadius / 2) (frontier Ω)) :
    simplicialNodalInterpolant Q (D.patchedVertexHeight A H) x =
      simplicialNodalInterpolant Q D.ρ x + A * H ^ 2 := by
  have hPatch := D.cell_inside_vertex_patch hΓ (simplicialTopCellHull_isBounded Q s)
    (hDiameter s) hx hNear
  let b := fullPhysicalCellBasis Q s
  have hNodes (i : s.val) : D.patchedVertexHeight A H (b i) = D.ρ (b i) + A * H ^ 2 := by
    have hb : b i ∈ simplicialTopCellHull Q s := subset_convexHull ℝ _ i.property
    unfold patchedVertexHeight
    rw [if_pos (hPatch hb)]
  have hAff : nodal b (D.ρ ∘ b) + AffineMap.const ℝ (E d) (A * H ^ 2) =
      nodal b (D.patchedVertexHeight A H ∘ b) := by
    apply nodal_unique
    intro i
    change nodal b (D.ρ ∘ b) (b i) + A * H ^ 2 = D.patchedVertexHeight A H (b i)
    rw [nodal_vertex]
    exact (hNodes i).symm
  rw [simplicialNodalInterpolant_on_cell Q _ s hx, simplicialNodalInterpolant_on_cell Q _ s hx]
  change nodal b (D.patchedVertexHeight A H ∘ b) x = _
  rw [← hAff]
  rfl

theorem patchedNodal_signs_on_far
    (D : C2LevelRayData Ω hC2) (hΩ : IsOpen Ω) (hΓ : (frontier Ω).Nonempty)
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (A H : ℝ)
    (hSides : ∀ y : E d, D.innerRadius / 4 ≤ infDist y (frontier Ω) →
      (D.patchedVertexHeight A H y < 0 ↔ y ∈ Ω) ∧
        (0 < D.patchedVertexHeight A H y ↔ y ∉ closure Ω))
    (hDiameter : ∀ s : simplicialTopCells Q, diam (simplicialTopCellHull Q s) ≤ D.innerRadius / 4)
    {x : E d} (s : simplicialTopCells Q) (hx : x ∈ simplicialTopCellHull Q s)
    (hFar : x ∉ thickening (D.innerRadius / 2) (frontier Ω)) :
    let g := simplicialNodalInterpolant Q (D.patchedVertexHeight A H)
    (g x < 0 ↔ x ∈ Ω) ∧ (0 < g x ↔ x ∉ closure Ω) ∧ g x ≠ 0 := by
  let T := simplicialTopCellHull Q s
  have hDepth : D.innerRadius / 2 ≤ infDist x (frontier Ω) :=
    le_of_not_gt (fun h => hFar ((mem_thickening_iff_infDist_lt hΓ).mpr h))
  have hAway (y : E d) (hy : y ∈ T) : D.innerRadius / 4 ≤ infDist y (frontier Ω) := by
    have hDist := (dist_le_diam_of_mem (simplicialTopCellHull_isBounded Q s) hx hy).trans (hDiameter s)
    linarith [infDist_le_infDist_add_dist_same_set (frontier Ω) x y]
  have hDisjoint : Disjoint T (frontier Ω) := by
    apply disjoint_left.mpr
    intro y hy hfront
    have h := hAway y hy
    rw [infDist_zero_of_mem hfront] at h
    linarith [D.inner_pos]
  let b := fullPhysicalCellBasis Q s
  have hx' : x ∈ convexHull ℝ (range b) := by rw [fullPhysicalCellBasis_range]; exact hx
  have hb (i : s.val) : b i ∈ T := subset_convexHull ℝ _ i.property
  dsimp only
  rw [simplicialNodalInterpolant_on_cell Q _ s hx]
  rcases convex_subset_or_disjoint_closure_of_disjoint_frontier (convex_convexHull ℝ (s.val : Set (E d)))
    hΩ hDisjoint with hin | hout
  · have hs : nodal b (D.patchedVertexHeight A H ∘ b) x < 0 :=
      affine_nodal_mem_convex b _ (convex_Iio (0 : ℝ))
        (fun i => (hSides _ (hAway _ (hb i))).1.mpr (hin (hb i))) hx'
    exact ⟨⟨fun _ => hin hx, fun _ => hs⟩,
      ⟨fun h => (not_lt_of_ge hs.le h).elim, fun h => (h (subset_closure (hin hx))).elim⟩, hs.ne⟩
  · have hOutside (y : E d) (hy : y ∈ T) : y ∉ closure Ω :=
      disjoint_left.mp hout hy
    have hs : 0 < nodal b (D.patchedVertexHeight A H ∘ b) x :=
      affine_nodal_mem_convex b _ (convex_Ioi (0 : ℝ))
        (fun i => (hSides _ (hAway _ (hb i))).2.mpr (hOutside _ (hb i))) hx'
    have hNot : x ∉ Ω := fun h => hOutside x hx (subset_closure h)
    exact ⟨⟨fun h => (not_lt_of_ge hs.le h).elim, fun h => (hNot h).elim⟩,
      ⟨fun _ => hOutside x hx, fun _ => hs⟩, hs.ne'⟩

end RitzMain.Geometry.C2LevelRayData
