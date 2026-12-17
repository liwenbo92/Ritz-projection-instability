import RitzMain.Realization.GridCutCentroidAssembly
import RitzMain.Realization.PhysicalScaleCutFlagGeometry

/-! Actual finite polyhedral cut meshes with shape at the physical grid scale. -/

set_option autoImplicit false
open Set Metric
open scoped Classical
noncomputable section

namespace RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar

variable {d : ℕ}
local notation "Complex" => _root_.Geometry.SimplicialComplex ℝ

def GridCutCellHeightBounds (R : Complex (E d)) (v : E d → ℝ) (H δ Bheight : ℝ) : Prop :=
  ∀ t : simplicialTopCells R, (gridAffineCutCell R v t).Nonempty →
    (∀ i, δ * H ≤ |gridCutHeightTuple R v t i| ∧ |gridCutHeightTuple R v t i| ≤ Bheight * H) ∨
      (∀ i, gridCutHeightTuple R v t i < 0)

set_option maxHeartbeats 1500000 in
/-- One set of constants serves every physical grid and scale. Height margins
are required only for retained cut cells. Every actual full simplex lies in
an original retained cell and satisfies the uniform physical bounds. -/
theorem exists_uniform_gridAffineCutMesh (d : ℕ) [NeZero d]
    (Bdiam r₀ δ Bheight : ℝ) (hBdiam : 0 < Bdiam) (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδB : δ ≤ Bheight) :
    ∃ a B' κ : ℝ, 0 < a ∧ 0 < B' ∧ 0 < κ ∧
      ∀ (H : ℝ), 0 < H → ∀ (R : Complex (E d)), R.faces.Finite →
        ∀ b : AffineBasis (Fin (d + 1)) ℝ (E d), R.space = affineBasisHull b →
        ∀ v : E d → ℝ, (∀ z ∈ R.vertices, v z ≠ 0) →
        gridNegativeSet R v ⊆ interior R.space →
        (∀ t : simplicialTopCells R, diam (simplicialTopCellHull R t) ≤ Bdiam * H ∧
          r₀ * H ≤ physicalInradius (simplicialTopCellHull R t)) →
        GridCutCellHeightBounds R v H δ Bheight →
        ∃ L : Complex (E d), IsOpen (gridNegativeSet R v) ∧
          L.space = closure (gridNegativeSet R v) ∧ L.faces.Finite ∧
          (∀ s ∈ L.faces, interior (convexHull ℝ (s : Set (E d))) ⊆ gridNegativeSet R v) ∧
          (∀ x ∈ frontier (gridNegativeSet R v), ∃ s ∈ L.faces,
            x ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ frontier (gridNegativeSet R v)) ∧
          (∀ P ∈ gridAffineCutFaceFamily R v, (restrictComplex L P).space = P) ∧
          ∀ s ∈ L.faces, s.card = d + 1 →
            let T := convexHull ℝ (s : Set (E d))
            (a * H ≤ diam T ∧ diam T ≤ B' * H ∧ a * H ≤ physicalInradius T ∧
              0 < physicalInradius T ∧ diam T / physicalInradius T ≤ κ) ∧
            ∃ t : simplicialTopCells R, T ⊆ gridAffineCutCell R v t := by
  obtain ⟨a, B', κ, ha, hB', hκ, hUniform⟩ :=
    exists_uniform_physical_cut_centroid_geometry d Bdiam r₀ δ Bheight hBdiam hr₀ hδ hδB
  refine ⟨a, B', κ, ha, hB', hκ, ?_⟩
  intro H hH R hR b hspace v hnz hInside hGrid hHeight
  obtain ⟨L, hLspace, hLf, hLinside, hLfront, hLcover, hLflags⟩ :=
    exists_gridAffineCut_centroidTriangulation R hR b hspace v hnz hInside
  refine ⟨L, gridNegativeSet_isOpen R hR b hspace v hInside, hLspace, hLf,
    hLinside, hLfront, hLcover, ?_⟩
  intro s hs hcard
  obtain ⟨t, G, hStrict, hG, hImage⟩ := hLflags s hs hcard
  have htne : (gridAffineCutCell R v t).Nonempty := ((hG 0).1).mono (hG 0).2.1.subset
  have hHull : convexHull ℝ (range (physicalTopCellBasis R t)) = simplicialTopCellHull R t := by
    rw [range_physicalTopCellBasis]
    rfl
  have hDiam : diam (convexHull ℝ (range (physicalTopCellBasis R t))) ≤ Bdiam * H := by
    rw [hHull]
    exact (hGrid t).1
  have hRadius : r₀ * H ≤ physicalInradius (convexHull ℝ (range (physicalTopCellBasis R t))) := by
    rw [hHull]
    exact (hGrid t).2
  have hExp := fun j => (hG j).2.1
  have hCutBody := gridAffineCutCell_eq_affineCutBody R v t
  simp only [hCutBody] at hExp
  have hBounds := (hUniform H hH (physicalTopCellBasis R t) hDiam hRadius).2
    (gridCutHeightTuple R v t) (hHeight t htne) G hStrict (fun j => (hG j).1) hExp
  dsimp only at hBounds
  rw [hImage] at hBounds
  refine ⟨hBounds, t, ?_⟩
  obtain ⟨V, hV⟩ := gridAffineCutCell_finite_hull R v t
  apply convexHull_min _ (hV ▸ convex_convexHull ℝ (V : Set (E d)))
  intro x hx
  rw [← hImage] at hx
  obtain ⟨j, rfl⟩ := hx
  have hCell : G j ∈ gridAffineCutFaceFamily R v :=
    ⟨(hG j).1, gridAffineCutCell R v t, mem_range_self t, (hG j).2.1⟩
  exact (hG j).2.1.subset (intrinsicInterior_subset (gridCutFace_center_mem_intrinsicInterior R v hnz hCell))

end RitzMain.Geometry.SmoothCut
