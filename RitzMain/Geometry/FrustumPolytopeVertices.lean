import RitzMain.Geometry.PolytopeAnnulusCover

/-!
Explicit finite vertex hulls for every constructed frustum cell.
The new vertices are the two actual scaled copies of the original vertices
lying on the supporting face. No rational-coordinate assumption is used.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def faceFrustumVertices (V : Finset E) (G : Set E) (a b : ℝ) : Finset E := by
  classical
  exact (V.filter (fun x => x ∈ G)).image (fun x => a • x) ∪
    (V.filter (fun x => x ∈ G)).image (fun x => b • x)

theorem coe_faceFrustumVertices (V : Finset E) (G : Set E) (a b : ℝ) :
    (faceFrustumVertices V G a b : Set E) =
      a • ((V : Set E) ∩ G) ∪ b • ((V : Set E) ∩ G) := by
  classical
  ext z
  simp [faceFrustumVertices, mem_smul_set]

theorem radialFrustum_eq_finite_vertex_hull (V : Finset E) {G : Set E}
    (hG : IsExposed ℝ (convexHull ℝ (V : Set E)) G)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    radialFrustum a b G = convexHull ℝ (faceFrustumVertices V G a b : Set E) := by
  have has : a • G = convexHull ℝ (a • ((V : Set E) ∩ G)) := by
    rw [convexHull_smul, ← exposed_face_eq_convexHull_vertices V hG]
  have hbs : b • G = convexHull ℝ (b • ((V : Set E) ∩ G)) := by
    rw [convexHull_smul, ← exposed_face_eq_convexHull_vertices V hG]
  calc
    _ = convexHull ℝ (a • G ∪ b • G) :=
      exposed_radialFrustum_eq_convexHull (convex_convexHull ℝ _) hG ha hab
    _ = convexHull ℝ (convexHull ℝ (a • ((V : Set E) ∩ G)) ∪
        convexHull ℝ (b • ((V : Set E) ∩ G))) :=
      congrArg (convexHull ℝ) (congrArg₂ Set.union has hbs)
    _ = convexHull ℝ (a • ((V : Set E) ∩ G) ∪ b • ((V : Set E) ∩ G)) := by
      rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
    _ = _ := congrArg (convexHull ℝ) (coe_faceFrustumVertices V G a b).symm

theorem polytopeFrustumCells_finite_vertex_hull (V : Finset E) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) {W : Set E} (hW : W ∈ polytopeFrustumCells V a b) :
    ∃ U : Finset E, convexHull ℝ (U : Set E) = W := by
  obtain ⟨G, hG, rfl⟩ := hW
  exact ⟨faceFrustumVertices V G a b, (radialFrustum_eq_finite_vertex_hull V hG.2.2 ha hab).symm⟩

end RitzMain.Geometry.Collar
