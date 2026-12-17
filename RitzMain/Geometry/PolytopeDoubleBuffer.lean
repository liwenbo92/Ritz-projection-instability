import RitzMain.Geometry.DoubleBufferCollar

/-! The double buffer with the actual original outer polytope. Its middle
outer body is the half-scaled outer hull; the original outer boundary and
all its faces remain literal. -/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_polytope_double_buffer [FiniteDimensional ℝ E]
    (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E)))
    (hfit : (2 : ℝ) • convexHull ℝ (Vp : Set E) ⊆
      interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E)))
    (Kp Kq : _root_.Geometry.SimplicialComplex ℝ E)
    (hKpspace : Kp.space = frontier (convexHull ℝ (Vp : Set E)))
    (hKqspace : Kq.space = frontier (convexHull ℝ (Vq : Set E)))
    (hKp : Kp.faces.Finite) (hKq : Kq.faces.Finite)
    (hsubp : ∀ s ∈ Kp.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set E)),
      (s : Set E) ⊆ G)
    (hsubq : ∀ s ∈ Kq.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vq : Set E)),
      (s : Set E) ⊆ G) :
    ∃ C : _root_.Geometry.SimplicialComplex ℝ E,
      C.space = convexHull ℝ (Vq : Set E) \ interior (convexHull ℝ (Vp : Set E)) ∧
      C.faces.Finite ∧
      restrictComplex C (frontier (convexHull ℝ (Vp : Set E))) = Kp ∧
      restrictComplex C (frontier (convexHull ℝ (Vq : Set E))) = Kq ∧
      Kp ≤ C ∧ Kq ≤ C ∧
      C.vertices ∩ frontier (convexHull ℝ (Vp : Set E)) = Kp.vertices ∧
      C.vertices ∩ frontier (convexHull ℝ (Vq : Set E)) = Kq.vertices := by
  classical
  let W := scaledPolytopeVertices (1 / 2 : ℝ) Vq
  have h0W : (0 : E) ∈ interior (convexHull ℝ (W : Set E)) :=
    zero_mem_interior_scaledPolytopeHull Vq h0q _ (by norm_num)
  have hfitW : (2 : ℝ) • convexHull ℝ (Vp : Set E) ⊆
      interior (convexHull ℝ (W : Set E)) := by
    simpa only [W, convexHull_scaledPolytopeVertices] using hfit
  have hKqW : Kq.space = (2 : ℝ) • frontier (convexHull ℝ (W : Set E)) := by
    rw [two_smul_half_polytope_frontier]
    exact hKqspace
  have hsubqW : ∀ s ∈ Kq.faces,
      ∃ G ∈ properSupportingFaces (convexHull ℝ (W : Set E)), (s : Set E) ⊆ (2 : ℝ) • G := by
    intro s hs
    obtain ⟨G, hG, hsG⟩ := hsubq s hs
    refine ⟨(1 / 2 : ℝ) • G, ?_, ?_⟩
    · simpa only [W, convexHull_scaledPolytopeVertices] using
        smul_mem_properSupportingFaces hG (1 / 2 : ℝ) (by norm_num)
    · rw [two_smul_half_set]
      exact hsG
  have h := exists_double_buffer_collar Vp W h0p h0W hfitW Kp Kq
    hKpspace hKqW hKp hKq hsubp hsubqW
  simpa only [W, two_smul_half_polytope_hull, two_smul_half_polytope_frontier] using h

end
end RitzMain.Geometry.Collar
