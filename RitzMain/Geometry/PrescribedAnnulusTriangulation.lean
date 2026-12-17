import RitzMain.Geometry.PolytopalTriangulationInduction
import RitzMain.Geometry.PrescribedAnnulusEnds

/-!
The prescribed-end frustum/annulus triangulation theorem.

For the actual finite-vertex polytope, both supplied end complexes are kept
literally. The full finite geometric complex is constructed by the face-rank
induction on the actual face closure of the frusta. Coverage, common-face
compatibility and nondegeneracy belong to its proved structure and outputs.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restrictComplex_vertices (K : _root_.Geometry.SimplicialComplex ℝ E) (S : Set E) :
    (restrictComplex K S).vertices = K.vertices ∩ S := by
  classical
  ext x
  change (({x} : Finset E) ∈ K.faces ∧ (({x} : Finset E) : Set E) ⊆ S) ↔
    (({x} : Finset E) ∈ K.faces ∧ x ∈ S)
  simp only [Finset.coe_singleton, singleton_subset_iff]

/-- Both prescribed end triangulations, including their exact vertex sets,
extend to the actual annulus without end subdivision. The inputs contain no
annular triangulation, cone compatibility or missing local-existence oracle. -/
theorem exists_prescribed_end_annulus_triangulation [FiniteDimensional ℝ E]
    (V : Finset E) (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (Ka Kb : _root_.Geometry.SimplicialComplex ℝ E)
    (hspacea : Ka.space = a • frontier (convexHull ℝ (V : Set E)))
    (hspaceb : Kb.space = b • frontier (convexHull ℝ (V : Set E)))
    (hKa : Ka.faces.Finite) (hKb : Kb.faces.Finite)
    (hsuba : ∀ s ∈ Ka.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      (s : Set E) ⊆ a • G)
    (hsubb : ∀ s ∈ Kb.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      (s : Set E) ⊆ b • G) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = homotheticAnnulus (convexHull ℝ (V : Set E)) a b ∧ L.faces.Finite ∧
      restrictComplex L (a • frontier (convexHull ℝ (V : Set E))) = Ka ∧
      restrictComplex L (b • frontier (convexHull ℝ (V : Set E))) = Kb ∧
      (∀ W ∈ polytopeFrustumCells V a b, (restrictComplex L W).space = W) ∧
      (∀ s ∈ L.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
        (s : Set E) ⊆ radialFrustum a b G) ∧
      L.vertices ∩ (a • frontier (convexHull ℝ (V : Set E))) = Ka.vertices ∧
      L.vertices ∩ (b • frontier (convexHull ℝ (V : Set E))) = Kb.vertices := by
  classical
  let B := prescribedAnnulusEndComplex V a b h0 ha hab Ka Kb hspacea hspaceb
  have hBspace : B.space = ⋃₀ annulusEndCells V a b := by
    rw [sUnion_annulusEndCells V h0 hab.le]
    exact prescribedAnnulusEndComplex_space V a b h0 ha hab Ka Kb hspacea hspaceb
  obtain ⟨L, hLspace, hLfinite, hLend, hLcell, hLsub⟩ :=
    exists_prescribed_polytopal_triangulation (annulusFaceCells V a b) (annulusEndCells V a b)
      (annulusEndCells_subset V a b) (fun _ hF => annulusFaceCells_nonempty V hF)
      (fun _ hF => annulusFaceCells_finite_vertex_hull V ha hab.le hF)
      (fun _ hF _ hG => annulusFaceCells_inter_isExposed V h0 ha hab.le hF hG)
      (fun _ hF _ hFG hne => annulusFaceCells_closed_under_subfaces V ha hab.le hF hFG hne)
      (fun _ hF _ hFG hne => annulusEndCells_closed_under_subfaces V ha hab.le hF hFG hne)
      B hBspace (prescribedAnnulusEndComplex_finite_faces V a b h0 ha hab Ka Kb hspacea hspaceb hKa hKb)
      (prescribedAnnulusEndComplex_faces_subordinate V a b h0 ha hab Ka Kb hspacea hspaceb hsuba hsubb)
      (finite_annulusFaceCells V ha hab.le)
  have hEnd : restrictComplex L (annulusEndRegion V a b) = B := by
    simpa only [sUnion_annulusEndCells V h0 hab.le] using hLend
  have hinner : restrictComplex L (a • frontier (convexHull ℝ (V : Set E))) = Ka := by
    calc
      _ = restrictComplex (restrictComplex L (annulusEndRegion V a b))
          (a • frontier (convexHull ℝ (V : Set E))) :=
        (restrictComplex_nested_of_subset L subset_union_left).symm
      _ = restrictComplex B (a • frontier (convexHull ℝ (V : Set E))) := by rw [hEnd]
      _ = Ka := prescribedAnnulusEndComplex_restrict_inner V a b h0 ha hab Ka Kb hspacea hspaceb
  have houter : restrictComplex L (b • frontier (convexHull ℝ (V : Set E))) = Kb := by
    calc
      _ = restrictComplex (restrictComplex L (annulusEndRegion V a b))
          (b • frontier (convexHull ℝ (V : Set E))) :=
        (restrictComplex_nested_of_subset L subset_union_right).symm
      _ = restrictComplex B (b • frontier (convexHull ℝ (V : Set E))) := by rw [hEnd]
      _ = Kb := prescribedAnnulusEndComplex_restrict_outer V a b h0 ha hab Ka Kb hspacea hspaceb
  refine ⟨L, hLspace.trans (sUnion_annulusFaceCells V h0 ha hab.le), hLfinite, hinner, houter, ?_, ?_, ?_, ?_⟩
  · intro W hW
    exact hLcell W (annulusFaceCells_original_mem V hab.le hW)
  · intro s hs
    obtain ⟨F, hFC, hsF⟩ := hLsub s hs
    obtain ⟨W, hW, hFW⟩ := polytopalFaceClosure_subset_original hFC
    obtain ⟨G, hG, hGW⟩ := hW
    refine ⟨G, hG, ?_⟩
    rw [hGW]
    exact hsF.trans hFW
  · rw [← restrictComplex_vertices, hinner]
  · rw [← restrictComplex_vertices, houter]

end
end RitzMain.Geometry.Collar
