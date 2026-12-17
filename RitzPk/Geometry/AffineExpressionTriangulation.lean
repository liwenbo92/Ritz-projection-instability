import RitzPk.Geometry.FiniteAffineExpressions
import RitzMain.Geometry.MiddleArrangementCover

noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineExpressions
open Set RitzMain.Geometry.Collar
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_arrangement_triangulation (C : Set (Set E)) (hC : C.Finite)
    (hne : ∀ F∈C,F.Nonempty) (hpoly : ∀ F∈C,∃ V : Finset E,convexHull ℝ (V:Set E)=F)
    (hinter : ∀ F∈C,∀ G∈C,IsExposed ℝ F (F∩G) ∧ IsExposed ℝ G (F∩G)) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space=⋃₀ C ∧ L.faces.Finite ∧
      (∀ F∈C,(restrictComplex L F).space=F) ∧
      (∀ s∈L.faces,∃ F∈C,convexHull ℝ (s:Set E) ⊆ F) := by
  obtain ⟨L,hspace,hfinite,_hempty,hcell,hsub⟩ :=
    exists_prescribed_polytopal_triangulation (polytopalFaceClosure C) ∅ (empty_subset _)
      (fun _ hF=>hF.1) (fun _ hF=>polytopalFaceClosure_finite_vertex_hull hpoly hF)
      (fun _ hF _ hG=>polytopalFaceClosure_inter_isExposed hpoly hinter hF hG)
      (fun _ hF _ hFG hne=>polytopalFaceClosure_closed_under_subfaces hpoly hF hFG hne)
      (fun _ hF=>hF.elim) (⊥ : _root_.Geometry.SimplicialComplex ℝ E)
      (by simp only [_root_.Geometry.SimplicialComplex.space_bot,sUnion_empty])
      finite_empty (fun _ hs=>hs.elim) (finite_polytopalFaceClosure hC hpoly)
  refine ⟨L,hspace.trans (sUnion_polytopalFaceClosure C),hfinite,?_,?_⟩
  · intro F hF
    exact hcell F (original_mem_polytopalFaceClosure hF (hne F hF))
  · intro s hs
    obtain ⟨G,hG,hsG⟩:=hsub s hs
    obtain ⟨F,hF,hGF⟩:=polytopalFaceClosure_subset_original hG
    obtain ⟨V,hV⟩:=hpoly F hF
    refine ⟨F,hF,convexHull_min (hsG.trans hGF) ?_⟩
    rw [← hV]; exact convex_convexHull ℝ _

end RitzPk.AffineExpressions
