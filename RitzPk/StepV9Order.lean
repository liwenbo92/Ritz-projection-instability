import RitzPk.Completion.Geometry.ReturnOrder
import RitzPk.Completion.Public.AvailableHostFaceRestriction
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentReference.ReturnOrder
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry Set
open FixedChart (physicalVertex physicalVertex_injective reference_vertex_mem)
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
  {R : FixedRealization D} (O : PersistentReference.Order R.mesh)
  (S : PersistentFixed.RawSubdivision R)

theorem sorted_copy (t : Fin S.mesh.n) (A : Fin (d+1) → E d)
    (h : (S.mesh.T t).refCell = convexHull ℝ (range A))
    (hA : StrictMono (referenceHeight R.mesh O (S.parent t) ∘ A)) :
    ∀ j, orderedReferenceBasis S.mesh (order O S) t j = A j := by
  have he : range (S.mesh.vertices t) = range A := by
    have hv (j : Fin (d+1)) : ∃ i, A i = S.mesh.vertices t j := by
      change S.mesh.vertices t j ∈ range A
      apply extremePoints_convexHull_subset (𝕜 := ℝ)
      rw [← h,S.mesh.refSimplex]
      have hx := RitzPk.Completion.Public.AvailableHost.basis_vertex_extreme_in_face
        (FixedChart.referenceBasis S.mesh t) Finset.univ j (Finset.mem_univ j)
      rw [Finset.coe_univ,image_univ] at hx
      exact hx
    choose e he using hv
    have hi : Function.Injective e := by
      intro a b hab
      apply (S.mesh.independent t).injective
      rw [← he,← he,hab]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,he i⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp hi) j
      exact ⟨i,(he i).symm⟩
  let p := S.parent t
  let H := referenceHeight R.mesh O p
  let g := (order O S).rank ∘ (S.mesh.T t).forward
  have hV (i : Fin (d+1)) : ∃ a, S.mesh.vertices t a = A i :=
    he.symm.subset (mem_range_self i)
  have hp (i : Fin (d+1)) : height R O ((S.mesh.T t).forward (A i)) = H (A i) := by
    obtain ⟨a,ha⟩ := hV i
    rw [S.forward_eq t]
    exact height_pullback R O p (S.referenceInto t (ha ▸ reference_vertex_mem S.mesh t a))
  have hnew : StrictMono (g ∘ A) := by
    intro i j hij
    change (order O S).rank ((S.mesh.T t).forward (A i)) <
      (order O S).rank ((S.mesh.T t).forward (A j))
    apply strict O S
    · obtain ⟨a,ha⟩ := hV i
      rw [← ha]
      exact mem_finiteVertexUnion (physicalVertex S.mesh) t a
    · rw [hp,hp]
      exact hA hij
  have hsorted : StrictMono (g ∘ orderedReferenceBasis S.mesh (order O S) t) := by
    intro i j hij
    change (order O S).rank ((S.mesh.T t).forward
      (orderedReferenceBasis S.mesh (order O S) t i)) < (order O S).rank
        ((S.mesh.T t).forward (orderedReferenceBasis S.mesh (order O S) t j))
    rw [orderedReferenceBasis_apply,orderedReferenceBasis_apply]
    exact (order O S).strictMono t hij
  have h := ordered_vertices_unique g _ _ hsorted hnew
    ((orderedReferenceBasis_range S.mesh (order O S) t).trans he)
  exact congrFun h

end RitzPk.Completion.Geometry.PersistentReference.ReturnOrder
