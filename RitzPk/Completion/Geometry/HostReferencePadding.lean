import RitzPk.Completion.Geometry.HostAffineMesh
import RitzPk.Completion.Geometry.HostReferenceBounds
import RitzPk.Completion.Geometry.HostContractedChart

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostPadding : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

private theorem translated_scalar_map (p x : E d) {δ : ℝ} (hδ : 0<δ) :
    referenceTranslation p (scalarBoundaryMap δ (referenceTranslation (-p) x))=
      innerHomothety p δ hδ x := by
  rw [referenceTranslation_apply,innerHomothety_apply,referenceTranslation_apply]
  change p+δ • (-p+x)=p+δ • (x-p)
  congr 2
  abel

private theorem translated_scalar_face (p : E d) {δ : ℝ} (hδ : 0<δ)
    (s : Finset (E d)) :
    ((s.image (referenceTranslation (-p)).toAffineMap).image
      (scalarBoundaryMap δ)).image (referenceTranslation p).toAffineMap=
      s.image (innerHomothety p δ hδ).toAffineMap := by
  rw [Finset.image_image,Finset.image_image]
  congr 1
  funext x
  exact translated_scalar_map p x hδ

/-- A single fixed reference collar works for every later complete core
with the supplied whole boundary trace. The minimum is the actual mesh
minimum and retains both the scaled old-core and fixed-collar terms. -/
theorem reference_padding_exists (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (V : Finset (E d)) (B : BoundaryFittedMesh Q)
    (hspace : B.complex.space=convexHull ℝ (V:Set (E d)))
    (hQ : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))))
    (p : E d) (hp : p∈(Q:Set (E d))) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ a κC : ℝ, 0<a ∧ 0<κC ∧
      ∀ R : BoundaryFittedMesh Q,
      traceFaceSets R (frontier (Q:Set (E d)))=
        traceFaceSets B (frontier (Q:Set (E d))) →
      ∃ F : BoundaryFittedMesh Q,
        traceFaceSets F (frontier (Q:Set (E d)))=
          traceFaceSets B (frontier (Q:Set (E d))) ∧
        (∀ s∈R.complex.faces, s.image (innerHomothety p δ hδ).toAffineMap∈F.complex.faces) ∧
        (∀ s∈F.complex.faces,
          (∃ t∈R.complex.faces, s=t.image (innerHomothety p δ hδ).toAffineMap) ∨
          Disjoint (convexHull ℝ (s:Set (E d)))
            (innerHomothety p δ hδ '' (Q:Set (E d)))) ∧
        (∀ κR : ℝ, R.ShapeBound κR →
          min (δ*R.minDiameter) a≤F.minDiameter ∧ F.ShapeBound (max κR κC)) := by
  let T := referenceTranslation (-p)
  let S := referenceTranslation p
  let Q₀ := referenceAffineOpen T Q
  let B₀ := referenceAffineMesh T B
  let V₀ := V.image T.toAffineMap
  have hP₀ : convexHull ℝ (V₀:Set (E d))=T '' convexHull ℝ (V:Set (E d)) :=
    convexHull_finset_affineImage T.toAffineMap V
  have hspace₀ : B₀.complex.space=convexHull ℝ (V₀:Set (E d)) := by
    rw [referenceAffineMesh_space,hspace,← hP₀]
  have hQ₀ : (Q₀:Set (E d))=interior (convexHull ℝ (V₀:Set (E d))) := by
    change T '' (Q:Set (E d))=_
    rw [hP₀,hQ]
    exact T.toHomeomorphOfFiniteDimensional.image_interior _
  have h0 : (0:E d)∈interior (convexHull ℝ (V₀:Set (E d))) := by
    rw [← hQ₀]
    exact ⟨p,hp,by simp only [T,referenceTranslation_apply,neg_add_cancel]⟩
  have hback : S '' (Q₀:Set (E d))=(Q:Set (E d)) :=
    referenceTranslation_inverse_image p _
  have hne : (Q:Set (E d)).Nonempty := ⟨p,hp⟩
  have hne₀ : (Q₀:Set (E d)).Nonempty := hne.image T
  obtain ⟨C,hCspace,hCfinite,hCinner,hCouter⟩ :=
    exists_centered_reference_collar V₀ h0 B₀ hspace₀ hδ hδ1
  obtain ⟨a,κC,ha,hκC,hCmin,hCshape⟩ := fixed_collar_minimum_shape hd b C hCfinite
  refine ⟨a,κC,ha,hκC,?_⟩
  intro R htrace
  let R₀ := referenceAffineMesh T R
  have htrace₀ : traceFaceSets R₀ (frontier (Q₀:Set (E d)))=
      traceFaceSets B₀ (frontier (Q₀:Set (E d))) := by
    change traceFaceSets (referenceAffineMesh T R) (frontier (T '' (Q:Set (E d))))=
      traceFaceSets (referenceAffineMesh T B) (frontier (T '' (Q:Set (E d))))
    have hfront : T '' frontier (Q:Set (E d)) = frontier (T '' (Q:Set (E d))) :=
      T.toHomeomorphOfFiniteDimensional.image_frontier _
    rw [← hfront,referenceAffineMesh_trace,
      referenceAffineMesh_trace,htrace]
  let F₀ := centeredCoreFillingMesh V₀ h0 B₀ hspace₀ hQ₀ δ hδ hδ1
    C hCspace hCfinite hCinner hCouter R₀ htrace₀
  let F := referenceAffineMeshOn S F₀ hback
  have hF₀trace : traceFaceSets F₀ (frontier (Q₀:Set (E d)))=
      traceFaceSets B₀ (frontier (Q₀:Set (E d))) :=
    centeredCoreFilling_trace V₀ h0 B₀ hspace₀ hQ₀ δ hδ hδ1
      C hCspace hCfinite hCinner hCouter R₀ htrace₀
  have hfaces₀ : F₀.complex.faces=
      (scalarBoundaryComplex R₀.complex δ hδ.ne').faces∪C.faces := rfl
  refine ⟨F,?_,?_,?_,?_⟩
  · have hfront : S '' frontier (Q₀:Set (E d))=frontier (Q:Set (E d)) := by
      rw [← hback]
      exact S.toHomeomorphOfFiniteDimensional.image_frontier _
    change traceFaceSets (referenceAffineMesh S F₀) (frontier (Q:Set (E d)))=_
    rw [← hfront,referenceAffineMesh_trace,hF₀trace]
    have hfront₀ : frontier (Q₀:Set (E d))=T '' frontier (Q:Set (E d)) :=
      (T.toHomeomorphOfFiniteDimensional.image_frontier _).symm
    rw [hfront₀,referenceAffineMesh_trace,Set.image_image]
    have he : (fun X:Set (E d) => S '' (T '' X))=id := by
      funext X
      exact referenceTranslation_inverse_image p X
    change ((fun X:Set (E d) => S '' (T '' X)) '' traceFaceSets B (frontier (Q:Set (E d))))=_
    rw [he,Set.image_id]
    exact congrArg (traceFaceSets B) (referenceTranslation_inverse_image p _).symm
  · intro s hs
    have hs₀ : s.image T.toAffineMap∈R₀.complex.faces :=
      simplicialComplexAffineImage_image_face R.complex T.toAffineMap T.injective hs
    have hsδ : (s.image T.toAffineMap).image (scalarBoundaryMap δ)∈F₀.complex.faces := by
      rw [hfaces₀]
      exact Or.inl ((scalarBoundaryComplex_mem_faces R₀.complex δ hδ.ne' _).mpr ⟨_,hs₀,rfl⟩)
    have hout := simplicialComplexAffineImage_image_face F₀.complex S.toAffineMap S.injective hsδ
    change ((s.image (referenceTranslation (-p)).toAffineMap).image
      (scalarBoundaryMap δ)).image (referenceTranslation p).toAffineMap∈F.complex.faces at hout
    rwa [translated_scalar_face p hδ s] at hout
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces
      F₀.complex S.toAffineMap S.injective s).mp hs
    rw [hfaces₀] at ht
    rcases ht with ht | ht
    · obtain ⟨t₀,ht₀,rfl⟩ := (scalarBoundaryComplex_mem_faces R₀.complex δ hδ.ne' t).mp ht
      obtain ⟨r,hr,rfl⟩ := (simplicialComplexAffineImage_mem_faces
        R.complex T.toAffineMap T.injective t₀).mp ht₀
      exact Or.inl ⟨r,hr,translated_scalar_face p hδ r⟩
    · apply Or.inr
      rw [convexHull_finset_affineImage]
      apply Set.disjoint_left.mpr
      rintro x ⟨y,hy,rfl⟩ ⟨q,hq,he⟩
      have hyC := C.convexHull_subset_space ht hy
      rw [hCspace] at hyC
      have he' : S (scalarBoundaryMap δ (T q))=S y := by
        rw [translated_scalar_map p q hδ]
        exact he
      have hyδ : y=δ • T q := (S.injective he').symm
      apply hyC.2
      rw [hyδ,interior_smul₀ hδ.ne']
      exact ⟨T q,hQ₀ ▸ (show T q∈(Q₀:Set (E d)) from ⟨q,hq,rfl⟩),rfl⟩
  · intro κR hRshape
    have hRshape₀ : R₀.ShapeBound κR := referenceTranslation_shape (-p) R hRshape
    have hb := fitted_reference_minimum_shape R₀ F₀ hne₀ C hδ
      hRshape₀ hCmin hCshape hfaces₀
    have hRmin : R₀.minDiameter=R.minDiameter := referenceTranslation_minimum (-p) R hne
    have hFmin : F.minDiameter=F₀.minDiameter := referenceTranslation_minimum p F₀ hne₀
    refine ⟨?_,?_⟩
    · rw [hFmin,← hRmin]
      exact hb.1
    · exact referenceTranslation_shape p F₀ hb.2

end RitzPk.Completion.Geometry.Host
