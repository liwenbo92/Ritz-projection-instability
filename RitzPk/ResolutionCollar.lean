import RitzPk.Completion.Geometry.SuppliedFamilyTransitionGeometry

/-!
# Recover the actual collar scale on every non-core top cell

This version of the two-template construction retains the estimate for
individual collar simplices before taking the global minimum. In
particular their scale is independent of the core's resolution.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal

variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open scoped Pointwise
local instance (priority := high) decEqResolutionCollar : DecidableEq (E d) :=
  fun a b => Classical.propDecidable (a=b)

private theorem transition_reference_closure (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull q)) :
    closure (Q:Set (E d))=affineBasisHull q := by
  rw [hQ]
  exact Set.Subset.antisymm
    (closure_minimal interior_subset (affineBasisHull_isCompact q).isClosed)
    (affineBasisHull_subset_closure_interior q)

private theorem transition_scaled_translate (p x : E d) {δ : ℝ} (hδ : 0<δ) :
    Host.referenceTranslation p
      (scalarBoundaryMap δ (Host.referenceTranslation (-p) x))=
      Host.innerHomothety p δ hδ x := by
  rw [Host.referenceTranslation_apply,Host.innerHomothety_apply,Host.referenceTranslation_apply]
  change p+δ • (-p+x)=p+δ • (x-p)
  congr 2
  abel

private theorem transition_scaled_face (p : E d) {δ : ℝ} (hδ : 0<δ)
    (s : Finset (E d)) :
    ((s.image (Host.referenceTranslation (-p)).toAffineMap).image
      (scalarBoundaryMap δ)).image (Host.referenceTranslation p).toAffineMap=
      s.image (Host.innerHomothety p δ hδ).toAffineMap := by
  rw [Finset.image_image,Finset.image_image]
  congr 1
  funext x
  exact transition_scaled_translate p x hδ

/-- Translate the genuinely different templates together, then return
the actual filling to Q. Its outer trace is Bouter, while every later
core is required only to have the original Binner trace. -/
theorem translated (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (V : Finset (E d))
    (Binner Bouter : BoundaryFittedMesh Q)
    (hinnerSpace : Binner.complex.space=convexHull ℝ (V:Set (E d)))
    (houterSpace : Bouter.complex.space=convexHull ℝ (V:Set (E d)))
    (hQ : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))))
    (p : E d) (hp : p∈(Q:Set (E d))) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ a κC : ℝ, 0<a ∧ 0<κC ∧
      ∀ R : BoundaryFittedMesh Q,
        traceFaceSets R (frontier (Q:Set (E d)))=
          traceFaceSets Binner (frontier (Q:Set (E d))) →
        ∃ F : BoundaryFittedMesh Q,
          traceFaceSets F (frontier (Q:Set (E d)))=
            traceFaceSets Bouter (frontier (Q:Set (E d))) ∧
          (∀ s∈R.complex.faces,
            s.image (Host.innerHomothety p δ hδ).toAffineMap∈F.complex.faces) ∧
          (∀ s∈F.complex.faces,
            (∃ t∈R.complex.faces,s=t.image (Host.innerHomothety p δ hδ).toAffineMap) ∨
            Disjoint (convexHull ℝ (s:Set (E d)))
              (Host.innerHomothety p δ hδ '' (Q:Set (E d))) ∧
            (s.card = d+1 → a ≤ diam (convexHull ℝ (s : Set (E d))))) ∧
          (∀ κR : ℝ, R.ShapeBound κR →
            min (δ*R.minDiameter) a≤F.minDiameter ∧ F.ShapeBound (max κR κC)) := by
  let T := Host.referenceTranslation (-p)
  let S := Host.referenceTranslation p
  let Q₀ := Host.referenceAffineOpen T Q
  let Bi := Host.referenceAffineMesh T Binner
  let Bo := Host.referenceAffineMesh T Bouter
  let V₀ := V.image T.toAffineMap
  have hP₀ : convexHull ℝ (V₀:Set (E d))=T '' convexHull ℝ (V:Set (E d)) :=
    convexHull_finset_affineImage T.toAffineMap V
  have hiSpace : Bi.complex.space=convexHull ℝ (V₀:Set (E d)) := by
    rw [Host.referenceAffineMesh_space,hinnerSpace,← hP₀]
  have hoSpace : Bo.complex.space=convexHull ℝ (V₀:Set (E d)) := by
    rw [Host.referenceAffineMesh_space,houterSpace,← hP₀]
  have hQ₀ : (Q₀:Set (E d))=interior (convexHull ℝ (V₀:Set (E d))) := by
    change T '' (Q:Set (E d))=_
    rw [hP₀,hQ]
    exact T.toContinuousAffineEquiv.toHomeomorph.image_interior _
  have h0 : (0:E d)∈interior (convexHull ℝ (V₀:Set (E d))) := by
    rw [← hQ₀]
    exact ⟨p,hp,by simp only [T,Host.referenceTranslation_apply,neg_add_cancel]⟩
  have hback : S '' (Q₀:Set (E d))=(Q:Set (E d)) :=
    Host.referenceTranslation_inverse_image p _
  have hne : (Q:Set (E d)).Nonempty := ⟨p,hp⟩
  have hne₀ : (Q₀:Set (E d)).Nonempty := hne.image T
  obtain ⟨C,a,κC,ha,hκC,hCspace,hCfinite,hCinner,hCouter,hCmin,hCshape⟩ :=
    Host.exists_centered_two_template_collar_bounds hd b V₀ h0 Bi Bo hiSpace hoSpace hδ hδ1
  refine ⟨a,κC,ha,hκC,?_⟩
  intro R htrace
  let R₀ := Host.referenceAffineMesh T R
  have htrace₀ : traceFaceSets R₀ (frontier (Q₀:Set (E d)))=
      traceFaceSets Bi (frontier (Q₀:Set (E d))) := by
    change traceFaceSets (Host.referenceAffineMesh T R) (frontier (T '' (Q:Set (E d))))=
      traceFaceSets (Host.referenceAffineMesh T Binner) (frontier (T '' (Q:Set (E d))))
    have hfront : T '' frontier (Q:Set (E d)) = frontier (T '' (Q:Set (E d))) :=
      T.toContinuousAffineEquiv.toHomeomorph.image_frontier _
    rw [← hfront,Host.referenceAffineMesh_trace,
      Host.referenceAffineMesh_trace,htrace]
  let F₀ := Host.centeredTwoTemplateFillingMesh V₀ h0 Bi Bo hiSpace hoSpace hQ₀ δ hδ hδ1
    C hCspace hCfinite hCinner hCouter R₀ htrace₀
  let F := Host.referenceAffineMeshOn S F₀ hback
  have hFtrace : traceFaceSets F₀ (frontier (Q₀:Set (E d)))=
      traceFaceSets Bo (frontier (Q₀:Set (E d))) :=
    Host.centeredTwoTemplateFilling_trace V₀ h0 Bi Bo hiSpace hoSpace hQ₀ δ hδ hδ1
      C hCspace hCfinite hCinner hCouter R₀ htrace₀
  have hfaces : F₀.complex.faces=(scalarBoundaryComplex R₀.complex δ hδ.ne').faces∪C.faces := rfl
  refine ⟨F,?_,?_,?_,?_⟩
  · have hfront : S '' frontier (Q₀:Set (E d))=frontier (Q:Set (E d)) := by
      rw [← hback]
      exact S.toContinuousAffineEquiv.toHomeomorph.image_frontier _
    change traceFaceSets (Host.referenceAffineMesh S F₀) (frontier (Q:Set (E d)))=_
    rw [← hfront,Host.referenceAffineMesh_trace,hFtrace]
    have hfront₀ : frontier (Q₀:Set (E d))=T '' frontier (Q:Set (E d)) :=
      (T.toContinuousAffineEquiv.toHomeomorph.image_frontier _).symm
    rw [hfront₀,Host.referenceAffineMesh_trace,Set.image_image]
    have he : (fun X:Set (E d) => S '' (T '' X))=id := by
      funext X
      exact Host.referenceTranslation_inverse_image p X
    change ((fun X:Set (E d) => S '' (T '' X)) ''
      traceFaceSets Bouter (frontier (Q:Set (E d))))=_
    rw [he,Set.image_id]
    exact congrArg (traceFaceSets Bouter) (Host.referenceTranslation_inverse_image p _).symm
  · intro s hs
    have hs₀ : s.image T.toAffineMap∈R₀.complex.faces :=
      simplicialComplexAffineImage_image_face R.complex T.toAffineMap T.injective hs
    have hsδ : (s.image T.toAffineMap).image (scalarBoundaryMap δ)∈F₀.complex.faces := by
      rw [hfaces]
      exact Or.inl ((scalarBoundaryComplex_mem_faces R₀.complex δ hδ.ne' _).mpr ⟨_,hs₀,rfl⟩)
    have hout := simplicialComplexAffineImage_image_face F₀.complex S.toAffineMap S.injective hsδ
    change ((s.image (Host.referenceTranslation (-p)).toAffineMap).image
      (scalarBoundaryMap δ)).image (Host.referenceTranslation p).toAffineMap∈F.complex.faces at hout
    rwa [transition_scaled_face p hδ s] at hout
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces
      F₀.complex S.toAffineMap S.injective s).mp hs
    rw [hfaces] at ht
    rcases ht with ht | ht
    · obtain ⟨t₀,ht₀,rfl⟩ := (scalarBoundaryComplex_mem_faces R₀.complex δ hδ.ne' t).mp ht
      obtain ⟨r,hr,rfl⟩ := (simplicialComplexAffineImage_mem_faces
        R.complex T.toAffineMap T.injective t₀).mp ht₀
      exact Or.inl ⟨r,hr,transition_scaled_face p hδ r⟩
    · apply Or.inr
      refine ⟨?_,?lower⟩
      case lower =>
        intro hc
        rw [Finset.card_image_of_injective _ (show Function.Injective S.toAffineMap from S.injective)] at hc
        rw [convexHull_finset_affineImage]
        exact le_trans (hCmin t ht hc) (Host.referenceTranslation_diameter p _).symm.le
      rw [convexHull_finset_affineImage]
      apply Set.disjoint_left.mpr
      rintro x ⟨y,hy,rfl⟩ ⟨q,hq,he⟩
      have hyC := C.convexHull_subset_space ht hy
      rw [hCspace] at hyC
      have he' : S (scalarBoundaryMap δ (T q))=S y := by
        rw [transition_scaled_translate p q hδ]
        exact he
      have hyδ : y=δ • T q := (S.injective he').symm
      apply hyC.2
      rw [hyδ,interior_smul₀ hδ.ne']
      exact ⟨T q,hQ₀ ▸ (show T q∈(Q₀:Set (E d)) from ⟨q,hq,rfl⟩),rfl⟩
  · intro κR hRshape
    have hRshape₀ : R₀.ShapeBound κR := Host.referenceTranslation_shape (-p) R hRshape
    have hb := Host.centeredTwoTemplateFilling_minimum_shape V₀ h0 Bi Bo hiSpace hoSpace
      hQ₀ δ hδ hδ1 C hCspace hCfinite hCinner hCouter R₀ htrace₀ hne₀ hRshape₀ hCmin hCshape
    have hRmin : R₀.minDiameter=R.minDiameter := Host.referenceTranslation_minimum (-p) R hne
    have hFmin : F.minDiameter=F₀.minDiameter := Host.referenceTranslation_minimum p F₀ hne₀
    refine ⟨?_,?_⟩
    · rw [hFmin,← hRmin]
      exact hb.1
    · exact Host.referenceTranslation_shape p F₀ hb.2

/-- The canonical template may have subdivided boundary faces. This
actual collar makes every original whole outer simplex face a face of
the new filling, without imposing that property on the canonical core. -/
theorem unsplit (hd : 0<d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (Binner : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    (p : E d) (hp : p∈(Q:Set (E d))) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ a κC : ℝ, 0<a ∧ 0<κC ∧
      ∀ R : BoundaryFittedMesh Q,
        traceFaceSets R (frontier (Q:Set (E d)))=
          traceFaceSets Binner (frontier (Q:Set (E d))) →
        ∃ F : BoundaryFittedMesh Q,
          simplexBoundaryComplex q≤F.complex ∧
          (∀ s∈R.complex.faces,
            s.image (Host.innerHomothety p δ hδ).toAffineMap∈F.complex.faces) ∧
          (∀ s∈F.complex.faces,
            (∃ t∈R.complex.faces,s=t.image (Host.innerHomothety p δ hδ).toAffineMap) ∨
            Disjoint (convexHull ℝ (s:Set (E d)))
              (Host.innerHomothety p δ hδ '' (Q:Set (E d))) ∧
            (s.card = d+1 → a ≤ diam (convexHull ℝ (s : Set (E d))))) ∧
          (∀ κR : ℝ, R.ShapeBound κR →
            min (δ*R.minDiameter) a≤F.minDiameter ∧ F.ShapeBound (max κR κC)) := by
  let V : Finset (E d) := Finset.univ.image q
  let Bouter := unsplitReferenceTemplate q hQ
  have hV : convexHull ℝ (V:Set (E d))=affineBasisHull q := by
    simp only [V,Finset.coe_image,Finset.coe_univ,image_univ,affineBasisHull]
  have hi : Binner.complex.space=convexHull ℝ (V:Set (E d)) := by
    rw [Binner.carrier_eq,hV,transition_reference_closure q hQ]
  have ho : Bouter.complex.space=convexHull ℝ (V:Set (E d)) := by
    rw [Bouter.carrier_eq,hV,transition_reference_closure q hQ]
  have hQV : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))) := by
    rw [hV]
    exact hQ
  obtain ⟨a,κC,ha,hκC,hfill⟩ := translated hd q V
    Binner Bouter hi ho hQV p hp hδ hδ1
  refine ⟨a,κC,ha,hκC,?_⟩
  intro R htrace
  obtain ⟨F,houter,hcore,hexterior,hbounds⟩ := hfill R htrace
  exact ⟨F,unsplit_boundary_le_of_trace q hQ F houter,hcore,hexterior,hbounds⟩

end RitzPk.Resolution
