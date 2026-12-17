import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
Actual injective affine transport of geometric simplicial complexes.

Faces are literal finite images of the original faces. Their independence,
downward closure and geometric gluing are proved from the original complex
and injectivity of the actual affine map. Different face dimensions and a
larger target ambient module are allowed; no full ambient affine basis or
transported-compatibility oracle is supplied. No energy assertion is made.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry
open scoped Classical
noncomputable section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Actual finite vertex images of independent simplices are independent. -/
theorem affineIndependent_finset_affineImage (f : E →ᵃ[ℝ] F) (hf : Function.Injective f)
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    AffineIndependent ℝ ((↑) : {y : F // y ∈ s.image f} → F) := by
  have hr := (hs.map' f hf).range
  apply hr.mono
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨⟨x, hx⟩, rfl⟩

theorem convexHull_finset_affineImage (f : E →ᵃ[ℝ] F) (s : Finset E) :
    convexHull ℝ (s.image f : Set F) = f '' convexHull ℝ (s : Set E) := by
  rw [Finset.coe_image, f.image_convexHull]

/-- Construct the actual transported complex, proving all structure fields. -/
def simplicialComplexAffineImage (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : _root_.Geometry.SimplicialComplex ℝ F := by
  refine {
    faces := (fun s : Finset E => s.image f) '' K.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro t ⟨s, hs, rfl⟩
    refine ⟨(_root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hs).image f, ?_⟩
    intro u hus hune
    obtain ⟨v, hvs, hvu⟩ := Finset.subset_image_iff.mp hus
    have hvne : v.Nonempty := by
      obtain ⟨y, hy⟩ := hune
      have hy' : y ∈ v.image f := by rw [hvu]; exact hy
      obtain ⟨x, hx, _hfx⟩ := Finset.mem_image.mp hy'
      exact ⟨x, hx⟩
    exact ⟨v, K.down_closed hs hvs hvne, hvu⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact affineIndependent_finset_affineImage f hf (K.indep hs)
  · intro s t hs ht
    obtain ⟨u, hu, rfl⟩ := hs
    obtain ⟨v, hv, rfl⟩ := ht
    have hEq : convexHull ℝ (u.image f : Set F) ∩ convexHull ℝ (v.image f : Set F) =
        convexHull ℝ ((u.image f : Set F) ∩ (v.image f : Set F)) := by
      calc
        _ = f '' (convexHull ℝ (u : Set E) ∩ convexHull ℝ (v : Set E)) := by
          rw [Set.image_inter hf, f.image_convexHull, f.image_convexHull]
          simp only [Finset.coe_image]
        _ = f '' convexHull ℝ ((u : Set E) ∩ (v : Set E)) :=
          congrArg (fun S : Set E => f '' S) (K.convexHull_inter_convexHull hu hv)
        _ = convexHull ℝ (f '' ((u : Set E) ∩ (v : Set E))) := f.image_convexHull _
        _ = _ := by simp only [Finset.coe_image, Set.image_inter hf]
    exact hEq.subset

@[simp] theorem simplicialComplexAffineImage_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    (simplicialComplexAffineImage K f hf).faces = (fun s : Finset E => s.image f) '' K.faces := rfl

theorem simplicialComplexAffineImage_mem_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (t : Finset F) :
    t ∈ (simplicialComplexAffineImage K f hf).faces ↔
      ∃ s ∈ K.faces, t = s.image f := by
  constructor
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.symm⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨s, hs, hst.symm⟩

theorem simplicialComplexAffineImage_image_face (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) {s : Finset E} (hs : s ∈ K.faces) :
    s.image f ∈ (simplicialComplexAffineImage K f hf).faces :=
  ⟨s, hs, rfl⟩

theorem simplicialComplexAffineImage_image_mem_faces_iff
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : E →ᵃ[ℝ] F)
    (hf : Function.Injective f) (s : Finset E) :
    s.image f ∈ (simplicialComplexAffineImage K f hf).faces ↔ s ∈ K.faces := by
  constructor
  · intro hs
    obtain ⟨t, ht, heq⟩ := (simplicialComplexAffineImage_mem_faces K f hf _).mp hs
    have hst : s = t := Finset.image_injective hf heq
    rw [← hst] at ht
    exact ht
  · exact simplicialComplexAffineImage_image_face K f hf

theorem simplicialComplexAffineImage_space (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    (simplicialComplexAffineImage K f hf).space = f '' K.space := by
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨s, hs, rfl⟩ := (simplicialComplexAffineImage_mem_faces K f hf t).mp ht
    rw [convexHull_finset_affineImage] at hyt
    obtain ⟨x, hxs, hfx⟩ := hyt
    exact ⟨x, _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩, hfx⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    apply _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.image f, simplicialComplexAffineImage_image_face K f hf hs, ?_⟩
    rw [convexHull_finset_affineImage]
    exact ⟨x, hxs, rfl⟩

theorem simplicialComplexAffineImage_finite_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (hK : K.faces.Finite) :
    (simplicialComplexAffineImage K f hf).faces.Finite :=
  hK.image (fun s : Finset E => s.image f)

theorem simplicialComplexAffineImage_vertices (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    (simplicialComplexAffineImage K f hf).vertices = f '' K.vertices := by
  ext y
  constructor
  · intro hy
    rw [_root_.Geometry.SimplicialComplex.vertices_eq] at hy
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨s, hs, rfl⟩ := (simplicialComplexAffineImage_mem_faces K f hf t).mp ht
    obtain ⟨x, hxs, hfx⟩ := Finset.mem_image.mp hyt
    refine ⟨x, ?_, hfx⟩
    rw [_root_.Geometry.SimplicialComplex.vertices_eq]
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hxs⟩
  · rintro ⟨x, hx, rfl⟩
    rw [_root_.Geometry.SimplicialComplex.vertices_eq] at hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    rw [_root_.Geometry.SimplicialComplex.vertices_eq]
    exact Set.mem_iUnion₂.mpr ⟨s.image f, simplicialComplexAffineImage_image_face K f hf hs,
      Finset.mem_image.mpr ⟨x, hxs, rfl⟩⟩

end
end RitzMain.Geometry
