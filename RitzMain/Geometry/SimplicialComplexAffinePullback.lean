import RitzMain.Geometry.SimplicialComplexAffineTransport
import Mathlib.Data.Finset.Preimage

/-!
An actual complex lying in an injective affine chart can be lifted to its
coordinate module. The source complex may be lower-dimensional in its ambient
space. No globally injective ambient-to-coordinate projection is postulated.
Faces are exactly the finite sets whose actual affine images are source faces.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry
open scoped Classical
noncomputable section

variable {A E : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup E] [Module ℝ E]

def simplicialComplexAffinePullback (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : A →ᵃ[ℝ] E) (hf : Function.Injective f) : _root_.Geometry.SimplicialComplex ℝ A := by
  classical
  refine {
    faces := {s | s.image f ∈ K.faces}
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · intro s hs
    have hsne : s.Nonempty := Finset.image_nonempty.mp (K.nonempty_of_mem_faces hs)
    exact ⟨hsne, fun t hts htne =>
      K.down_closed hs (Finset.image_subset_image hts) (htne.image f)⟩
  · intro s hs
    let e : s ↪ s.image f := {
      toFun := fun x => ⟨f x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
      inj' := by
        intro x y h
        apply Subtype.ext
        exact hf (congrArg (fun z : s.image f => (z : E)) h) }
    have h : AffineIndependent ℝ (f ∘ ((↑) : s → A)) := (K.indep hs).comp_embedding e
    exact AffineIndependent.of_comp f h
  · intro s t hs ht x hx
    have hfx : f x ∈ convexHull ℝ (s.image f : Set E) ∩
        convexHull ℝ (t.image f : Set E) := by
      rw [convexHull_finset_affineImage, convexHull_finset_affineImage]
      exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    have h := K.inter_subset_convexHull hs ht hfx
    have heq : convexHull ℝ ((s.image f : Set E) ∩ (t.image f : Set E)) =
        f '' convexHull ℝ ((s : Set A) ∩ (t : Set A)) := by
      rw [Finset.coe_image, Finset.coe_image, ← Set.image_inter hf, ← f.image_convexHull]
    rw [heq] at h
    obtain ⟨y, hy, hyx⟩ := h
    exact hf hyx ▸ hy

theorem simplicialComplexAffinePullback_mem_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (f : A →ᵃ[ℝ] E) (hf : Function.Injective f) (s : Finset A) :
    s ∈ (simplicialComplexAffinePullback K f hf).faces ↔ s.image f ∈ K.faces := Iff.rfl

theorem simplicialComplexAffinePullback_finite_faces
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : A →ᵃ[ℝ] E)
    (hf : Function.Injective f) (hK : K.faces.Finite) :
    (simplicialComplexAffinePullback K f hf).faces.Finite := by
  classical
  exact hK.preimage (Finset.image_injective hf).injOn

theorem finite_vertices_lift (f : A →ᵃ[ℝ] E) (hf : Function.Injective f)
    (s : Finset E) (hs : (s : Set E) ⊆ range f) :
    ∃ t : Finset A, t.image f = s := by
  classical
  let t := s.preimage f hf.injOn
  refine ⟨t, ?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_preimage.mp hy
  · intro hx
    obtain ⟨y, rfl⟩ := hs hx
    exact Finset.mem_image.mpr ⟨y, Finset.mem_preimage.mpr hx, rfl⟩

/-- Exact recovery of the source complex when its actual space lies in the
chart range. In particular all source vertices have genuine coordinate lifts. -/
theorem simplicialComplexAffineImage_pullback
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : A →ᵃ[ℝ] E)
    (hf : Function.Injective f) (hK : K.space ⊆ range f) :
    simplicialComplexAffineImage (simplicialComplexAffinePullback K f hf) f hf = K := by
  classical
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hs
    obtain ⟨t, hts⟩ := finite_vertices_lift f hf s
      ((_root_.Geometry.SimplicialComplex.subset_space hs).trans hK)
    exact ⟨t, by change t.image f ∈ K.faces; rw [hts]; exact hs, hts⟩

theorem simplicialComplexAffinePullback_image_space
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : A →ᵃ[ℝ] E)
    (hf : Function.Injective f) (hK : K.space ⊆ range f) :
    f '' (simplicialComplexAffinePullback K f hf).space = K.space := by
  rw [← simplicialComplexAffineImage_space (simplicialComplexAffinePullback K f hf) f hf,
    simplicialComplexAffineImage_pullback K f hf hK]

theorem simplicialComplexAffinePullback_space
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : A →ᵃ[ℝ] E)
    (hf : Function.Injective f) (hK : K.space ⊆ range f) :
    (simplicialComplexAffinePullback K f hf).space = f ⁻¹' K.space := by
  have himage := simplicialComplexAffinePullback_image_space K f hf hK
  ext x
  constructor
  · intro hx
    change f x ∈ K.space
    rw [← himage]
    exact ⟨x, hx, rfl⟩
  · intro hx
    change f x ∈ K.space at hx
    rw [← himage] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact hf hyx ▸ hy

theorem simplicialComplexAffinePullback_vertices
    (K : _root_.Geometry.SimplicialComplex ℝ E) (f : A →ᵃ[ℝ] E)
    (hf : Function.Injective f) :
    (simplicialComplexAffinePullback K f hf).vertices = f ⁻¹' K.vertices := by
  classical
  ext x
  change (Finset.image f {x} ∈ K.faces) ↔ ({f x} : Finset E) ∈ K.faces
  rw [Finset.image_singleton]

end
end RitzMain.Geometry
