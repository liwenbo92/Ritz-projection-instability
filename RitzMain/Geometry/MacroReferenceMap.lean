import RitzMain.Geometry.OrderedFaceEmbedding
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
Actual affine charts from cumulative reference coordinates to a physical simplex.

The nodal map and its independently defined nodal inverse are proved inverse
on the genuine affine bases. Ordered face charts agree exactly when their
selected physical vertices agree. The finite-face restriction statement below
uses the literal images of actual reference faces; it assumes no macro gluing
or refinement compatibility theorem and makes no shape or smooth-meshing claim.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
open AffineInterpolation
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def macroReferenceMap {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (Fin d → ℝ) →ᵃ[ℝ] E :=
  nodal (chainBasis (Equiv.refl (Fin d))) b

def macroReferenceInverse {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    E →ᵃ[ℝ] (Fin d → ℝ) :=
  nodal b (chainBasis (Equiv.refl (Fin d)))

@[simp] theorem macroReferenceMap_chainVertex {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    macroReferenceMap b (chainVertex (Equiv.refl (Fin d)) i) = b i :=
  nodal_vertex _ _ i

@[simp] theorem macroReferenceInverse_vertex {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (i : Fin (d + 1)) :
    macroReferenceInverse b (b i) = chainVertex (Equiv.refl (Fin d)) i :=
  nodal_vertex _ _ i

theorem macroReferenceInverse_comp_map {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (macroReferenceInverse b).comp (macroReferenceMap b) = AffineMap.id ℝ (Fin d → ℝ) := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
  rintro x ⟨i, rfl⟩
  simp only [AffineMap.comp_apply, chainBasis_apply, macroReferenceMap_chainVertex,
    macroReferenceInverse_vertex, AffineMap.id_apply]

theorem macroReferenceMap_comp_inverse {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (macroReferenceMap b).comp (macroReferenceInverse b) = AffineMap.id ℝ E := by
  apply AffineMap.ext_on b.tot
  rintro x ⟨i, rfl⟩
  simp only [AffineMap.comp_apply, macroReferenceInverse_vertex,
    macroReferenceMap_chainVertex, AffineMap.id_apply]

@[simp] theorem macroReferenceInverse_map {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (x : Fin d → ℝ) :
    macroReferenceInverse b (macroReferenceMap b x) = x := by
  exact DFunLike.congr_fun (macroReferenceInverse_comp_map b) x

@[simp] theorem macroReferenceMap_inverse {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (x : E) :
    macroReferenceMap b (macroReferenceInverse b x) = x := by
  exact DFunLike.congr_fun (macroReferenceMap_comp_inverse b) x

theorem macroReferenceMap_injective {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    Function.Injective (macroReferenceMap b) := by
  intro x y h
  have h' := congrArg (macroReferenceInverse b) h
  simpa only [macroReferenceInverse_map] using h'

theorem macroReferenceMap_surjective {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    Function.Surjective (macroReferenceMap b) := by
  intro x
  exact ⟨macroReferenceInverse b x, macroReferenceMap_inverse b x⟩

/-- The actual affine equivalence supplied by the proved bijective nodal map. -/
def macroReferenceEquiv {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ E) :
    (Fin d → ℝ) ≃ᵃ[ℝ] E :=
  AffineEquiv.ofBijective (φ := macroReferenceMap b)
    ⟨macroReferenceMap_injective b, macroReferenceMap_surjective b⟩

@[simp] theorem macroReferenceEquiv_apply {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (x : Fin d → ℝ) :
    macroReferenceEquiv b x = macroReferenceMap b x := rfl

@[simp] theorem macroReferenceEquiv_symm_apply {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (x : E) :
    (macroReferenceEquiv b).symm x = macroReferenceInverse b x := by
  apply (macroReferenceEquiv b).injective
  simp only [AffineEquiv.apply_symm_apply, macroReferenceEquiv_apply, macroReferenceMap_inverse]

/-- The cumulative reference simplex maps onto the actual physical simplex. -/
theorem macroReferenceMap_image_orderedUnitSimplex {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) :
    macroReferenceMap b '' orderedUnitSimplex (Equiv.refl (Fin d)) =
      convexHull ℝ (range b) := by
  rw [← convexHull_chainVertex_eq_orderedUnitSimplex, (macroReferenceMap b).image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (macroReferenceMap_chainVertex b i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨chainVertex (Equiv.refl (Fin d)) i, mem_range_self i,
      macroReferenceMap_chainVertex b i⟩

/-- A selected physical face chart is the actual nodal map of its selected
ordered vertices, not a separate compatibility hypothesis. -/
theorem macroReferenceMap_comp_orderedFaceAffine {m d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (η : Fin (m + 1) ↪o Fin (d + 1)) :
    (macroReferenceMap b).comp (orderedFaceAffine η) =
      nodal (chainBasis (Equiv.refl (Fin m))) (fun i => b (η i)) := by
  apply nodal_unique
  intro i
  simp only [AffineMap.comp_apply, chainBasis_apply, orderedFaceAffine_chainVertex,
    macroReferenceMap_chainVertex]

/-- Matching ordered selected physical vertices give identical affine charts
on the entire common lower coordinate space. -/
theorem macroReferenceMap_face_charts_eq {m d e : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (c : AffineBasis (Fin (e + 1)) ℝ E)
    (η : Fin (m + 1) ↪o Fin (d + 1)) (θ : Fin (m + 1) ↪o Fin (e + 1))
    (hvertices : ∀ i, b (η i) = c (θ i)) :
    (macroReferenceMap b).comp (orderedFaceAffine η) =
      (macroReferenceMap c).comp (orderedFaceAffine θ) := by
  rw [macroReferenceMap_comp_orderedFaceAffine, macroReferenceMap_comp_orderedFaceAffine]
  exact congrArg (nodal (chainBasis (Equiv.refl (Fin m)))) (funext hvertices)

theorem macroReferenceMap_image_selected_face {m d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (η : Fin (m + 1) ↪o Fin (d + 1)) :
    macroReferenceMap b '' convexHull ℝ
        (range (fun i => chainVertex (Equiv.refl (Fin d)) (η i))) =
      convexHull ℝ (range (fun i => b (η i))) := by
  rw [(macroReferenceMap b).image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (macroReferenceMap_chainVertex b (η i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨chainVertex (Equiv.refl (Fin d)) (η i), mem_range_self i,
      macroReferenceMap_chainVertex b (η i)⟩

open scoped Classical in
/-- Exact physical selected-face restriction for literal transported reference
faces. The upper-face family is displayed as finite images of actual reference
faces; no unconstructed global physical complex is hidden in a predicate. -/
theorem macroReferenceMap_faces_on_convexHull_iff {m d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (η : Fin (m + 1) ↪o Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (t : Finset E) :
    ((∃ u : Finset (Fin d → ℝ), u ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = u.image (macroReferenceMap b)) ∧
      ∀ x ∈ t, x ∈ convexHull ℝ (range (fun i => b (η i)))) ↔
      ∃ s : Finset (Fin m → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image ((macroReferenceMap b).comp (orderedFaceAffine η)) := by
  classical
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hphys⟩
    have href : ∀ x ∈ u, x ∈ convexHull ℝ
        (range (fun i => chainVertex (Equiv.refl (Fin d)) (η i))) := by
      intro x hx
      have h := hphys (macroReferenceMap b x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rw [← macroReferenceMap_image_selected_face b η] at h
      obtain ⟨y, hy, heq⟩ := h
      have hxy := macroReferenceMap_injective b heq
      exact hxy ▸ hy
    obtain ⟨s, hs, heq⟩ := (orderedFaceAffine_faces_on_convexHull_iff η n hn u).mp ⟨hu, href⟩
    refine ⟨s, hs, ?_⟩
    rw [heq, Finset.image_image]
    rfl
  · rintro ⟨s, hs, rfl⟩
    let u := s.image (orderedFaceAffine η)
    have href := (orderedFaceAffine_faces_on_convexHull_iff η n hn u).mpr ⟨s, hs, rfl⟩
    constructor
    · refine ⟨u, href.1, ?_⟩
      rw [Finset.image_image]
      rfl
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [← macroReferenceMap_image_selected_face b η]
      refine ⟨orderedFaceAffine η y, ?_, rfl⟩
      exact href.2 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

open scoped Classical in

theorem macroReferenceMap_shared_face_refinement_iff {m d e : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ E) (c : AffineBasis (Fin (e + 1)) ℝ E)
    (η : Fin (m + 1) ↪o Fin (d + 1)) (θ : Fin (m + 1) ↪o Fin (e + 1))
    (hvertices : ∀ i, b (η i) = c (θ i))
    (n : ℕ) (hn : 0 < n) (t : Finset E) :
    ((∃ u : Finset (Fin d → ℝ), u ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = u.image (macroReferenceMap b)) ∧
      ∀ x ∈ t, x ∈ convexHull ℝ (range (fun i => b (η i)))) ↔
    ((∃ u : Finset (Fin e → ℝ), u ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = u.image (macroReferenceMap c)) ∧
      ∀ x ∈ t, x ∈ convexHull ℝ (range (fun i => c (θ i)))) := by
  rw [macroReferenceMap_faces_on_convexHull_iff b η,
    macroReferenceMap_faces_on_convexHull_iff c θ,
    macroReferenceMap_face_charts_eq b c η θ hvertices]

end
end RitzMain.Geometry.OrderedRefinement
