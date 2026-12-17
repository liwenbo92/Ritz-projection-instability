import RitzMain.Geometry.OrderedFacet
import RitzMain.Geometry.OrderedFaceFactorization

/-!
Universal ordered-face compatibility of the actual reference refinements.

An arbitrary order embedding of the ordered vertex indices determines an
actual affine map by its values on the genuine chain affine basis. Finite
order factorization and the checked canonical facet results prove compatibility
for every such inclusion, at every positive integer resolution. No chosen
facet chain, triangulation witness, or compatibility hypothesis is an input
to the public theorem. Physical macro gluing remains a separate construction.
-/

set_option autoImplicit false
open Set Finset

namespace RitzMain.Geometry.OrderedRefinement
open AffineInterpolation
noncomputable section

def orderedFaceAffine {m d : ℕ} (η : Fin (m + 1) ↪o Fin (d + 1)) :
    (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  nodal (chainBasis (Equiv.refl (Fin m)))
    (fun i => chainVertex (Equiv.refl (Fin d)) (η i))

@[simp] theorem orderedFaceAffine_chainVertex {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 1)) (i : Fin (m + 1)) :
    orderedFaceAffine η (chainVertex (Equiv.refl (Fin m)) i) =
      chainVertex (Equiv.refl (Fin d)) (η i) :=
  nodal_vertex _ _ i

theorem orderedFaceAffine_id (d : ℕ) :
    orderedFaceAffine (OrderEmbedding.id (Fin (d + 1))) = AffineMap.id ℝ (Fin d → ℝ) := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
  rintro x ⟨i, rfl⟩
  simp only [chainBasis_apply, orderedFaceAffine_chainVertex, AffineMap.id_apply]
  rfl

theorem orderedFaceAffine_comp {m d e : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 1)) (θ : Fin (d + 1) ↪o Fin (e + 1)) :
    (orderedFaceAffine θ).comp (orderedFaceAffine η) = orderedFaceAffine (η.comp θ) := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin m))).tot
  rintro x ⟨i, rfl⟩
  simp only [AffineMap.comp_apply, chainBasis_apply, orderedFaceAffine_chainVertex]
  rfl

theorem orderedFaceAffine_succAbove {d : ℕ} (r : Fin (d + 2)) :
    orderedFaceAffine (Fin.succAboveOrderEmb r) = orderedFacet r := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
  rintro x ⟨i, rfl⟩
  simp only [chainBasis_apply, orderedFaceAffine_chainVertex, orderedFacet_chainVertex]
  rfl

/-- The exact property proved below for every constructed ordered-face map.
This is a displayed intermediate predicate, not an admissibility hypothesis. -/
def OrderedRefinementFaceCompatible {m d : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) : Prop := by
  classical
  exact Function.Injective f ∧ ∀ (n : ℕ) (hn : 0 < n)
    (t : Finset (Fin d → ℝ)),
    (t ∈ (orderedGridReferenceComplex n hn).faces ∧ ∀ x ∈ t, x ∈ range f) ↔
      ∃ s : Finset (Fin m → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image f

theorem orderedRefinementFaceCompatible_id (d : ℕ) :
    OrderedRefinementFaceCompatible (AffineMap.id ℝ (Fin d → ℝ)) := by
  classical
  constructor
  · exact Function.injective_id
  · intro n hn t
    constructor
    · rintro ⟨ht, _⟩
      exact ⟨t, ht, by simp⟩
    · rintro ⟨s, hs, rfl⟩
      constructor
      · simpa using hs
      · intro x _
        exact ⟨x, rfl⟩

theorem orderedRefinementFaceCompatible_comp {m d e : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin d → ℝ))
    (g : (Fin d → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
    (hf : OrderedRefinementFaceCompatible f) (hg : OrderedRefinementFaceCompatible g) :
    OrderedRefinementFaceCompatible (g.comp f) := by
  classical
  obtain ⟨hinjf, hf⟩ := hf
  obtain ⟨hinjg, hg⟩ := hg
  refine ⟨hinjg.comp hinjf, ?_⟩
  intro n hn t
  constructor
  · rintro ⟨ht, hrange⟩
    have htG : ∀ x ∈ t, x ∈ range g := by
      intro x hx
      obtain ⟨y, hy⟩ := hrange x hx
      exact ⟨f y, hy⟩
    obtain ⟨u, hu, hut⟩ := (hg n hn t).mp ⟨ht, htG⟩
    have huF : ∀ y ∈ u, y ∈ range f := by
      intro y hy
      have hgy : g y ∈ t := by
        rw [hut]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := hrange (g y) hgy
      exact ⟨x, hinjg hx⟩
    obtain ⟨s, hs, hus⟩ := (hf n hn u).mp ⟨hu, huF⟩
    refine ⟨s, hs, ?_⟩
    rw [hut, hus, Finset.image_image]
    rfl
  · rintro ⟨s, hs, rfl⟩
    have hF := (hf n hn (s.image f)).mpr ⟨s, hs, rfl⟩
    have hG := (hg n hn ((s.image f).image g)).mpr ⟨s.image f, hF.1, rfl⟩
    constructor
    · simpa only [Finset.image_image, AffineMap.coe_comp] using hG.1
    · intro x hx
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
      exact ⟨y, hy⟩

/-- Every ordered vertex inclusion has the same refined faces as its source
simplex, with no additional geometric or compatibility input. -/
theorem orderedFaceAffine_compatible {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 1)) :
    OrderedRefinementFaceCompatible (orderedFaceAffine η) := by
  induction d generalizing m with
  | zero =>
    have hm : m = 0 := by have h := faceOrderEmbedding_dimension_le η; omega
    subst m
    rw [finOrderEmbedding_eq_id η, orderedFaceAffine_id]
    exact orderedRefinementFaceCompatible_id 0
  | succ d ih =>
    by_cases hm : m = d + 1
    · subst m
      rw [finOrderEmbedding_eq_id η, orderedFaceAffine_id]
      exact orderedRefinementFaceCompatible_id (d + 1)
    · have hlt : m < d + 1 := by
        have h := faceOrderEmbedding_dimension_le η
        omega
      obtain ⟨r, hmiss⟩ := exists_missing_face_index η hlt
      let ξ := deleteFaceOrderEmbedding η r hmiss
      have hξ := ih ξ
      have hfacet : OrderedRefinementFaceCompatible (orderedFacet r) :=
        ⟨orderedFacet_injective r,
          fun n hn t => orderedFacet_orderedGridReferenceComplex_faces_iff r n hn t⟩
      have hc := orderedRefinementFaceCompatible_comp (orderedFaceAffine ξ) (orderedFacet r)
        hξ hfacet
      have heq : (orderedFacet r).comp (orderedFaceAffine ξ) = orderedFaceAffine η := by
        rw [← orderedFaceAffine_succAbove, orderedFaceAffine_comp]
        exact congrArg orderedFaceAffine (deleteFaceOrderEmbedding_comp_succAbove η r hmiss)
      rw [heq] at hc
      exact hc

theorem orderedFaceAffine_injective {m d : ℕ} (η : Fin (m + 1) ↪o Fin (d + 1)) :
    Function.Injective (orderedFaceAffine η) := (orderedFaceAffine_compatible η).1

theorem orderedFaceAffine_faces_iff {m d : ℕ} (η : Fin (m + 1) ↪o Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (t : Finset (Fin d → ℝ)) :
    (t ∈ (orderedGridReferenceComplex n hn).faces ∧
      ∀ x ∈ t, x ∈ range (orderedFaceAffine η)) ↔
      ∃ s : Finset (Fin m → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image (orderedFaceAffine η) := (orderedFaceAffine_compatible η).2 n hn t

theorem orderedFaceAffine_face {m d : ℕ} (η : Fin (m + 1) ↪o Fin (d + 1))
    (n : ℕ) (hn : 0 < n) (s : Finset (Fin m → ℝ))
    (hs : s ∈ (orderedGridReferenceComplex n hn).faces) :
    s.image (orderedFaceAffine η) ∈ (orderedGridReferenceComplex (d := d) n hn).faces :=
  ((orderedFaceAffine_faces_iff η n hn _).mpr ⟨s, hs, rfl⟩).1

theorem orderedFaceAffine_image_orderedUnitSimplex {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 1)) :
    orderedFaceAffine η '' orderedUnitSimplex (Equiv.refl (Fin m)) =
      convexHull ℝ (range (fun i => chainVertex (Equiv.refl (Fin d)) (η i))) := by
  rw [← convexHull_chainBasis_eq_orderedUnitSimplex, (orderedFaceAffine η).image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (orderedFaceAffine_chainVertex η i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨chainBasis (Equiv.refl (Fin m)) i, mem_range_self i,
      orderedFaceAffine_chainVertex η i⟩

theorem orderedGridReferenceComplex_face_subset_orderedUnitSimplex {d : ℕ}
    (n : ℕ) (hn : 0 < n) (s : Finset (Fin d → ℝ))
    (hs : s ∈ (orderedGridReferenceComplex n hn).faces) :
    (s : Set (Fin d → ℝ)) ⊆ orderedUnitSimplex (Equiv.refl (Fin d)) := by
  obtain ⟨_, v, σ, hadm, hsub⟩ := (orderedGridReferenceComplex_mem_faces n hn s).mp hs
  intro x hx
  obtain ⟨i, rfl⟩ := hsub hx
  exact hadm i

/-- Exact restriction to the actual convex face selected by any ordered
nonempty vertex subset. This is the universal reference-face compatibility. -/
theorem orderedFaceAffine_faces_on_convexHull_iff {m d : ℕ}
    (η : Fin (m + 1) ↪o Fin (d + 1)) (n : ℕ) (hn : 0 < n)
    (t : Finset (Fin d → ℝ)) :
    (t ∈ (orderedGridReferenceComplex n hn).faces ∧
      ∀ x ∈ t, x ∈ convexHull ℝ
        (range (fun i => chainVertex (Equiv.refl (Fin d)) (η i)))) ↔
      ∃ s : Finset (Fin m → ℝ), s ∈ (orderedGridReferenceComplex n hn).faces ∧
        t = s.image (orderedFaceAffine η) := by
  classical
  constructor
  · rintro ⟨ht, hsub⟩
    apply (orderedFaceAffine_faces_iff η n hn t).mp
    refine ⟨ht, ?_⟩
    intro x hx
    have h := hsub x hx
    rw [← orderedFaceAffine_image_orderedUnitSimplex] at h
    obtain ⟨y, _, hy⟩ := h
    exact ⟨y, hy⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨orderedFaceAffine_face η n hn s hs, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [← orderedFaceAffine_image_orderedUnitSimplex]
    exact ⟨y, orderedGridReferenceComplex_face_subset_orderedUnitSimplex n hn s hs hy, rfl⟩

end
end RitzMain.Geometry.OrderedRefinement
