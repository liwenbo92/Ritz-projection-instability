import RitzPk.Geometry.FiniteAffineExpressions
import RitzMain.Analysis.L2WeakGradient

/-! Scalar labels on finite unions of polytopes. The graph formulation allows
arbitrary codimensions and affine parametrizations with no chosen inverse. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LabelExtension

open RitzMain.Analysis.Sobolev Set
open scoped Classical

variable {d : ℕ}

/-- The graph over the specified subset is a finite union of finite convex hulls. -/
def Polyhedral (S : Set (E d)) (f : E d → ℝ) : Prop :=
  ∃ C : Set (Set (E d × ℝ)), C.Finite ∧ (fun x => (x, f x)) '' S = ⋃₀ C ∧
    ∀ T ∈ C, ∃ V : Finset (E d × ℝ), convexHull ℝ (V : Set (E d × ℝ)) = T

/-- Parametric input for a label on a flattened boundary. Affineness is needed
only for the forward parametrization and the label evaluated along it. -/
theorem polyhedral_image {X : Type*} [AddCommGroup X] [Module ℝ X] {s : Set X}
    (P : X → E d) (f : E d → ℝ) (pieces : Set (Set X)) (hfin : pieces.Finite)
    (hcover : s = ⋃₀ pieces)
    (hpiece : ∀ t ∈ pieces, (∃ V : Finset X, convexHull ℝ (V : Set X) = t) ∧
      (∃ A : X →ᵃ[ℝ] E d, EqOn P A t) ∧ (∃ a : X →ᵃ[ℝ] ℝ, EqOn (f ∘ P) a t)) :
    Polyhedral (P '' s) f := by
  let g := fun x => (P x, f (P x))
  refine ⟨Set.image g '' pieces, hfin.image _, ?_, ?_⟩
  · rw [image_image, hcover, image_sUnion]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨V, hV⟩, ⟨A, hA⟩, ⟨a, ha⟩⟩ := hpiece t ht
    have he : EqOn g (A.prod a) t :=
      fun _ hx => Prod.ext (hA hx) (ha hx)
    refine ⟨V.image (A.prod a), ?_⟩
    rw [Finset.coe_image, ← AffineMap.image_convexHull, hV]
    exact image_congr he.symm

theorem polyhedral_of_affine {s : Set (E d)} (f : E d → ℝ) (pieces : Set (Set (E d)))
    (hfin : pieces.Finite) (hcover : s = ⋃₀ pieces)
    (hpiece : ∀ t ∈ pieces, (∃ V : Finset (E d), convexHull ℝ (V : Set (E d)) = t) ∧
      ∃ a : E d →ᵃ[ℝ] ℝ, EqOn f a t) :
    Polyhedral s f := by
  have h := polyhedral_image id f pieces hfin hcover
    (fun t ht => ⟨(hpiece t ht).1, ⟨AffineMap.id ℝ (E d), fun _ _ => rfl⟩, (hpiece t ht).2⟩)
  rwa [Set.image_id] at h

end RitzPk.LabelExtension
