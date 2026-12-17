import RitzMain.Analysis.FullAffineP1Space
import RitzMain.Analysis.H01Energy
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
Actual Ritz projection for the FULL zero-extended affine P1 trial space.

The inner full space is mapped by the checked H01 inclusion into the outer
H01 space. Its finite dimensionality is derived from the finite actual cell
cover. Orthogonal projection in the actual outer energy model constructs a
continuous linear operator on EVERY outer H01 input. Its variational equation
tests against the full extended space, and both the outer-domain and inner-
domain physical integral identities are proved. No restriction of the input
to inner H01, Ritz-commutation assertion, or projection oracle is used.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set

variable {d : ℕ} {ι : Type*}

theorem inner_domain_isBounded {D Ω : TopologicalSpace.Opens (E d)} (hDΩ : D ≤ Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    Bornology.IsBounded (D : Set (E d)) := hΩ.subset hDΩ

/-- An arbitrary outer input pairs with the actual zero-extended inner
function through the literal integral on D. The outer input need not be in
H01 D or have zero trace on the boundary of D. -/
theorem H01_dirichlet_inclusion_right_eq_setIntegral
    {D Ω : TopologicalSpace.Opens (E d)} (hDΩ : D ≤ Ω)
    (w : H01 Ω) (v : H01 D) :
    H01_dirichlet Ω w (H01_inclusion hDΩ v) =
      ∫ x in (D : Set (E d)), inner ℝ (H01_gradient Ω w x) (H01_gradient D v x) := by
  rw [H01_dirichlet_eq_integral, H01_inclusion_gradient]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(H01_zero_outside D v.property).2] with x hx
  intro hxD
  change inner ℝ (H01_gradient Ω w x) ((v : GraphL2 d).2 x) = 0
  rw [hx hxD, inner_zero_right]

/-- Every member is the actual zero extension of an element of the FULL
inner affine P1 space, represented through the proven H01 inclusion. -/
def extendedFullP1 (D Ω : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) : Submodule ℝ (H01 Ω) :=
  (fullP1 D cells hcell hbounded).map (H01_inclusion hDΩ).toLinearMap

theorem mem_extendedFullP1_iff (D Ω : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) (w : H01 Ω) :
    w ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded ↔
      ∃ v : H01 D, v ∈ fullP1 D cells hcell hbounded ∧ H01_inclusion hDΩ v = w := Iff.rfl

theorem extendedFullP1_inclusion_mem (D Ω : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) (v : fullP1 D cells hcell hbounded) :
    H01_inclusion hDΩ (v : H01 D) ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded :=
  ⟨v, v.property, rfl⟩

variable [Fintype ι]

theorem extendedFullP1_finiteDimensional (D Ω : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω)
    (cells : ι → Set (E d)) (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (extendedFullP1 D Ω hDΩ cells hcell hbounded) := by
  letI := fullP1_finiteDimensional D cells hcell hbounded hcover
  change FiniteDimensional ℝ
    ((fullP1 D cells hcell hbounded).map (H01_inclusion hDΩ).toLinearMap)
  infer_instance

def innerFullP1Energy (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) : Submodule ℝ (H01Energy Ω) :=
  (extendedFullP1 D Ω hDΩ cells hcell hbounded).map (H01Energy_equiv hd Ω hΩ).toLinearMap

theorem innerFullP1Energy_finiteDimensional (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (innerFullP1Energy hd Ω hΩ D hDΩ cells hcell hbounded) := by
  letI := extendedFullP1_finiteDimensional D Ω hDΩ cells hcell hbounded hcover
  change FiniteDimensional ℝ ((extendedFullP1 D Ω hDΩ cells hcell hbounded).map
    (H01Energy_equiv hd Ω hΩ).toLinearMap)
  infer_instance

/-- A continuous linear map on actual Sobolev classes. It is constructed
from orthogonal projection in the derived Dirichlet Hilbert model. -/
def innerAffineRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i) :
    H01 Ω →L[ℝ] H01 Ω := by
  letI := innerFullP1Energy_finiteDimensional hd Ω hΩ D hDΩ cells hcell hbounded hcover
  let e := H01Energy_equiv hd Ω hΩ
  exact e.symm.toContinuousLinearMap.comp
    ((innerFullP1Energy hd Ω hΩ D hDΩ cells hcell hbounded).starProjection.comp e.toContinuousLinearMap)

theorem innerAffineRitz_energy_image (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    letI := innerFullP1Energy_finiteDimensional hd Ω hΩ D hDΩ cells hcell hbounded hcover
    H01Energy_equiv hd Ω hΩ (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w) =
      (innerFullP1Energy hd Ω hΩ D hDΩ cells hcell hbounded).starProjection (H01Energy_equiv hd Ω hΩ w) := by
  exact (H01Energy_equiv hd Ω hΩ).apply_symm_apply _

theorem innerAffineRitz_mem (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded := by
  letI := innerFullP1Energy_finiteDimensional hd Ω hΩ D hDΩ cells hcell hbounded hcover
  have hm : H01Energy_equiv hd Ω hΩ (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w) ∈
      innerFullP1Energy hd Ω hΩ D hDΩ cells hcell hbounded := by
    rw [innerAffineRitz_energy_image]
    exact Submodule.starProjection_apply_mem _ _
  rcases hm with ⟨v, hv, he⟩
  have heq : v = innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w :=
    (H01Energy_equiv hd Ω hΩ).injective he
  exact heq ▸ hv

/-- The equation tests against every element of the full affine P1 space. -/
theorem innerAffineRitz_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : extendedFullP1 D Ω hDΩ cells hcell hbounded) :
    H01_dirichlet Ω (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w) v =
      H01_dirichlet Ω w v := by
  letI := innerFullP1Energy_finiteDimensional hd Ω hΩ D hDΩ cells hcell hbounded hcover
  let e := H01Energy_equiv hd Ω hΩ
  let S := innerFullP1Energy hd Ω hΩ D hDΩ cells hcell hbounded
  have hv : e (v : H01 Ω) ∈ S := ⟨v, v.property, rfl⟩
  rw [← H01Energy_equiv_inner hd Ω hΩ, ← H01Energy_equiv_inner hd Ω hΩ,
    innerAffineRitz_energy_image]
  have hz := Submodule.starProjection_inner_eq_zero (K := S) (e w) (e (v : H01 Ω)) hv
  rw [inner_sub_left] at hz
  exact (sub_eq_zero.mp hz).symm

/-- Literal Euclidean Lebesgue Dirichlet integrals, with coefficient I. -/
theorem innerAffineRitz_integral_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : extendedFullP1 D Ω hDΩ cells hcell hbounded) :
    (∫ x in (Ω : Set (E d)), inner ℝ
      (H01_gradient Ω (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w) x)
      (H01_gradient Ω (v : H01 Ω) x)) =
      ∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω w x)
        (H01_gradient Ω (v : H01 Ω) x) := by
  simpa only [← H01_dirichlet_eq_setIntegral] using
    innerAffineRitz_variational hd Ω hΩ D hDΩ cells hcell hbounded hcover w v

theorem innerAffineRitz_unique (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w u : H01 Ω) (hu : u ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded)
    (hv : ∀ v : extendedFullP1 D Ω hDΩ cells hcell hbounded, H01_dirichlet Ω u v = H01_dirichlet Ω w v) :
    u = innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w := by
  let Rw := innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w
  have hdif : u - Rw ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded :=
    (extendedFullP1 D Ω hDΩ cells hcell hbounded).sub_mem hu
      (innerAffineRitz_mem hd Ω hΩ D hDΩ cells hcell hbounded hcover w)
  have ha := hv ⟨u - Rw, hdif⟩
  have hb := innerAffineRitz_variational hd Ω hΩ D hDΩ cells hcell hbounded hcover w ⟨u - Rw, hdif⟩
  have hz : H01_dirichlet Ω (u - Rw) (u - Rw) = 0 := by
    have he : H01_dirichlet Ω (u - Rw) (u - Rw) =
        H01_dirichlet Ω u (u - Rw) - H01_dirichlet Ω Rw (u - Rw) := by
      simp only [H01_dirichlet, map_sub, inner_sub_left]
    rw [he]
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  exact sub_eq_zero.mp ((H01_dirichlet_self_eq_zero_iff hd Ω hΩ (u - Rw)).mp hz)

theorem existsUnique_innerAffineRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) : ∃! r : H01 Ω,
      r ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded ∧
      ∀ v : extendedFullP1 D Ω hDΩ cells hcell hbounded, H01_dirichlet Ω r v = H01_dirichlet Ω w v := by
  refine ⟨innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w,
    ⟨innerAffineRitz_mem hd Ω hΩ D hDΩ cells hcell hbounded hcover w,
      innerAffineRitz_variational hd Ω hΩ D hDΩ cells hcell hbounded hcover w⟩, ?_⟩
  rintro u ⟨hu, hv⟩
  exact innerAffineRitz_unique hd Ω hΩ D hDΩ cells hcell hbounded hcover w u hu hv

theorem innerAffineRitz_eq_self (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (u : H01 Ω) (hu : u ∈ extendedFullP1 D Ω hDΩ cells hcell hbounded) :
    innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover u = u := by
  exact (innerAffineRitz_unique hd Ω hΩ D hDΩ cells hcell hbounded hcover u u hu (fun _ => rfl)).symm

theorem innerAffineRitz_idempotent (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover
      (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w) =
      innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w :=
  innerAffineRitz_eq_self hd Ω hΩ D hDΩ cells hcell hbounded hcover _
    (innerAffineRitz_mem hd Ω hΩ D hDΩ cells hcell hbounded hcover w)

/-- The identical Ritz equation is literally an integral over the inner
computational domain, even for an arbitrary outer input w. -/
theorem innerAffineRitz_inner_integral_variational (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : fullP1 D cells hcell hbounded) :
    (∫ x in (D : Set (E d)), inner ℝ
      (H01_gradient Ω (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover w) x)
      (H01_gradient D (v : H01 D) x)) =
      ∫ x in (D : Set (E d)), inner ℝ (H01_gradient Ω w x)
        (H01_gradient D (v : H01 D) x) := by
  have h := innerAffineRitz_variational hd Ω hΩ D hDΩ cells hcell hbounded hcover w
    ⟨H01_inclusion hDΩ (v : H01 D),
      extendedFullP1_inclusion_mem D Ω hDΩ cells hcell hbounded v⟩
  simpa only [H01_dirichlet_inclusion_right_eq_setIntegral] using h

theorem innerAffineRitz_range (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (D : TopologicalSpace.Opens (E d)) (hDΩ : D ≤ Ω) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i)) (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ cells i) :
    (innerAffineRitz hd Ω hΩ D hDΩ cells hcell hbounded hcover).range =
      extendedFullP1 D Ω hDΩ cells hcell hbounded := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    exact innerAffineRitz_mem hd Ω hΩ D hDΩ cells hcell hbounded hcover w
  · intro hu
    exact ⟨u, innerAffineRitz_eq_self hd Ω hΩ D hDΩ cells hcell hbounded hcover u hu⟩

end RitzMain.Analysis.Sobolev
