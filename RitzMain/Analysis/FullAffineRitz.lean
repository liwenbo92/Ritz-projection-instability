import RitzMain.Analysis.FullAffineP1Space
import RitzMain.Analysis.H01Energy
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
The genuine isotropic Dirichlet Ritz map onto the FULL H₀¹ subspace of
functions which are affine almost everywhere on each physical cell.
Finite-dimensionality is derived from the finite bounded measurable cell
cover, rather than imposed as an oracle or achieved by nodal welding.
No instability, meshing, or stiffness-certificate conclusion is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set

variable {d : ℕ} {ι : Type*} [Fintype ι]

def fullP1Energy (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i)) : Submodule ℝ (H01Energy Ω) :=
  (fullP1 Ω cells hcell hbounded).map (H01Energy_equiv hd Ω hΩ).toLinearMap

theorem fullP1Energy_finiteDimensional (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    FiniteDimensional ℝ (fullP1Energy hd Ω hΩ cells hcell hbounded) := by
  letI := fullP1_finiteDimensional Ω cells hcell hbounded hcover
  change FiniteDimensional ℝ ((fullP1 Ω cells hcell hbounded).map
    (H01Energy_equiv hd Ω hΩ).toLinearMap)
  infer_instance

/-- A continuous linear map on actual Sobolev classes. It is constructed
from orthogonal projection in the derived Dirichlet Hilbert model. -/
def fullP1Ritz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i) :
    H01 Ω →L[ℝ] H01 Ω := by
  letI := fullP1Energy_finiteDimensional hd Ω hΩ cells hcell hbounded hcover
  let e := H01Energy_equiv hd Ω hΩ
  exact e.symm.toContinuousLinearMap.comp
    ((fullP1Energy hd Ω hΩ cells hcell hbounded).starProjection.comp e.toContinuousLinearMap)

theorem fullP1Ritz_energy_image (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    letI := fullP1Energy_finiteDimensional hd Ω hΩ cells hcell hbounded hcover
    H01Energy_equiv hd Ω hΩ (fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w) =
      (fullP1Energy hd Ω hΩ cells hcell hbounded).starProjection (H01Energy_equiv hd Ω hΩ w) := by
  exact (H01Energy_equiv hd Ω hΩ).apply_symm_apply _

theorem fullP1Ritz_mem (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w ∈ fullP1 Ω cells hcell hbounded := by
  letI := fullP1Energy_finiteDimensional hd Ω hΩ cells hcell hbounded hcover
  have hm : H01Energy_equiv hd Ω hΩ (fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w) ∈
      fullP1Energy hd Ω hΩ cells hcell hbounded := by
    rw [fullP1Ritz_energy_image]
    exact Submodule.starProjection_apply_mem _ _
  rcases hm with ⟨v, hv, he⟩
  have heq : v = fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w :=
    (H01Energy_equiv hd Ω hΩ).injective he
  exact heq ▸ hv

/-- The equation tests against every element of the full affine P1 space. -/
theorem fullP1Ritz_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : fullP1 Ω cells hcell hbounded) :
    H01_dirichlet Ω (fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w) v =
      H01_dirichlet Ω w v := by
  letI := fullP1Energy_finiteDimensional hd Ω hΩ cells hcell hbounded hcover
  let e := H01Energy_equiv hd Ω hΩ
  let S := fullP1Energy hd Ω hΩ cells hcell hbounded
  have hv : e (v : H01 Ω) ∈ S := ⟨v, v.property, rfl⟩
  rw [← H01Energy_equiv_inner hd Ω hΩ, ← H01Energy_equiv_inner hd Ω hΩ,
    fullP1Ritz_energy_image]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
    (K := S) ⟨e (v : H01 Ω), hv⟩ (e w)

/-- Literal Euclidean Lebesgue Dirichlet integrals, with coefficient I. -/
theorem fullP1Ritz_integral_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : fullP1 Ω cells hcell hbounded) :
    (∫ x in (Ω : Set (E d)), inner ℝ
      (H01_gradient Ω (fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w) x)
      (H01_gradient Ω (v : H01 Ω) x)) =
      ∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω w x)
        (H01_gradient Ω (v : H01 Ω) x) := by
  simpa only [← H01_dirichlet_eq_setIntegral] using
    fullP1Ritz_variational hd Ω hΩ cells hcell hbounded hcover w v

theorem fullP1Ritz_unique (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w u : H01 Ω) (hu : u ∈ fullP1 Ω cells hcell hbounded)
    (hv : ∀ v : fullP1 Ω cells hcell hbounded, H01_dirichlet Ω u v = H01_dirichlet Ω w v) :
    u = fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w := by
  let Rw := fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w
  have hdif : u - Rw ∈ fullP1 Ω cells hcell hbounded :=
    (fullP1 Ω cells hcell hbounded).sub_mem hu
      (fullP1Ritz_mem hd Ω hΩ cells hcell hbounded hcover w)
  have ha := hv ⟨u - Rw, hdif⟩
  have hb := fullP1Ritz_variational hd Ω hΩ cells hcell hbounded hcover w ⟨u - Rw, hdif⟩
  have hz : H01_dirichlet Ω (u - Rw) (u - Rw) = 0 := by
    have he : H01_dirichlet Ω (u - Rw) (u - Rw) =
        H01_dirichlet Ω u (u - Rw) - H01_dirichlet Ω Rw (u - Rw) := by
      simp only [H01_dirichlet, map_sub, inner_sub_left]
    rw [he]
    exact sub_eq_zero.mpr (ha.trans hb.symm)
  exact sub_eq_zero.mp ((H01_dirichlet_self_eq_zero_iff hd Ω hΩ (u - Rw)).mp hz)

theorem existsUnique_fullP1Ritz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) : ∃! r : H01 Ω,
      r ∈ fullP1 Ω cells hcell hbounded ∧
      ∀ v : fullP1 Ω cells hcell hbounded, H01_dirichlet Ω r v = H01_dirichlet Ω w v := by
  refine ⟨fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w,
    ⟨fullP1Ritz_mem hd Ω hΩ cells hcell hbounded hcover w,
      fullP1Ritz_variational hd Ω hΩ cells hcell hbounded hcover w⟩, ?_⟩
  rintro u ⟨hu, hv⟩
  exact fullP1Ritz_unique hd Ω hΩ cells hcell hbounded hcover w u hu hv

theorem fullP1Ritz_eq_self (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (u : H01 Ω) (hu : u ∈ fullP1 Ω cells hcell hbounded) :
    fullP1Ritz hd Ω hΩ cells hcell hbounded hcover u = u := by
  exact (fullP1Ritz_unique hd Ω hΩ cells hcell hbounded hcover u u hu (fun _ => rfl)).symm

theorem fullP1Ritz_idempotent (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    fullP1Ritz hd Ω hΩ cells hcell hbounded hcover
      (fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w) =
      fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w :=
  fullP1Ritz_eq_self hd Ω hΩ cells hcell hbounded hcover _
    (fullP1Ritz_mem hd Ω hΩ cells hcell hbounded hcover w)

theorem fullP1Ritz_galerkin (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : fullP1 Ω cells hcell hbounded) :
    H01_dirichlet Ω (w - fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w) v = 0 := by
  simp only [H01_dirichlet, map_sub, inner_sub_left]
  exact sub_eq_zero.mpr
    (fullP1Ritz_variational hd Ω hΩ cells hcell hbounded hcover w v).symm

theorem fullP1Ritz_gradient_norm_le (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) :
    ‖H01_gradient Ω (fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w)‖ ≤
      ‖H01_gradient Ω w‖ := by
  letI := fullP1Energy_finiteDimensional hd Ω hΩ cells hcell hbounded hcover
  rw [← H01Energy_equiv_norm hd Ω hΩ, ← H01Energy_equiv_norm hd Ω hΩ,
    fullP1Ritz_energy_image]
  exact Submodule.norm_starProjection_apply_le _ _

/-- Best approximation in the actual L² norm of the Euclidean weak gradient. -/
theorem fullP1Ritz_best_approximation (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (cells : ι → Set (E d))
    (hcell : ∀ i, MeasurableSet (cells i))
    (hbounded : ∀ i, Bornology.IsBounded (cells i))
    (hcover : ∀ᵐ x ∂volume, x ∈ (Ω : Set (E d)) → ∃ i, x ∈ cells i)
    (w : H01 Ω) (v : fullP1 Ω cells hcell hbounded) :
    ‖H01_gradient Ω (w - fullP1Ritz hd Ω hΩ cells hcell hbounded hcover w)‖ ≤
      ‖H01_gradient Ω (w - (v : H01 Ω))‖ := by
  letI := fullP1Energy_finiteDimensional hd Ω hΩ cells hcell hbounded hcover
  let e := H01Energy_equiv hd Ω hΩ
  let S := fullP1Energy hd Ω hΩ cells hcell hbounded
  have hv : e (v : H01 Ω) ∈ S := ⟨v, v.property, rfl⟩
  rw [← H01Energy_equiv_norm hd Ω hΩ, ← H01Energy_equiv_norm hd Ω hΩ]
  simp only [map_sub]
  rw [fullP1Ritz_energy_image]
  rw [Submodule.starProjection_minimal]
  apply ciInf_le _ (⟨e (v : H01 Ω), hv⟩ : S)
  exact ⟨0, by rintro x ⟨z, rfl⟩; exact norm_nonneg _⟩

end RitzMain.Analysis.Sobolev
