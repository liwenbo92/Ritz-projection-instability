import RitzMain.Geometry.AffineInterpolation
import Mathlib.Tactic

/-!
Physical barycentric derivative scaling for genuine affine bases.

The vertices are translated and scaled by the actual AffineBasis group actions.
The inverse factor in each coordinate derivative follows from the installed
barycentric affine-map identities. No gradient scaling or mesh realization is
assumed, and all norms below are the physical continuous-linear-map norms.
-/

set_option autoImplicit false
open Set
open scoped BigOperators

namespace RitzMain.Geometry.AffineInterpolation
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [Fintype ι] in
/-- Translation of all vertices preserves the actual coordinate derivatives. -/
theorem coordDerivative_vadd (b : AffineBasis ι ℝ E) (v : E) (i : ι) :
    coordDerivative (v +ᵥ b) i = coordDerivative b i := by
  ext w
  simp [coordDerivative_apply]

omit [Fintype ι] in
/-- Scaling an affine basis by a real unit acts by its inverse on each physical
coordinate derivative. -/
theorem coordDerivative_smul_unit (b : AffineBasis ι ℝ E) (a : ℝˣ) (i : ι) :
    coordDerivative (a • b) i = ((a⁻¹ : ℝˣ) : ℝ) • coordDerivative b i := by
  ext w
  simp only [coordDerivative_apply, smul_apply, smul_eq_mul]
  rw [AffineBasis.coord_smul]
  change (b.coord i).linear (a⁻¹ • w) = ((a⁻¹ : ℝˣ) : ℝ) * (b.coord i).linear w
  simp only [Units.smul_def, map_smul, smul_eq_mul]

/-- A genuine affine basis with physical vertices `v + H • b i`. -/
def scaledTranslatedBasis (b : AffineBasis ι ℝ E) (v : E) (H : ℝ) (hH : 0 < H) :
    AffineBasis ι ℝ E := v +ᵥ ((Units.mk0 H hH.ne') • b)

omit [Fintype ι] [FiniteDimensional ℝ E] in
@[simp] theorem scaledTranslatedBasis_apply (b : AffineBasis ι ℝ E) (v : E)
    (H : ℝ) (hH : 0 < H) (i : ι) :
    scaledTranslatedBasis b v H hH i = v + H • b i := by
  simp [scaledTranslatedBasis, vadd_eq_add, Units.smul_def]

omit [Fintype ι] in
/-- Exact homothety/translation identity as physical continuous linear maps. -/
theorem coordDerivative_scaledTranslatedBasis (b : AffineBasis ι ℝ E) (v : E)
    (H : ℝ) (hH : 0 < H) (i : ι) :
    coordDerivative (scaledTranslatedBasis b v H hH) i = H⁻¹ • coordDerivative b i := by
  rw [scaledTranslatedBasis, coordDerivative_vadd, coordDerivative_smul_unit]
  simp

omit [Fintype ι] in
theorem coordDerivative_scaledTranslatedBasis_norm (b : AffineBasis ι ℝ E) (v : E)
    (H : ℝ) (hH : 0 < H) (i : ι) :
    ‖coordDerivative (scaledTranslatedBasis b v H hH) i‖ = H⁻¹ * ‖coordDerivative b i‖ := by
  rw [coordDerivative_scaledTranslatedBasis, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hH)]

/-- The scale-weighted sum of all barycentric derivative norms is invariant. -/
theorem scaledTranslatedBasis_coordDerivative_sum (b : AffineBasis ι ℝ E) (v : E)
    (H : ℝ) (hH : 0 < H) :
    H * (∑ i, ‖coordDerivative (scaledTranslatedBasis b v H hH) i‖) =
      ∑ i, ‖coordDerivative b i‖ := by
  classical
  calc
    H * (∑ i, ‖coordDerivative (scaledTranslatedBasis b v H hH) i‖) =
        H * (∑ i, H⁻¹ * ‖coordDerivative b i‖) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact coordDerivative_scaledTranslatedBasis_norm b v H hH i
    _ = H * (H⁻¹ * ∑ i, ‖coordDerivative b i‖) := by rw [← Finset.mul_sum]
    _ = ∑ i, ‖coordDerivative b i‖ := by rw [← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]

/-- A finite reference family has one positive bound before every reference
choice, translation and positive physical scale. A finite sum supplies the bound
without requiring the reference family to be nonempty. -/
theorem exists_finite_reference_coordDerivative_bound {κ : Type*} [Fintype κ]
    (bases : κ → AffineBasis ι ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : κ, ∀ v : E, ∀ H : ℝ, ∀ hH : 0 < H,
      H * (∑ i, ‖coordDerivative (scaledTranslatedBasis (bases q) v H hH) i‖) ≤ C := by
  classical
  let C : ℝ := 1 + ∑ q : κ, ∑ i, ‖coordDerivative (bases q) i‖
  have hnonneg : 0 ≤ ∑ q : κ, ∑ i, ‖coordDerivative (bases q) i‖ :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  refine ⟨C, by dsimp only [C]; linarith, ?_⟩
  intro q v H hH
  rw [scaledTranslatedBasis_coordDerivative_sum]
  have hq : (∑ i, ‖coordDerivative (bases q) i‖) ≤
      ∑ q : κ, ∑ i, ‖coordDerivative (bases q) i‖ :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun r : κ => ∑ i, ‖coordDerivative (bases r) i‖)
      (fun r _ => Finset.sum_nonneg (fun i _ => norm_nonneg (coordDerivative (bases r) i)))
      (Finset.mem_univ q)
  dsimp only [C]
  linarith

end
end RitzMain.Geometry.AffineInterpolation
