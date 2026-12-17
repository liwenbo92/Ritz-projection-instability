import RitzMain.Geometry.AffineInterpolation
import RitzMain.Geometry.FirstOrderRemainder

/-!
Position and actual derivative bounds for vector P1 nodal interpolation.
All coordinates are those of the supplied physical affine basis. The geometric
quantity G=sum_i ||D lambda_i|| is explicit; its scaling is a separate geometric
fact, rather than an interpolation-error premise. The C2 constant is obtained
on one fixed compact convex macro region before every refined basis and scale.
-/

set_option autoImplicit false
open Set
open scoped BigOperators NNReal

namespace RitzMain.Geometry.AffineInterpolation
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem hull_subset_of_vertices (b : AffineBasis ι ℝ E) {S : Set E}
    (hS : Convex ℝ S) (hb : ∀ i, b i ∈ S) : convexHull ℝ (range b) ⊆ S := by
  apply convexHull_min _ hS
  rintro _ ⟨i, rfl⟩
  exact hb i

theorem vertex_remainder_norm_le {f : E → F} {S : Set E} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hK : LipschitzOnWith K (fderiv ℝ f) S) (b : AffineBasis ι ℝ E)
    (hb : ∀ i, b i ∈ S) {x : E} (hx : x ∈ S) {H : ℝ} (hH : 0 ≤ H)
    (hdiam : ∀ i, ‖b i - x‖ ≤ H) (i : ι) :
    ‖f (b i) - f x - (fderiv ℝ f x) (b i - x)‖ ≤ (K : ℝ) * H^2 := by
  exact (first_order_remainder_le_of_lipschitz_fderiv hS hf hK hx (hb i)).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hH).mpr (hdiam i)) K.coe_nonneg)

theorem nodal_error_le_quadratic {f : E → F} {S : Set E} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hK : LipschitzOnWith K (fderiv ℝ f) S) (b : AffineBasis ι ℝ E)
    (hb : ∀ i, b i ∈ S) {x : E} (hx : x ∈ convexHull ℝ (range b))
    {H : ℝ} (hH : 0 ≤ H) (hdiam : ∀ i, ‖b i - x‖ ≤ H) :
    ‖nodal b (f ∘ b) x - f x‖ ≤ (K : ℝ) * H^2 := by
  rw [nodal_error_eq_remainder b f x (fderiv ℝ f x)]
  exact nodal_norm_le b _ hx (vertex_remainder_norm_le hS hf hK b hb
    (hull_subset_of_vertices b hS hb hx) hH hdiam)

theorem nodal_fderiv_error_le_quadratic {f : E → F} {S : Set E} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hK : LipschitzOnWith K (fderiv ℝ f) S) (b : AffineBasis ι ℝ E)
    (hb : ∀ i, b i ∈ S) {x : E} (hx : x ∈ convexHull ℝ (range b))
    {H : ℝ} (hH : 0 ≤ H) (hdiam : ∀ i, ‖b i - x‖ ≤ H) :
    ‖fderiv ℝ (nodal b (f ∘ b)) x - fderiv ℝ f x‖ ≤
      (∑ i, ‖coordDerivative b i‖) * ((K : ℝ) * H^2) := by
  rw [nodal_fderiv, nodalDerivative_sub_firstOrder b f x (fderiv ℝ f x)]
  refine (nodalDerivative_norm_le b _).trans ?_
  calc
    (∑ i, ‖coordDerivative b i‖ *
        ‖f (b i) - f x - (fderiv ℝ f x) (b i - x)‖) ≤
        ∑ i, ‖coordDerivative b i‖ * ((K : ℝ) * H^2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (vertex_remainder_norm_le hS hf hK b hb
        (hull_subset_of_vertices b hS hb hx) hH hdiam i) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem nodal_fderiv_error_le_linear_scale {f : E → F} {S : Set E} {K : ℝ≥0}
    (hS : Convex ℝ S) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hK : LipschitzOnWith K (fderiv ℝ f) S) (b : AffineBasis ι ℝ E)
    (hb : ∀ i, b i ∈ S) {x : E} (hx : x ∈ convexHull ℝ (range b))
    {H : ℝ} (hH : 0 ≤ H) (hdiam : ∀ i, ‖b i - x‖ ≤ H)
    {C : ℝ} (hcoord : (∑ i, ‖coordDerivative b i‖) * H ≤ C) :
    ‖fderiv ℝ (nodal b (f ∘ b)) x - fderiv ℝ f x‖ ≤ C * (K : ℝ) * H := by
  calc
    _ ≤ (∑ i, ‖coordDerivative b i‖) * ((K : ℝ) * H^2) :=
      nodal_fderiv_error_le_quadratic hS hf hK b hb hx hH hdiam
    _ = ((∑ i, ‖coordDerivative b i‖) * H) * ((K : ℝ) * H) := by ring
    _ ≤ C * ((K : ℝ) * H) := mul_le_mul_of_nonneg_right hcoord
      (mul_nonneg K.coe_nonneg hH)
    _ = _ := (mul_assoc _ _ _).symm

theorem nodal_error_le_lipschitz {f : E → F} {S : Set E} {K : ℝ≥0}
    (hS : Convex ℝ S) (hK : LipschitzOnWith K f S) (b : AffineBasis ι ℝ E)
    (hb : ∀ i, b i ∈ S) {x : E} (hx : x ∈ convexHull ℝ (range b))
    {H : ℝ} (hdiam : ∀ i, ‖b i - x‖ ≤ H) :
    ‖nodal b (f ∘ b) x - f x‖ ≤ (K : ℝ) * H := by
  have hxS := hull_subset_of_vertices b hS hb hx
  rw [nodal_error_eq_remainder b f x (0 : E →L[ℝ] F)]
  apply nodal_norm_le b _ hx
  intro i
  simp only [zero_apply, sub_zero]
  have hpoint : ‖f (b i) - f x‖ ≤ (K : ℝ) * ‖b i - x‖ := by
    simpa only [dist_eq_norm] using hK.dist_le_mul (b i) (hb i) x hxS
  exact hpoint.trans
    (mul_le_mul_of_nonneg_left (hdiam i) K.coe_nonneg)

theorem nodal_fderiv_norm_le_lipschitz {f : E → F} {S : Set E} {K : ℝ≥0}
    (hK : LipschitzOnWith K f S) (b : AffineBasis ι ℝ E) (hb : ∀ i, b i ∈ S)
    (j : ι) {H : ℝ} (hdiam : ∀ i, ‖b i - b j‖ ≤ H) (x : E) :
    ‖fderiv ℝ (nodal b (f ∘ b)) x‖ ≤
      (∑ i, ‖coordDerivative b i‖) * ((K : ℝ) * H) := by
  have he := nodalDerivative_sub_firstOrder b f (b j) (0 : E →L[ℝ] F)
  simp only [sub_zero, zero_apply] at he
  rw [nodal_fderiv, he]
  refine (nodalDerivative_norm_le b _).trans ?_
  calc
    (∑ i, ‖coordDerivative b i‖ * ‖f (b i) - f (b j)‖) ≤
        ∑ i, ‖coordDerivative b i‖ * ((K : ℝ) * H) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hpoint : ‖f (b i) - f (b j)‖ ≤ (K : ℝ) * ‖b i - b j‖ := by
        simpa only [dist_eq_norm] using hK.dist_le_mul (b i) (hb i) (b j) (hb j)
      exact hpoint.trans
        (mul_le_mul_of_nonneg_left (hdiam i) K.coe_nonneg)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem nodal_fderiv_norm_le_lipschitz_scaled {f : E → F} {S : Set E} {K : ℝ≥0}
    (hK : LipschitzOnWith K f S) (b : AffineBasis ι ℝ E) (hb : ∀ i, b i ∈ S)
    (j : ι) {H C : ℝ} (hdiam : ∀ i, ‖b i - b j‖ ≤ H)
    (hcoord : (∑ i, ‖coordDerivative b i‖) * H ≤ C) (x : E) :
    ‖fderiv ℝ (nodal b (f ∘ b)) x‖ ≤ C * (K : ℝ) := by
  calc
    _ ≤ (∑ i, ‖coordDerivative b i‖) * ((K : ℝ) * H) :=
      nodal_fderiv_norm_le_lipschitz hK b hb j hdiam x
    _ = ((∑ i, ‖coordDerivative b i‖) * H) * (K : ℝ) := by ring
    _ ≤ C * (K : ℝ) := mul_le_mul_of_nonneg_right hcoord K.coe_nonneg

/-- A single actual C2 macro map has constants before every physical affine
subsimplex and scale. Its coordinate-gradient factor remains explicit. -/
theorem exists_C2_interpolation_constant {f : E → F} {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hconv : Convex ℝ S) (hSU : S ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ f) S ∧
      ∀ (b : AffineBasis ι ℝ E), (∀ i, b i ∈ S) →
        ∀ x ∈ convexHull ℝ (range b), ∀ H : ℝ, 0 ≤ H → (∀ i, ‖b i - x‖ ≤ H) →
          ‖nodal b (f ∘ b) x - f x‖ ≤ (K : ℝ) * H^2 ∧
          ‖fderiv ℝ (nodal b (f ∘ b)) x - fderiv ℝ f x‖ ≤
            (∑ i, ‖coordDerivative b i‖) * ((K : ℝ) * H^2) := by
  obtain ⟨K, hK, _hrem⟩ := exists_lipschitz_fderiv_and_quadratic_remainder hU hS hconv hSU hf
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x := fun x hx =>
    (hf.contDiffAt (hU.mem_nhds (hSU hx))).differentiableAt (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro b hb x hx H hH hdiam
  exact ⟨nodal_error_le_quadratic hconv hdiff hK b hb hx hH hdiam,
    nodal_fderiv_error_le_quadratic hconv hdiff hK b hb hx hH hdiam⟩

end
end RitzMain.Geometry.AffineInterpolation
