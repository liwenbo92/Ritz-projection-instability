import RitzPk.Completion.Core.PhysicalFieldEnergy
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {d : ℕ}

def coordinateCompressionLinear (j : Fin d) (h : ℝ) : E d →ₗ[ℝ] E d where
  toFun x := WithLp.toLp 2 (fun i => (if i = j then h else 1)*x i)
  map_add' x y := by
    ext i
    change (if i = j then h else 1)*(x i+y i) =
      (if i = j then h else 1)*x i+(if i = j then h else 1)*y i
    ring
  map_smul' r x := by
    ext i
    change (if i = j then h else 1)*(r*x i) = r*((if i = j then h else 1)*x i)
    ring

@[simp] theorem coordinateCompressionLinear_apply_coordinate
    (j : Fin d) (h : ℝ) (x : E d) (i : Fin d) :
    coordinateCompressionLinear j h x i = (if i = j then h else 1)*x i := rfl

/-- The physical displacement formula used by the material mesh. -/
theorem coordinateCompressionLinear_apply
    (j : Fin d) (h : ℝ) (x : E d) :
    coordinateCompressionLinear j h x =
      x+((h-1)*x j) • EuclideanSpace.basisFun (Fin d) ℝ j := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [coordinateCompressionLinear_apply_coordinate, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.basisFun_apply]
    <;> ring
  · simp [coordinateCompressionLinear_apply_coordinate, PiLp.add_apply,
      PiLp.smul_apply, EuclideanSpace.basisFun_apply, hij, Ne.symm hij]

theorem coordinateCompressionLinear_basis
    (j : Fin d) (h : ℝ) :
    coordinateCompressionLinear j h (EuclideanSpace.basisFun (Fin d) ℝ j) =
      h • EuclideanSpace.basisFun (Fin d) ℝ j := by
  ext i
  by_cases hij : i = j
  · subst i
    simp [EuclideanSpace.basisFun_apply, PiLp.smul_apply]
  · simp [EuclideanSpace.basisFun_apply, PiLp.smul_apply, hij, Ne.symm hij]

theorem coordinateCompressionLinear_injective
    (j : Fin d) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (coordinateCompressionLinear j h) := by
  intro x y hxy
  ext i
  have hi := congrArg (fun z : E d => z i) hxy
  by_cases hij : i = j
  · apply mul_left_cancel₀ hh
    simpa only [coordinateCompressionLinear_apply_coordinate, if_pos hij] using hi
  · simpa only [coordinateCompressionLinear_apply_coordinate, if_neg hij, one_mul] using hi

/-- The determinant is computed in the existing Euclidean orthonormal
basis; all tangential diagonal entries are one. -/
theorem coordinateCompressionLinear_det (j : Fin d) (h : ℝ) :
    LinearMap.det (coordinateCompressionLinear j h) = h := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hm : LinearMap.toMatrix b b (coordinateCompressionLinear j h) =
      Matrix.diagonal (fun i : Fin d => if i = j then h else 1) := by
    ext a c
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis]
    by_cases hac : a = c
    · subst c
      simp [EuclideanSpace.basisFun_apply, Matrix.diagonal_apply]
    · simp [EuclideanSpace.basisFun_apply, Matrix.diagonal_apply, hac, Ne.symm hac]
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]
  simp

/-- Exact physical change of variables for one compressed cell. -/
theorem coordinateCompression_integral_image
    (j : Fin d) {h : ℝ} (hh : 0 < h)
    {S : Set (E d)} (hS : MeasurableSet S) (f : E d → ℝ) :
    (∫ x in coordinateCompressionLinear j h '' S, f x) =
      h * ∫ x in S, f (coordinateCompressionLinear j h x) := by
  let L := (coordinateCompressionLinear j h).toContinuousLinearMap
  have hid := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt)
    (coordinateCompressionLinear_injective j hh.ne').injOn f
  change (∫ x in coordinateCompressionLinear j h '' S, f x) =
    ∫ x in S, |LinearMap.det (coordinateCompressionLinear j h)| •
      f (coordinateCompressionLinear j h x) at hid
  simpa only [coordinateCompressionLinear_det,
    abs_of_pos hh, smul_eq_mul, integral_const_mul] using hid

/-- Differentiate the complete cell identity at an interior point.
Interfaces require no pointwise derivative assertion. -/
theorem coordinateCompression_directional_identity
    (j : Fin d) (h : ℝ) {S : Set (E d)}
    {u v : E d → ℝ} (hv : Differentiable ℝ v)
    (heq : EqOn (fun x => v (coordinateCompressionLinear j h x)) u S)
    {x : E d} (hx : x ∈ interior S) :
    inner ℝ (gradient u x) (EuclideanSpace.basisFun (Fin d) ℝ j) =
      h*inner ℝ (gradient v (coordinateCompressionLinear j h x))
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  let L := (coordinateCompressionLinear j h).toContinuousLinearMap
  have hnear : (fun y => v (L y)) =ᶠ[𝓝 x] u := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact heq (interior_subset hy)
  have hder : fderiv ℝ u x = (fderiv ℝ v (L x)).comp L := by
    rw [← hnear.fderiv_eq]
    exact ((hv (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  rw [inner_gradient_left, inner_gradient_left, hder]
  change (fderiv ℝ v (L x))
      (coordinateCompressionLinear j h (EuclideanSpace.basisFun (Fin d) ℝ j)) = _
  rw [coordinateCompressionLinear_basis, map_smul] <;> rfl

/-- Cauchy--Schwarz is applied to the unit physical normal. -/
theorem coordinate_inner_sq_le_energy (j : Fin d) (w : E d) :
    (inner ℝ w (EuclideanSpace.basisFun (Fin d) ℝ j))^2 ≤ inner ℝ w w := by
  have he : ‖EuclideanSpace.basisFun (Fin d) ℝ j‖ = 1 :=
    (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one j
  have hcs : |inner ℝ w (EuclideanSpace.basisFun (Fin d) ℝ j)| ≤ ‖w‖ := by
    simpa only [he, mul_one] using
      abs_real_inner_le_norm w (EuclideanSpace.basisFun (Fin d) ℝ j)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hcs
  simpa only [sq_abs, real_inner_self_eq_norm_sq] using hsq

/-- The desired lower bound is an integral estimate on the actual image
cell. Both integrands are integrable before monotonicity is invoked. -/
theorem coordinateCompression_normal_energy_le
    (j : Fin d) {h : ℝ} (hh : 0 < h)
    {S : Set (E d)} (hcompact : IsCompact S) (hconvex : Convex ℝ S)
    {u v : E d → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (heq : EqOn (fun x => v (coordinateCompressionLinear j h x)) u S) :
    (∫ x in S, inner ℝ (gradient u x) (EuclideanSpace.basisFun (Fin d) ℝ j) *
      inner ℝ (gradient u x) (EuclideanSpace.basisFun (Fin d) ℝ j)) ≤
      h * ∫ x in coordinateCompressionLinear j h '' S,
        inner ℝ (gradient v x) (gradient v x) := by
  let L := (coordinateCompressionLinear j h).toContinuousLinearMap
  let e := EuclideanSpace.basisFun (Fin d) ℝ j
  let F : E d → ℝ := fun x => inner ℝ (gradient v (L x)) (gradient v (L x))
  have hcu : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hu.continuous_fderiv (by norm_num))
  have hcv : Continuous (gradient v) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hv.continuous_fderiv (by norm_num))
  have hiu : IntegrableOn (fun x => inner ℝ (gradient u x) e *
      inner ℝ (gradient u x) e) S :=
    ((hcu.inner continuous_const).mul (hcu.inner continuous_const)).continuousOn.integrableOn_compact hcompact
  have hiF : IntegrableOn F S :=
    ((hcv.comp L.continuous).inner (hcv.comp L.continuous)).continuousOn.integrableOn_compact hcompact
  have hpoint : ∀ᵐ x ∂volume.restrict S,
      inner ℝ (gradient u x) e * inner ℝ (gradient u x) e ≤ h^2*F x := by
    rw [convex_restrictVolume_eq_interior S hconvex]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    have hd := coordinateCompression_directional_identity j h
      (hv.differentiable (by norm_num)) heq hx
    have hs := coordinate_inner_sq_le_energy j (gradient v (L x))
    change inner ℝ (gradient u x) e = h*inner ℝ (gradient v (L x)) e at hd
    calc
      inner ℝ (gradient u x) e * inner ℝ (gradient u x) e =
          h^2*(inner ℝ (gradient v (L x)) e)^2 := by rw [hd]; ring
      _ ≤ h^2*F x := mul_le_mul_of_nonneg_left hs (sq_nonneg h)
  calc
    _ ≤ ∫ x in S, h^2*F x := integral_mono_ae hiu (hiF.const_mul _) hpoint
    _ = h^2*∫ x in S, F x := integral_const_mul _ _
    _ = h * ∫ x in coordinateCompressionLinear j h '' S,
        inner ℝ (gradient v x) (gradient v x) := by
      rw [coordinateCompression_integral_image j hh hcompact.measurableSet]
      change h^2*(∫ x in S, F x) = h*(h*(∫ x in S, F x))
      ring

end RitzPk.Completion
