import RitzPk.Response.QuadraticMinimization
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Bellman

variable {W Z : Type*} [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z]

/-- For a symmetric PSD action, its zero diagonal is its actual linear
kernel.  Polarization is over all directions in the complete space. -/
theorem zero_diagonal_iff_mem_kernel (R : RealAction W)
    (hR : actionSymmetric R) (hpos : actionPSD R) (w : W) :
    R w w = 0 ↔ w ∈ LinearMap.ker R := by
  constructor
  · intro hw
    change R w = 0
    ext v
    apply variation_linear_zero (hpos v)
    intro t
    have h := hpos (w+t • v)
    rw [action_expand R hR, hw, zero_add] at h
    exact h
  · intro hw
    change R w = 0 at hw
    simp only [hw, LinearMap.zero_apply]

/-- Attainment on every state fibre produces one linear section of the
whole residual kernel.  Independent choices on a basis are extended by
the ordinary basis constructor; all subsequent values remain in the
kernel because that is the codomain of the constructed map. -/
theorem exists_linear_null_section (R : RealAction W)
    (hR : actionSymmetric R) (hpos : actionPSD R) (π : W →ₗ[ℝ] Z)
    (hattain : ∀ z, ∃ w, π w = z ∧ R w w = 0) :
    ∃ L : Z →ₗ[ℝ] W, (∀ z, π (L z) = z) ∧ (∀ z, R (L z) (L z) = 0) := by
  classical
  let b := Module.Free.chooseBasis ℝ Z
  choose w hw hzero using fun i => hattain (b i)
  let v : Module.Free.ChooseBasisIndex ℝ Z → LinearMap.ker R :=
    fun i => ⟨w i, (zero_diagonal_iff_mem_kernel R hR hpos (w i)).mp (hzero i)⟩
  let L₀ : Z →ₗ[ℝ] LinearMap.ker R := b.constr ℝ v
  let L : Z →ₗ[ℝ] W := (LinearMap.ker R).subtype.comp L₀
  have hsection : π.comp L = LinearMap.id := by
    apply b.ext
    intro i
    change π ((b.constr ℝ v) (b i)).val = b i
    simpa only [Module.Basis.constr_basis, v] using hw i
  refine ⟨L, ?_, ?_⟩
  · intro z
    exact congrArg (fun f : Z →ₗ[ℝ] Z => f z) hsection
  · intro z
    exact (zero_diagonal_iff_mem_kernel R hR hpos (L z)).mpr (L₀ z).property

/-- The residual's polarized action.  Its mixed storage term is
symmetrized before any kernel or complex-mode argument is used. -/
def residualAction (Q : RealAction W) (P : RealAction Z)
    (π D : W →ₗ[ℝ] Z) : RealAction W where
  toFun u :=
    { toFun := fun v => Q u v + P (π u) (D v) + P (π v) (D u)
      map_add' v w := by simp only [map_add, LinearMap.add_apply]; ring
      map_smul' r v := by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring }
  map_add' u v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    ring
  map_smul' r u := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem residualAction_symmetric (Q : RealAction W) (hQ : actionSymmetric Q)
    (P : RealAction Z) (π D : W →ₗ[ℝ] Z) :
    actionSymmetric (residualAction Q P π D) := by
  intro u v
  change Q u v + P (π u) (D v) + P (π v) (D u) =
    Q v u + P (π v) (D u) + P (π u) (D v)
  rw [hQ u v]
  ring

@[simp] theorem residualAction_diagonal (Q : RealAction W)
    (P : RealAction Z) (π D : W →ₗ[ℝ] Z) (w : W) :
    residualAction Q P π D w w = Q w w + 2 * P (π w) (D w) := by
  change Q w w + P (π w) (D w) + P (π w) (D w) = _
  ring

/-- Complete attained residuals yield a linear legal null feedback.
This statement is the null-lift conclusion, without any stability
assumption or conclusion concealed in a record. -/
theorem exists_null_feedback (Q : RealAction W) (hQ : actionSymmetric Q)
    (P : RealAction Z) (π D : W →ₗ[ℝ] Z)
    (hnonneg : ∀ w, 0 ≤ Q w w + 2*P (π w) (D w))
    (hattain : ∀ z, ∃ w, π w = z ∧ Q w w + 2*P (π w) (D w) = 0) :
    ∃ L : Z →ₗ[ℝ] W, (∀ z, π (L z) = z) ∧
      (∀ z, Q (L z) (L z) + 2*P z ((D.comp L) z) = 0) := by
  obtain ⟨L, hsection, hnull⟩ := exists_linear_null_section
    (residualAction Q P π D) (residualAction_symmetric Q hQ P π D)
    (by intro w; simpa only [residualAction_diagonal] using hnonneg w) π
    (by intro z; simpa only [residualAction_diagonal] using hattain z)
  refine ⟨L, hsection, ?_⟩
  intro z
  simpa only [residualAction_diagonal, hsection, LinearMap.comp_apply] using hnull z

/-- A complex eigenmode is represented by its two real components.
The imaginary cross terms cancel by symmetry of P.  Thus no complex
coordinate convention or bilinear/Hermitian confusion enters the sign
argument. -/
theorem null_feedback_eigenmode_identity (Q : RealAction W)
    (P : RealAction Z) (hP : actionSymmetric P) (L : Z →ₗ[ℝ] W)
    (G : Module.End ℝ Z)
    (hnull : ∀ z, Q (L z) (L z) + 2*P z (G z) = 0)
    (a b : ℝ) (x y : Z)
    (hx : G x = a • x-b • y) (hy : G y = b • x+a • y) :
    Q (L x) (L x) + Q (L y) (L y) + 2*a*(P x x+P y y) = 0 := by
  have h1 := hnull x
  have h2 := hnull y
  rw [hx] at h1
  rw [hy] at h2
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
  rw [hP y x] at h2
  nlinarith

/-- Nonnegative real growth in a null-feedback eigenmode forces both
real cost diagonals to vanish.  Excluding such modes is still a separate
mathematical step; nonnegativity alone does not provide that exclusion. -/
theorem null_feedback_eigenmode_zero_cost (Q : RealAction W) (hQ : actionPSD Q)
    (P : RealAction Z) (hP : actionSymmetric P) (hPpos : actionPSD P)
    (L : Z →ₗ[ℝ] W) (G : Module.End ℝ Z)
    (hnull : ∀ z, Q (L z) (L z) + 2*P z (G z) = 0)
    (a b : ℝ) (ha : 0 ≤ a) (x y : Z)
    (hx : G x = a • x-b • y) (hy : G y = b • x+a • y) :
    Q (L x) (L x) = 0 ∧ Q (L y) (L y) = 0 := by
  have hid := null_feedback_eigenmode_identity Q P hP L G hnull a b x y hx hy
  have hstorage : 0 ≤ 2*a*(P x x+P y y) :=
    mul_nonneg (mul_nonneg (by norm_num) ha) (add_nonneg (hPpos x) (hPpos y))
  have hqx := hQ (L x)
  have hqy := hQ (L y)
  constructor <;> linarith

end RitzPk.Completion.Bellman
