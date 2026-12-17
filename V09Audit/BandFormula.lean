import V09Audit.BandPerturb

noncomputable section
set_option autoImplicit false
namespace RitzPk.BandPerturb
open Set
variable {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace P]

/-- Exact divided objective. A is the zero-width strip action, D the change
of its cell terms, R the condensed receiver energy. -/
def objective (A : RealAction (X × Y)) (T : Y →ₗ[ℝ] X)
    (S : RealAction X) (R D : RealAction (X × Y)) (t : ℝ) : RealAction (X × Y) :=
  let x := LinearMap.fst ℝ X Y
  let v := T.comp (LinearMap.snd ℝ X Y)
  A + pullAction S (x+v) - pullAction S x - pullAction S v + D + t • (pullAction S v + R)

theorem objective_diag (A : RealAction (X × Y)) (T : Y →ₗ[ℝ] X)
    (S : RealAction X) (hs : actionSymmetric S) (R D : RealAction (X × Y))
    (t : ℝ) (z : X × Y) :
    objective A T S R D t z z =
      A z z + 2*S z.1 (T z.2) + D z z + t*(S (T z.2) (T z.2) + R z z) := by
  simp only [objective,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    smul_eq_mul,pullAction_apply,LinearMap.comp_apply,LinearMap.fst_apply,
    LinearMap.snd_apply,map_add,hs (T z.2) z.1]
  ring

theorem original (A : RealAction (X × Y)) (T : Y →ₗ[ℝ] X)
    (S : RealAction X) (hs : actionSymmetric S) (R D : RealAction (X × Y))
    (t : ℝ) (z : X × Y) :
    S z.1 z.1 + t * objective A T S R D t z z =
      t*(A z z + D z z) + S (z.1 + t • T z.2) (z.1 + t • T z.2) + t^2*R z z := by
  rw [objective_diag A T S hs]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs (T z.2) z.1]
  ring

theorem objective_symm {A R D : RealAction (X × Y)} (T : Y →ₗ[ℝ] X)
    {S : RealAction X} (ha : actionSymmetric A) (hs : actionSymmetric S)
    (hr : actionSymmetric R) (hd : actionSymmetric D) (t : ℝ) :
    actionSymmetric (objective A T S R D t) := by
  intro z w
  simp only [objective,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    pullAction_apply,LinearMap.comp_apply,LinearMap.fst_apply,LinearMap.snd_apply]
  rw [ha z w,hr z w,hd z w,hs (z.1 + T z.2) (w.1 + T w.2),hs z.1 w.1,hs (T z.2) (T w.2)]

/-- Cell integrand identity. b and c are the derivatives of the lift, f is
the lower tangential derivative, a and d the normal and tangential
derivatives of the material displacement. -/
theorem density (l f b c a d t : ℝ) (hl : 0 < l) (ht : 0 < 1+t*d) :
    l*(f+t*b)^2/(1+t*d) + (1+t*d)/l*(c-a*(f+t*b)/(1+t*d))^2 =
    (l*f^2+(c-a*f)^2/l) + t/(1+t*d) *
      ((2*l*f*b + 2*(c-a*f)*(d*c-a*b)/l - d*(l*f^2+(c-a*f)^2/l)) +
      t*(l*b^2+(d*c-a*b)^2/l)) := by
  field_simp
  ring

theorem transfers (T : Y →ₗ[ℝ] X) (R : (X × Y) →ₗ[ℝ] X)
    {x : X} {y y₀ : Y} {C M t : ℝ} (ht : 0 ≤ t)
    (h : ‖y-y₀‖ ≤ C*t*‖x‖) (hm : 0 ≤ M)
    (hT : ∀ y, ‖T y‖ ≤ M*‖y‖) (hR : ∀ z, ‖R z‖ ≤ M*‖z‖) :
    ‖(x + t • T y) - (x + t • T y₀)‖ ≤ (M*C)*t^2*‖x‖ ∧
    ‖t • R (x,y) - t • R (x,y₀)‖ ≤ (M*C)*t^2*‖x‖ := by
  have b : t*(M*‖y-y₀‖) ≤ M*C*t^2*‖x‖ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hm) ht).trans_eq (by ring)
  constructor
  · rw [add_sub_add_left_eq_sub,← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left (hT _) ht).trans b
  · rw [← smul_sub,← map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    apply (mul_le_mul_of_nonneg_left (hR _) ht).trans
    simpa [Prod.norm_def] using b

end RitzPk.BandPerturb
end
