import RitzPk.Response.ActionComparison
import RitzPk.Response.FiniteTree

noncomputable section
set_option autoImplicit false

namespace RitzPk
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Pull the two input vectors back to the coordinate plane. This avoids
a finite-dimensional hypothesis on the ambient module. -/
private theorem action_cauchy_in_plane (L : RealAction X)
    (hs : actionSymmetric L) (hp : actionPSD L) (x y : X) :
    (L x y)^2 ≤ L x x * L y y := by
  let T : ℝ × ℝ →ₗ[ℝ] X :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
  have h := action_cauchy_sq (pullAction L T) (pullAction_symm L hs T)
    (pullAction_psd L hp T) (1, 0) (0, 1)
  simpa [T] using h

theorem positiveAction_abs_le_sqrt (S : RealAction X)
    (hs : actionSymmetric S) (hp : actionPSD S) (x y : X) :
    |S x y| ≤ Real.sqrt (S x x)*Real.sqrt (S y y) := by
  have h := action_cauchy_in_plane S hs hp x y
  have he : (Real.sqrt (S x x)*Real.sqrt (S y y))^2 = S x x*S y y := by
    rw [mul_pow,Real.sq_sqrt (hp x),Real.sq_sqrt (hp y)]
  rw [← he,← sq_abs] at h
  have hnonneg := mul_nonneg (Real.sqrt_nonneg (S x x)) (Real.sqrt_nonneg (S y y))
  nlinarith [abs_nonneg (S x y)]

theorem positiveAction_dominated_abs (S B : RealAction X)
    (hS : actionPSD S) (hBs : actionSymmetric B) (hBp : actionPSD B)
    (a : ℝ) (ha : 0 ≤ a) (hdom : ∀ z, B z z ≤ a*S z z) (x y : X) :
    |B x y| ≤ a*Real.sqrt (S x x)*Real.sqrt (S y y) := by
  have hcs := action_cauchy_in_plane B hBs hBp x y
  have hprod := mul_le_mul (hdom x) (hdom y) (hBp y) (mul_nonneg ha (hS x))
  have he : (a*Real.sqrt (S x x)*Real.sqrt (S y y))^2 =
      (a*S x x)*(a*S y y) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (hS x),Real.sq_sqrt (hS y)]
    ring
  have h := hcs.trans hprod
  rw [← he,← sq_abs] at h
  have hnonneg : 0 ≤ a*Real.sqrt (S x x)*Real.sqrt (S y y) := by positivity
  nlinarith [abs_nonneg (B x y)]

theorem relativeAction_mixed_bound (S D : RealAction X)
    (hSs : actionSymmetric S) (hSp : actionPSD S) (hDs : actionSymmetric D)
    (a : ℝ) (ha : 0 ≤ a)
    (hlower : ∀ z, -(a*S z z) ≤ D z z)
    (hupper : ∀ z, D z z ≤ a*S z z) (x y : X) :
    |D x y| ≤ 3*a*Real.sqrt (S x x)*Real.sqrt (S y y) := by
  let B : RealAction X := D+a • S
  have hBs : actionSymmetric B := by
    intro u v
    change D u v+a*S u v = D v u+a*S v u
    rw [hDs u v,hSs u v]
  have hBp : actionPSD B := by
    intro u
    change 0 ≤ D u u+a*S u u
    linarith [hlower u]
  have hBdom (u : X) : B u u ≤ (2*a)*S u u := by
    change D u u+a*S u u ≤ _
    linarith [hupper u]
  have hB := positiveAction_dominated_abs S B hSp hBs hBp (2*a)
    (by positivity) hBdom x y
  have hS := positiveAction_abs_le_sqrt S hSs hSp x y
  have hD : D x y = B x y-a*S x y := by
    change D x y = (D x y+a*S x y)-a*S x y
    ring
  calc
    |D x y| ≤ |B x y|+a*|S x y| := by
      rw [hD]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg ha])
    _ ≤ (2*a)*Real.sqrt (S x x)*Real.sqrt (S y y)+
        a*(Real.sqrt (S x x)*Real.sqrt (S y y)) :=
      add_le_add hB (mul_le_mul_of_nonneg_left hS ha)
    _ = _ := by ring

namespace ResponseFrame
variable {H ι : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ X] [Fintype ι]
variable (F : ResponseFrame H X ι) (S : F.FixedResponse)

/-- The actual ordinary response bracket gives a complete mixed error,
with its geometric rate, before any choice of leaf depth. -/
theorem responseIter_mixed_error (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hc : 1 ≤ c) (hfloor : ∀ z, (1-θ)*S.S z z ≤ F.lower z z)
    (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C)
    (hdom : ∀ z, C z z ≤ c*S.S z z) (N : ℕ) (x y : X) :
    |((F.responseIter C hC N).val-S.S) x y| ≤
      3*c*θ^N*Real.sqrt (S.S x x)*Real.sqrt (S.S y y) := by
  let A := (F.responseIter C hC N).val
  have hDs : actionSymmetric (A-S.S) := by
    intro u v
    change A u v-S.S u v = A v u-S.S v u
    rw [F.responseIter_symm C hC hs N u v,S.symm u v]
  have hlo (z : X) : -(c*θ^N*S.S z z) ≤ (A-S.S) z z := by
    have hb := (F.responseIter_bracket S θ c hθ hθ1 hc hfloor C hC hs hdom N z).1
    change _ ≤ A z z-S.S z z
    have hnonneg := mul_nonneg (pow_nonneg hθ N) (S.psd z)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hnonneg]
  have hup (z : X) : (A-S.S) z z ≤ c*θ^N*S.S z z := by
    have hb := (F.responseIter_bracket S θ c hθ hθ1 hc hfloor C hC hs hdom N z).2
    change A z z-S.S z z ≤ _
    nlinarith [mul_nonneg (pow_nonneg hθ N) (S.psd z)]
  have h := relativeAction_mixed_bound S.S (A-S.S) S.symm S.psd hDs
    (c*θ^N) (mul_nonneg (by linarith) (pow_nonneg hθ N)) hlo hup x y
  convert h using 1 <;> ring

end ResponseFrame
end RitzPk
