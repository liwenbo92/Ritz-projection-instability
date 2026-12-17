import RitzPk.Completion.Planar.MixedResolvent
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open Polynomial

/-- Compute the column by integrating each shifted power directly.
    The index j represents the degree j+1, including the linear test. -/
theorem mixed_mode_v09 {alpha : ℝ} (ha : alpha < 2/3) (k j : ℕ) (hj : j+1 ≤ k) :
    ∃ F : totalDegreeSpace 1 k,
      (∀ t, lineValue F t = (t-alpha)^(j+1)) ∧
      lineValue (lineDerivative F) 0 = ((j:ℝ)+1)*(-alpha)^j ∧
      mixedFunctional alpha F = planarB alpha * endpointRate alpha * alpha *
        lineValue (lineDerivative F) 0 / (endpointDimension k * (endpointRate alpha + (j+1:ℝ))) ∧
      mixedFunctional alpha (characteristicVelocity (by omega) alpha F) =
        -((j:ℝ)+1) * mixedFunctional alpha F := by
  let p : Polynomial ℝ := (X-C alpha)^(j+1)
  have hp : p.natDegree ≤ k := by
    unfold p
    rw [natDegree_pow,natDegree_X_sub_C]
    simpa using hj
  let F := lineOfPolynomial p hp
  have hv (t : ℝ) : lineValue F t = (t-alpha)^(j+1) := by simp [F,p]
  have hd (t : ℝ) : lineValue (lineDerivative F) t = ((j:ℝ)+1)*(t-alpha)^j := by
    rw [lineDerivative_value]
    simp [F,p,derivative_pow]
  have he (r : ℝ) : lineValue (lineDerivative F) (alpha*(1-r)) =
      r^j*lineValue (lineDerivative F) 0 := by
    rw [hd,hd,zero_sub,show alpha*(1-r)-alpha = r*(-alpha) by ring,mul_pow]
    ring
  have hω := endpointRate_pos ha
  have hD := endpointDimension_pos (k := k) (by omega)
  have hωj : 0 < endpointRate alpha + (j+1:ℝ) := by positivity
  have hi : mixedFunctional alpha F = planarB alpha * endpointRate alpha * alpha *
        lineValue (lineDerivative F) 0 / (endpointDimension k * (endpointRate alpha + (j+1:ℝ))) := by
    unfold mixedFunctional
    simp_rw [he,← mul_assoc]
    rw [intervalIntegral.integral_mul_const,weighted_power_integral _ hω,
      ← planarB_endpointRate_sq ha,add_assoc (endpointRate alpha)]
    field_simp
  refine ⟨F,hv,by rw [hd,zero_sub],hi,?_⟩
  have h := mixedFunctional_resolvent (by omega) ha F
  rw [hi] at h ⊢
  rw [sub_eq_iff_eq_add.mp h]
  field_simp
  ring

end RitzPk.Completion.Planar
