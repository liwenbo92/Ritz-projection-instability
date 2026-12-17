import RitzPk.Completion.Core.FiniteRealStability
import RitzPk.Completion.Planar.BellmanFlowCompletion

/-!
# Exponential stability and complete planar value verification

The already proved arbitrary-frequency mode exclusion is applied to the
exact damped coefficient generator.  The finite real stability theorem
then controls its actual operator exponential.  Fixed continuous linear
maps reconstruct every F,q,c,H coefficient of both state and velocity.
Their bounds yield precisely the original `FullTrajectory.exponential`
field, after which the previously proved infinite-time Bellman argument
supplies the original full value record.

The auxiliary ambient coordinates still evolve by minus the identity on
the reconstruction kernel.  That extension affects no physical state;
neither a boundary block nor a generalized mode is deleted.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

/-- The original coefficient square is the sum over all four complete
coefficient blocks.  In particular this is not a projected seminorm. -/
theorem stateSq_eq_coefficient_sum (x : PlanarState k alpha) :
    stateSq x=∑ i : StateCoefficientIndex k, (stateCoefficientMap k alpha x i)^2 := by
  simp [stateCoefficientMap,stateCoefficient,stateSq,coefficientSq,
    Fintype.sum_prod_type,Fin.sum_univ_succ,add_assoc]

theorem stateSq_le_coefficient_norm (x : PlanarState k alpha) :
    stateSq x ≤ (Fintype.card (StateCoefficientIndex k) : ℝ)*
      ‖stateCoefficientMap k alpha x‖^2 := by
  rw [stateSq_eq_coefficient_sum]
  calc
    _ ≤ ∑ _i : StateCoefficientIndex k, ‖stateCoefficientMap k alpha x‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := norm_le_pi_norm (stateCoefficientMap k alpha x) i
      rw [Real.norm_eq_abs] at h
      have hsq := (sq_le_sq₀ (abs_nonneg (stateCoefficientMap k alpha x i))
        (norm_nonneg (stateCoefficientMap k alpha x))).mpr h
      simpa only [sq_abs] using hsq
    _ = _ := by simp

/-- Every actual linear reconstruction from the finite coefficient
space has a bound for the original full state square. -/
theorem stateSq_linear_reconstruction_le
    (L : StateCoefficientSpace k →ₗ[ℝ] PlanarState k alpha)
    (z : StateCoefficientSpace k) :
    stateSq (L z) ≤ (Fintype.card (StateCoefficientIndex k) : ℝ)*
      ‖LinearMap.toContinuousLinearMap ((stateCoefficientMap k alpha).comp L)‖^2*
        ‖z‖^2 := by
  let B : StateCoefficientSpace k →L[ℝ] StateCoefficientSpace k :=
    LinearMap.toContinuousLinearMap ((stateCoefficientMap k alpha).comp L)
  have hb : ‖stateCoefficientMap k alpha (L z)‖ ≤ ‖B‖*‖z‖ := B.le_opNorm z
  have hb2 : ‖stateCoefficientMap k alpha (L z)‖^2 ≤ ‖B‖^2*‖z‖^2 := by
    have hnonneg : 0 ≤ ‖B‖*‖z‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg (stateCoefficientMap k alpha (L z))) hnonneg).mpr hb
  calc
    _ ≤ (Fintype.card (StateCoefficientIndex k) : ℝ)*
        ‖stateCoefficientMap k alpha (L z)‖^2 := stateSq_le_coefficient_norm _
    _ ≤ (Fintype.card (StateCoefficientIndex k) : ℝ)*(‖B‖^2*‖z‖^2) :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ = _ := by dsimp [B]; ring

namespace AttainedBellmanEquation
variable (hk : 0 < k) (E : AttainedBellmanEquation (alpha := alpha) hk)

/-- The exact ambient coefficient operator is Hurwitz on its whole
finite-dimensional space, including its damped redundant complement. -/
theorem coefficientFeedback_exponential
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • coefficientFlowGenerator (E.feedback hk))‖ ≤
        C*Real.exp (-c*t) := by
  letI : Nonempty (StateCoefficientIndex k) :=
    ⟨(0,exponentOfNat (fun _ : Fin 1 => 0) (by simp))⟩
  exact FiniteRealStability.exists_exponential_envelope
    (coefficientFlowGenerator (E.feedback hk))
    (fun a b ha0 u v hu hv => E.coefficientFeedback_mode_zero hk ha ha' a b ha0 u v hu hv)

/-- Literal state-and-velocity decay for the constructed null flow.
Both reconstruction maps are fixed before time is quantified. -/
theorem nullFlow_exponential (ha : 0 < alpha) (ha' : alpha < 2/3)
    (x : PlanarState k alpha) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      stateSq (E.nullFlow hk x t)+stateSq (E.feedback hk (E.nullFlow hk x t)) ≤
        C^2*Real.exp (-2*c*t) := by
  obtain ⟨M,c,hM,hc,hflow⟩ := E.coefficientFeedback_exponential hk ha ha'
  let S := stateCoefficientSection k alpha
  let G := E.feedback hk
  let R : StateCoefficientSpace k →L[ℝ] StateCoefficientSpace k :=
    LinearMap.toContinuousLinearMap ((stateCoefficientMap k alpha).comp S)
  let V : StateCoefficientSpace k →L[ℝ] StateCoefficientSpace k :=
    LinearMap.toContinuousLinearMap ((stateCoefficientMap k alpha).comp (G.comp S))
  let K : ℝ := (Fintype.card (StateCoefficientIndex k) : ℝ)*(‖R‖^2+‖V‖^2)
  let D : ℝ := M*‖stateCoefficientMap k alpha x‖
  let C : ℝ := Real.sqrt (K*D^2)+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hD : 0 ≤ D := mul_nonneg hM.le (norm_nonneg _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCsq : K*D^2 ≤ C^2 := by
    have hs := Real.sq_sqrt (mul_nonneg hK (sq_nonneg D))
    have hn := Real.sqrt_nonneg (K*D^2)
    dsimp [C]
    nlinarith
  have hreconstruct (z : StateCoefficientSpace k) :
      stateSq (S z)+stateSq (G (S z)) ≤ K*‖z‖^2 := by
    have hstate := stateSq_linear_reconstruction_le S z
    have hvelocity := stateSq_linear_reconstruction_le (G.comp S) z
    change stateSq (S z) ≤
      (Fintype.card (StateCoefficientIndex k) : ℝ)*‖R‖^2*‖z‖^2 at hstate
    change stateSq (G (S z)) ≤
      (Fintype.card (StateCoefficientIndex k) : ℝ)*‖V‖^2*‖z‖^2 at hvelocity
    dsimp [K]
    nlinarith
  refine ⟨C,c,hC,hc,?_⟩
  intro t ht
  let z := coefficientFlow G x t
  have hz : ‖z‖ ≤ D*Real.exp (-c*t) := by
    calc
      ‖z‖ ≤ ‖NormedSpace.exp (t • coefficientFlowGenerator G)‖*
          ‖stateCoefficientMap k alpha x‖ :=
        (NormedSpace.exp (t • coefficientFlowGenerator G)).le_opNorm _
      _ ≤ (M*Real.exp (-c*t))*‖stateCoefficientMap k alpha x‖ :=
        mul_le_mul_of_nonneg_right (hflow t ht) (norm_nonneg _)
      _ = D*Real.exp (-c*t) := by dsimp [D]; ring
  have hz2 : ‖z‖^2 ≤ D^2*Real.exp (-2*c*t) := by
    have hnonneg : 0 ≤ D*Real.exp (-c*t) := mul_nonneg hD (Real.exp_pos _).le
    have hsq : (D*Real.exp (-c*t))^2=D^2*Real.exp (-2*c*t) := by
      calc
        _ = D^2*(Real.exp (-c*t)*Real.exp (-c*t)) := by ring
        _ = D^2*Real.exp ((-c*t)+(-c*t)) := by rw [Real.exp_add]
        _ = _ := by congr 2; ring
    rw [← hsq]
    exact (sq_le_sq₀ (norm_nonneg z) hnonneg).mpr hz
  change stateSq (S z)+stateSq (G (S z)) ≤ C^2*Real.exp (-2*c*t)
  calc
    _ ≤ K*‖z‖^2 := hreconstruct z
    _ ≤ K*(D^2*Real.exp (-2*c*t)) := mul_le_mul_of_nonneg_left hz2 hK
    _ = (K*D^2)*Real.exp (-2*c*t) := by ring
    _ ≤ C^2*Real.exp (-2*c*t) :=
      mul_le_mul_of_nonneg_right hCsq (Real.exp_pos _).le

/-- The complete attained value, with minimizing trajectories in the
unchanged original exponentially decaying C1 class and its universal
lower bound proved by the inherited infinite-time verification. -/
def stableValue (ha : 0 < alpha) (ha' : alpha < 2/3) :
    FullBellmanValue (alpha := alpha) hk :=
  E.valueOfNullFlowEnvelope hk (E.nullFlow_exponential hk ha ha')

@[simp] theorem stableValue_P (ha : 0 < alpha) (ha' : alpha < 2/3) :
    (E.stableValue hk ha ha').P=E.P := rfl

end AttainedBellmanEquation
end RitzPk.Completion.Planar
