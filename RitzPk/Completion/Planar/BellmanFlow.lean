import RitzPk.Completion.Planar.BellmanModes
import RitzPk.Completion.Planar.StateCoefficientModel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev
open scoped Classical

variable {k : ℕ} {alpha : ℝ}

abbrev StateCoefficientSpace (k : ℕ) := StateCoefficientIndex k → ℝ

/-- The exact lifted generator, with minus-identity dynamics on the
redundant reconstruction kernel.  This extension changes no embedded
state dynamics and does not require an inverse on the ambient space. -/
def coefficientFlowGenerator (G : Module.End ℝ (PlanarState k alpha)) :
    StateCoefficientSpace k →L[ℝ] StateCoefficientSpace k :=
  LinearMap.toContinuousLinearMap
    ((stateCoefficientMap k alpha).comp (G.comp (stateCoefficientSection k alpha))-
      LinearMap.id+(stateCoefficientMap k alpha).comp (stateCoefficientSection k alpha))

@[simp] theorem coefficientFlowGenerator_apply
    (G : Module.End ℝ (PlanarState k alpha)) (z : StateCoefficientSpace k) :
    coefficientFlowGenerator G z=
      stateCoefficientMap k alpha (G (stateCoefficientSection k alpha z))-z+
        stateCoefficientMap k alpha (stateCoefficientSection k alpha z) := rfl

/-- Every physical state retains its original complete dynamics. -/
@[simp] theorem coefficientFlowGenerator_on_state
    (G : Module.End ℝ (PlanarState k alpha)) (x : PlanarState k alpha) :
    coefficientFlowGenerator G (stateCoefficientMap k alpha x)=
      stateCoefficientMap k alpha (G x) := by
  simp only [coefficientFlowGenerator_apply,stateCoefficientSection_map,sub_add_cancel]

/-- The reconstructed ambient derivative is exactly the state derivative,
including when the ambient argument is outside the state range. -/
@[simp] theorem coefficientFlowGenerator_reconstruct
    (G : Module.End ℝ (PlanarState k alpha)) (z : StateCoefficientSpace k) :
    stateCoefficientSection k alpha (coefficientFlowGenerator G z)=
      G (stateCoefficientSection k alpha z) := by
  simp only [coefficientFlowGenerator_apply,map_add,map_sub,
    stateCoefficientSection_map]
  exact sub_add_cancel (G (stateCoefficientSection k alpha z)) (stateCoefficientSection k alpha z)

theorem coefficientFlowGenerator_on_kernel
    (G : Module.End ℝ (PlanarState k alpha)) (z : StateCoefficientSpace k)
    (hz : stateCoefficientSection k alpha z=0) : coefficientFlowGenerator G z=-z := by
  simp only [coefficientFlowGenerator_apply,hz,map_zero,zero_sub,add_zero]

def coefficientFlow (G : Module.End ℝ (PlanarState k alpha))
    (x : PlanarState k alpha) (s : ℝ) : StateCoefficientSpace k :=
  NormedSpace.exp (s • coefficientFlowGenerator G) (stateCoefficientMap k alpha x)

def linearStateFlow (G : Module.End ℝ (PlanarState k alpha))
    (x : PlanarState k alpha) (s : ℝ) : PlanarState k alpha :=
  stateCoefficientSection k alpha (coefficientFlow G x s)

@[simp] theorem coefficientFlow_zero (G : Module.End ℝ (PlanarState k alpha))
    (x : PlanarState k alpha) :
    coefficientFlow G x 0=stateCoefficientMap k alpha x := by
  simp [coefficientFlow]

@[simp] theorem linearStateFlow_zero (G : Module.End ℝ (PlanarState k alpha))
    (x : PlanarState k alpha) : linearStateFlow G x 0=x := by
  simp only [linearStateFlow,coefficientFlow_zero,stateCoefficientSection_map]

/-- Ordinary Banach-algebra exponential differentiation on the finite
coefficient space.  This is valid for every real time and arbitrary G. -/
theorem coefficientFlow_hasDerivAt (G : Module.End ℝ (PlanarState k alpha))
    (x : PlanarState k alpha) (s : ℝ) :
    HasDerivAt (coefficientFlow G x)
      (coefficientFlowGenerator G (coefficientFlow G x s)) s := by
  have h := (hasDerivAt_exp_smul_const' (coefficientFlowGenerator G) s).clm_apply
    (hasDerivAt_const s (stateCoefficientMap k alpha x))
  simpa only [coefficientFlow,map_zero,add_zero,
    zero_add,mul_apply_eq_comp] using! h

/-- Every genuine linear observation of the reconstructed state solves
the original equation.  Reconstruction of the derivative uses the
left-inverse identity on G(state), so no ambient range assumption is
silently inserted into the proof. -/
theorem linearStateFlow_observation_hasDerivAt
    (G : Module.End ℝ (PlanarState k alpha))
    (L : PlanarState k alpha →ₗ[ℝ] ℝ) (x : PlanarState k alpha) (s : ℝ) :
    HasDerivAt (fun t => L (linearStateFlow G x t))
      (L (G (linearStateFlow G x s))) s := by
  let l : StateCoefficientSpace k →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (L.comp (stateCoefficientSection k alpha))
  have h := l.hasFDerivAt.comp_hasDerivAt s (coefficientFlow_hasDerivAt G x s)
  simpa only [l,LinearMap.coe_toContinuousLinearMap',LinearMap.comp_apply,
    coefficientFlowGenerator_reconstruct,linearStateFlow] using! h

theorem linearStateFlow_coefficient_hasDerivAt
    (G : Module.End ℝ (PlanarState k alpha)) (x : PlanarState k alpha)
    (s : ℝ) (block : Fin 4) (a : Exponent 1 k) :
    HasDerivAt (fun t => stateCoefficient (linearStateFlow G x t) block a)
      (stateCoefficient (G (linearStateFlow G x s)) block a) s :=
  linearStateFlow_observation_hasDerivAt G
    ((LinearMap.proj (block,a)).comp (stateCoefficientMap k alpha)) x s

theorem linearStateFlow_observation_continuous
    (G : Module.End ℝ (PlanarState k alpha))
    (L : PlanarState k alpha →ₗ[ℝ] ℝ) (x : PlanarState k alpha) :
    Continuous (fun t => L (linearStateFlow G x t)) := by
  exact continuous_iff_continuousAt.mpr
    (fun s => (linearStateFlow_observation_hasDerivAt G L x s).continuousAt)

theorem linearStateFlow_velocity_continuous
    (G : Module.End ℝ (PlanarState k alpha)) (x : PlanarState k alpha)
    (block : Fin 4) (a : Exponent 1 k) :
    Continuous (fun t => stateCoefficient (G (linearStateFlow G x t)) block a) :=
  linearStateFlow_observation_continuous G
    (((LinearMap.proj (block,a)).comp (stateCoefficientMap k alpha)).comp G) x

namespace AttainedBellmanEquation
variable (hk : 0 < k) (E : AttainedBellmanEquation (alpha := alpha) hk)

/-- The finite ambient extension has no nonzero mode with nonnegative
real growth.  Applying reconstruction first invokes the full physical
mode theorem.  The remaining redundant components lie in its kernel,
where the explicitly defined generator is minus the identity. -/
theorem coefficientFeedback_mode_zero
    (ha : 0 < alpha) (ha' : alpha < 2/3) (a b : ℝ) (ha0 : 0 ≤ a)
    (u v : StateCoefficientSpace k)
    (hu : coefficientFlowGenerator (E.feedback hk) u=a • u-b • v)
    (hv : coefficientFlowGenerator (E.feedback hk) v=b • u+a • v) : u=0 ∧ v=0 := by
  have hs1 := congrArg (stateCoefficientSection k alpha) hu
  have hs2 := congrArg (stateCoefficientSection k alpha) hv
  simp only [coefficientFlowGenerator_reconstruct,map_sub,map_add,map_smul] at hs1 hs2
  obtain ⟨esu,esv⟩ := E.feedback_mode_zero hk ha ha' a b ha0
    (stateCoefficientSection k alpha u) (stateCoefficientSection k alpha v) hs1 hs2
  rw [coefficientFlowGenerator_on_kernel (E.feedback hk) u esu] at hu
  rw [coefficientFlowGenerator_on_kernel (E.feedback hk) v esv] at hv
  have hcoord (i : StateCoefficientIndex k) : u i=0 ∧ v i=0 := by
    have h1 := congrFun hu i
    have h2 := congrFun hv i
    simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h1 h2
    exact mode_coefficient_zero (show 0<a+1 by linarith)
      (b := b) (u := u i) (v := v i) (by linarith) (by linarith)
  exact ⟨funext (fun i => (hcoord i).1),funext (fun i => (hcoord i).2)⟩

/-- The concrete null-flow state, constructed for every initial state.
Its velocity is always the previously constructed complete feedback. -/
def nullFlow (x : PlanarState k alpha) : ℝ → PlanarState k alpha :=
  linearStateFlow (E.feedback hk) x

@[simp] theorem nullFlow_zero (x : PlanarState k alpha) : E.nullFlow hk x 0=x :=
  linearStateFlow_zero (E.feedback hk) x

theorem nullFlow_legal (x : PlanarState k alpha) (s : ℝ) :
    LegalVelocity hk (E.nullFlow hk x s) (E.feedback hk (E.nullFlow hk x s)) :=
  E.feedback_legal hk _

theorem nullFlow_null (x : PlanarState k alpha) (s : ℝ) :
    runningCost hk (E.nullFlow hk x s) (E.feedback hk (E.nullFlow hk x s))+
      2*E.P (E.nullFlow hk x s) (E.feedback hk (E.nullFlow hk x s))=0 :=
  E.feedback_null hk _

theorem nullFlow_hasDerivAt (x : PlanarState k alpha) (s : ℝ)
    (block : Fin 4) (a : Exponent 1 k) :
    HasDerivAt (fun t => stateCoefficient (E.nullFlow hk x t) block a)
      (stateCoefficient (E.feedback hk (E.nullFlow hk x s)) block a) s :=
  linearStateFlow_coefficient_hasDerivAt (E.feedback hk) x s block a

theorem nullFlow_velocity_continuous (x : PlanarState k alpha)
    (block : Fin 4) (a : Exponent 1 k) :
    Continuous (fun t => stateCoefficient (E.feedback hk (E.nullFlow hk x t)) block a) :=
  linearStateFlow_velocity_continuous (E.feedback hk) x block a

end AttainedBellmanEquation
end RitzPk.Completion.Planar
