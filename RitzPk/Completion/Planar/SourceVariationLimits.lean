import RitzPk.Completion.Planar.SourceVariation
import RitzPk.Completion.Planar.PhysicalLimit
import RitzPk.Completion.Planar.VelocityMovingLimits

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ} {hk : 0 < k}

namespace PhysicalLimit
variable (L : PhysicalLimit (alpha := alpha) hk) (strip : FullStripLift k)
  (he : ∀ j, (L.sequence.parameters j).epsilon ≤ 1/4)
  (hsg : ∀ j, RitzPk.PlanarGeometry.FullSigns alpha (L.sequence.parameters j).u
    (L.sequence.parameters j).eta (L.sequence.parameters j).zeta (L.sequence.parameters j).epsilon)
  (C : EndpointCalibration k)

def sourceVariationalRow (j : ℕ) : Module.Dual ℝ (PlanarState k alpha) :=
  (L.sequence.model j).fullSourceVariationalRow hk strip (he j) (hsg j) C

def sourceVariationalError (j : ℕ) : Module.Dual ℝ (PlanarState k alpha) :=
  L.sourceVariationalRow strip he hsg C j+
    (1-alpha) • ((L.sequence.model j).normalizedCap hk).flip (sourceState C alpha)

@[simp] theorem sourceVariationalError_apply (j : ℕ) (x : PlanarState k alpha) :
    L.sourceVariationalError strip he hsg C j x=
      -(1-alpha)*(L.sequence.parameters j).epsilon*
        (L.sequence.model j).normalizedCap hk
          ((L.sequence.model j).normalizedCentralVelocity hk x
            ((L.sequence.model j).normalizedMinimizer hk x)) (sourceState C alpha) := by
  exact (L.sequence.model j).fullSourceVariationalRow_error hk strip (he j) (hsg j) C x

/-- Actual minimizing-control convergence, not a trial or pointwise
cap limit alone, pays this divided first-variation remainder. -/
theorem sourceVariationalError_fixed_zero (x : PlanarState k alpha) :
    Tendsto (fun j => L.sourceVariationalError strip he hsg C j x) atTop (𝓝 0) := by
  obtain ⟨v,hlegal,hv,hattained⟩ := L.minimizing_controls x
  have hpair : Tendsto (fun j => (L.sequence.model j).normalizedCap hk
      ((L.sequence.model j).normalizedCentralVelocity hk x
        ((L.sequence.model j).normalizedMinimizer hk x)) (sourceState C alpha)) atTop
      (𝓝 (L.value.P v (sourceState C alpha))) := by
    have h := stateAction_converging_right
      (fun j => (L.sequence.model j).normalizedCap hk) L.value.P L.cap_converges
      (sourceState C alpha)
      (fun j => (L.sequence.model j).normalizedCentralVelocity hk x
        ((L.sequence.model j).normalizedMinimizer hk x)) v hv
    have hswap : (fun j => (L.sequence.model j).normalizedCap hk
        ((L.sequence.model j).normalizedCentralVelocity hk x
          ((L.sequence.model j).normalizedMinimizer hk x)) (sourceState C alpha))=
      (fun j => (L.sequence.model j).normalizedCap hk (sourceState C alpha)
        ((L.sequence.model j).normalizedCentralVelocity hk x
          ((L.sequence.model j).normalizedMinimizer hk x))) := by
      funext j
      exact (L.sequence.model j).normalizedCap_symmetric hk _ _
    rw [hswap,L.value.symmetric v (sourceState C alpha)]
    exact h
  have h := (L.sequence.epsilon_zero.mul hpair).const_mul (-(1-alpha))
  simpa only [sourceVariationalError_apply,zero_mul,mul_zero,mul_assoc] using h

/-- One full finite row limit may be evaluated at an arbitrary moving
bounded receiver, without convergence of that receiver or a new
subsequence. The finite generators include every F,q,c,H coefficient. -/
theorem sourceVariationalError_moving_zero (z : ℕ → PlanarState k alpha) (B : ℝ)
    (hB : ∀ j, stateSq (z j) ≤ B) :
    Tendsto (fun j => L.sourceVariationalRow strip he hsg C j (z j)+
      (1-alpha)*(L.sequence.model j).normalizedCap hk (z j) (sourceState C alpha))
      atTop (𝓝 0) := by
  exact stateLinear_moving_zero (L.sourceVariationalError strip he hsg C) z B hB
    (fun i => L.sourceVariationalError_fixed_zero strip he hsg C
      (stateCoefficientGenerator k alpha i))

/-- The moving source limit follows from the actual moving cap pairing
on the same sequence. This theorem makes no spectral or geometry claim. -/
theorem sourceVariationalRow_moving_limit (z : ℕ → PlanarState k alpha) (B b : ℝ)
    (hB : ∀ j, stateSq (z j) ≤ B)
    (hcap : Tendsto (fun j => (L.sequence.model j).normalizedCap hk
      (z j) (sourceState C alpha)) atTop (𝓝 b)) :
    Tendsto (fun j => endpointSign k*L.sourceVariationalRow strip he hsg C j (z j)) atTop
      (𝓝 (-(1-alpha)*(endpointSign k*b))) := by
  have h := ((L.sourceVariationalError_moving_zero strip he hsg C z B hB).sub
    (hcap.const_mul (1-alpha))).const_mul (endpointSign k)
  convert h using 1
  · funext j
    ring
  · ring

end PhysicalLimit
end RitzPk.Completion.Planar
