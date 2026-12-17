import RitzPk.Completion.Planar.VelocityLeadingFormula
import RitzPk.Completion.Planar.VelocityTrialInput

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def velocityPhysicalRootLinear (hk : 0 < k) (u : ℝ) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (physicalTrialEdgeTraceLinear hk alpha e).comp
    ((shortScaleInv u).comp velocityInputRoot)

@[simp] theorem velocityPhysicalRootLinear_apply (hk : 0 < k) (u : ℝ)
    (e : Fin 4) (w : VelocityTrialInput k alpha) :
    velocityPhysicalRootLinear hk u e w=physicalTrialEdgeTrace hk (shortScaleInv u w.1) e := rfl

def velocityPhysicalMismatchLinear (hk : 0 < k) (p : Parameters) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  ((physicalTrialEdgeTraceLinear hk alpha e).comp
    ((shortScaleInv p.u).comp velocityInputVelocity)+
      (lineConstantLinear k).comp velocityInputCommon)+
    (lineEulerLinear hk).comp (velocityPhysicalRootLinear hk p.u e)-
      physicalEdgeCenter alpha p.u p.eta e •
        ((lineDerivativeLinear k).comp (velocityPhysicalRootLinear hk p.u e))

@[simp] theorem velocityPhysicalMismatchLinear_apply (hk : 0 < k) (p : Parameters)
    (e : Fin 4) (w : VelocityTrialInput k alpha) :
    velocityPhysicalMismatchLinear hk p e w=
      velocityPhysicalMismatch hk p (shortScaleInv p.u w.1)
        (shortScaleInv p.u w.2.1) w.2.2 e := rfl

def normalizedVelocityLeadingAction (hk : 0 < k) (p : Parameters) :
    RealAction (VelocityTrialInput k alpha) :=
  p.u • ∑ e : Fin 4,
    (physicalEdgeHeight alpha p.u p.eta e •
      pullAction (lineL2Action k)
        ((lineDerivativeLinear k).comp (velocityPhysicalRootLinear hk p.u e))+
    (physicalEdgeHeight alpha p.u p.eta e)⁻¹ •
      pullAction (stripAction k) (velocityPhysicalMismatchLinear hk p e))

theorem normalizedVelocityLeadingAction_apply (hk : 0 < k) (p : Parameters)
    (w z : VelocityTrialInput k alpha) :
    normalizedVelocityLeadingAction hk p w z=p.u*∑ e : Fin 4,
      (physicalEdgeHeight alpha p.u p.eta e*
        lineL2Pair (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u w.1) e))
          (lineDerivative (physicalTrialEdgeTrace hk (shortScaleInv p.u z.1) e))+
      (physicalEdgeHeight alpha p.u p.eta e)⁻¹*
        stripPair k
          (velocityPhysicalMismatch hk p (shortScaleInv p.u w.1)
            (shortScaleInv p.u w.2.1) w.2.2 e)
          (velocityPhysicalMismatch hk p (shortScaleInv p.u z.1)
            (shortScaleInv p.u z.2.1) z.2.2 e)) := by
  simp only [normalizedVelocityLeadingAction,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.sum_apply,LinearMap.add_apply,pullAction_apply,LinearMap.comp_apply,
    velocityPhysicalRootLinear_apply,velocityPhysicalMismatchLinear_apply,
    lineDerivativeLinear,stripAction_apply,lineL2Action]
  rfl

theorem normalizedVelocityLeadingAction_diagonal (hk : 0 < k) (p : Parameters)
    (hp : Positive alpha p) (w : VelocityTrialInput k alpha) :
    normalizedVelocityLeadingAction hk p w w=
      p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u w.1)
        (shortScaleInv p.u w.2.1) w.2.2 := by
  rw [normalizedVelocityLeadingAction_apply,velocityCollarMinimumTotal_eq_physical hk hp]

theorem normalizedVelocityLeadingAction_symmetric (hk : 0 < k) (p : Parameters) :
    actionSymmetric (normalizedVelocityLeadingAction (alpha := alpha) hk p) := by
  intro w z
  rw [normalizedVelocityLeadingAction_apply,normalizedVelocityLeadingAction_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  rw [lineL2Pair_symm,stripPair_symmetric]

theorem normalizedVelocityLeadingAction_nonnegative (hk : 0 < k) (p : Parameters)
    (hp : Positive alpha p) :
    actionPSD (normalizedVelocityLeadingAction (alpha := alpha) hk p) := by
  intro w
  rw [normalizedVelocityLeadingAction_apply]
  apply mul_nonneg hp.u_pos.le
  apply Finset.sum_nonneg
  intro e he
  exact add_nonneg
    (mul_nonneg (physicalEdgeHeight_positive hp e).le (lineL2_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (physicalEdgeHeight_positive hp e).le)
      (stripPair_nonneg hk _))

theorem normalizedVelocityLeadingAction_parameter_independence (hk : 0 < k)
    (p q : Parameters) (hu : p.u=q.u) (heta : p.eta=q.eta) :
    normalizedVelocityLeadingAction (alpha := alpha) hk p=
      normalizedVelocityLeadingAction hk q := by
  rcases p with ⟨u,eta,zeta,epsilon⟩
  rcases q with ⟨v,theta,xi,delta⟩
  change u=v at hu
  change eta=theta at heta
  subst v
  subst theta
  rfl

/-- The actual leading action has a complete coefficient bound fixed
before zeta, epsilon, the later physical model and all inputs. -/
theorem normalizedVelocityLeadingAction_uniform_bound (hk : 0 < k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ w : VelocityTrialInput k alpha,
        normalizedVelocityLeadingAction hk p w w ≤ C*velocityInputSq w := by
  let q : Parameters := ⟨u,eta,0,0⟩
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (velocityInputAction k alpha)
    (normalizedVelocityLeadingAction hk q) velocityInputAction_symmetric
      velocityInputAction_positive
  refine ⟨C,hC,?_⟩
  intro p hu heta w
  rw [normalizedVelocityLeadingAction_parameter_independence hk p q hu heta]
  simpa only [velocityInputAction_diagonal] using hbound w

end RitzPk.Completion.Planar
