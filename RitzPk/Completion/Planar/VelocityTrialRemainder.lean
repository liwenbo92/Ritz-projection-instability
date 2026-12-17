import RitzPk.Completion.Planar.VelocityReceiverEnergy

/-!
# A paid complete finite-width upper bound for arbitrary velocities

The literal collar error is the diagonal of an actual bilinear action
on all independent trial inputs. Its finite-dimensional coefficient
bound is chosen after u,eta and before zeta,epsilon. Together with the
actual receiver estimate this controls the entire normalized bare
energy by its sharp collar minimum plus C epsilon times the complete
input square. No receiver term remains unestimated in this bound.

The leading minimum still has to be compared with the limiting running
cost. This module does not assume or assert that singular-limit step.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def velocityTrialBottomLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] stripBottomSubmodule k where
  toFun w := ⟨velocityTrialDeviationLinear hk strip alpha p e w,by
    rcases w with ⟨x,v,c⟩
    rw [velocityTrialDeviationLinear_apply]
    exact materialStripDeviation_bottom hk strip _ _ _⟩
  map_add' w z := by
    apply Subtype.ext
    exact (velocityTrialDeviationLinear hk strip alpha p e).map_add w z
  map_smul' a w := by
    apply Subtype.ext
    exact (velocityTrialDeviationLinear hk strip alpha p e).map_smul a w

def velocityTrialFullControlLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    VelocityTrialInput k alpha →ₗ[ℝ] CollarFullControl k :=
  ((literalCollarTraceLinear hk alpha e).comp velocityInputRoot).prod
    (velocityTrialBottomLinear hk strip alpha p e)

def velocityCollarErrorAction (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) : RealAction (VelocityTrialInput k alpha) :=
  ∑ e : Fin 4, pullAction (X := VelocityTrialInput k alpha)
    (collarFullErrorAction k (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
    (velocityTrialFullControlLinear hk strip alpha p e)

@[simp] theorem velocityCollarErrorAction_diagonal (hk : 0 < k)
    (strip : FullStripLift k) (p : Parameters) (x v : PlanarState k alpha) (c : ℝ) :
    velocityCollarErrorAction hk strip alpha p (x,v,c) (x,v,c)=
      velocityCollarErrorTotal hk strip p x v c := by
  simp only [velocityCollarErrorAction,LinearMap.sum_apply,pullAction_apply,
    collarFullErrorAction_diagonal,velocityCollarErrorTotal]
  apply Finset.sum_congr rfl
  intro e he
  change collarErrorEnergy _ _ (literalCollarTrace hk x e)
      (velocityTrialDeviationLinear hk strip alpha p e (x,v,c))=_
  rw [velocityTrialDeviationLinear_apply]

def velocityInputShortScaleInv (u : ℝ) : Module.End ℝ (VelocityTrialInput k alpha) where
  toFun w := (shortScaleInv u w.1,shortScaleInv u w.2.1,w.2.2)
  map_add' w z := by
    apply Prod.ext
    · exact (shortScaleInv u).map_add w.1 z.1
    · exact Prod.ext ((shortScaleInv u).map_add w.2.1 z.2.1) rfl
  map_smul' a w := by
    apply Prod.ext
    · exact (shortScaleInv u).map_smul a w.1
    · exact Prod.ext ((shortScaleInv u).map_smul a w.2.1) rfl

def normalizedVelocityCollarErrorAction (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) : RealAction (VelocityTrialInput k alpha) :=
  p.u • pullAction (X := VelocityTrialInput k alpha) (velocityCollarErrorAction hk strip alpha p) (velocityInputShortScaleInv p.u)

@[simp] theorem normalizedVelocityCollarErrorAction_diagonal (hk : 0 < k)
    (strip : FullStripLift k) (p : Parameters) (x v : PlanarState k alpha) (c : ℝ) :
    normalizedVelocityCollarErrorAction hk strip alpha p (x,v,c) (x,v,c)=
      p.u*velocityCollarErrorTotal hk strip p (shortScaleInv p.u x) (shortScaleInv p.u v) c := by
  change p.u*velocityCollarErrorAction hk strip alpha p
    (shortScaleInv p.u x,shortScaleInv p.u v,c)
    (shortScaleInv p.u x,shortScaleInv p.u v,c)=_
  rw [velocityCollarErrorAction_diagonal]

theorem normalizedVelocityCollarError_parameter_independence (hk : 0 < k)
    (strip : FullStripLift k) (p q : Parameters) (hu : p.u=q.u) (heta : p.eta=q.eta) :
    normalizedVelocityCollarErrorAction hk strip alpha p=
      normalizedVelocityCollarErrorAction hk strip alpha q := by
  rcases p with ⟨u,eta,zeta,epsilon⟩
  rcases q with ⟨v,theta,xi,delta⟩
  change u=v at hu
  change eta=theta at heta
  subst v
  subst theta
  rfl

theorem normalizedVelocityCollarError_uniform_bound (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ,
        p.u*velocityCollarErrorTotal hk strip p (shortScaleInv p.u x) (shortScaleInv p.u v) c ≤
          C*velocityInputSq (x,v,c) := by
  let q : Parameters := ⟨u,eta,0,0⟩
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (X := VelocityTrialInput k alpha) (velocityInputAction k alpha)
    (normalizedVelocityCollarErrorAction hk strip alpha q)
    velocityInputAction_symmetric velocityInputAction_positive
  refine ⟨C,hC,?_⟩
  intro p hu heta x v c
  have h := hbound (x,v,c)
  rw [velocityInputAction_diagonal,
    ← normalizedVelocityCollarError_parameter_independence hk strip p q hu heta,
    normalizedVelocityCollarErrorAction_diagonal] at h
  exact h

/-- One genuine upper estimate for all eighteen cells and every complete
velocity. The coefficient of the leading minimum is exactly one. -/
theorem normalizedVelocityTrial_bare_ordered_upper (hk : 0 < k)
    (strip : FullStripLift k) (q : Parameters) (hq : 0 < q.epsilon)
    (hqsg : FullSigns alpha q.u q.eta q.zeta q.epsilon) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Parameters) (R : PhysicalModel alpha p),
      ∀ hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon,
        p.u=q.u → p.eta=q.eta → p.zeta=q.zeta →
        p.epsilon < q.epsilon → ∀ he : p.epsilon ≤ 1/4,
        ∀ x v : PlanarState k alpha, ∀ c : ℝ,
          let U := R.normalizedVelocityTrial hk strip he hsg x v c
          (p.u/p.epsilon)*(R.response k hk).bare U U ≤
            p.u*velocityCollarMinimumTotal hk p (shortScaleInv p.u x) (shortScaleInv p.u v) c+
              C*p.epsilon*velocityInputSq (x,v,c) := by
  obtain ⟨A,hA,hreceiver⟩ := velocityReceiverEnergy_normalized_ordered_bound hk strip q hq hqsg
  obtain ⟨B,hB,hcollar⟩ := normalizedVelocityCollarError_uniform_bound hk strip alpha q.u q.eta
  refine ⟨A+B,by linarith,?_⟩
  intro p R hsg hu heta hzeta heq he x v c
  dsimp only
  let sx := shortScaleInv p.u x
  let sv := shortScaleInv p.u v
  let minimum := velocityCollarMinimumTotal hk p sx sv c
  let remainder := velocityCollarErrorTotal hk strip p sx sv c
  let receiver := velocityReceiverEnergy hk strip R.positive hsg sx sv c
  have hfull := velocityTrialModelGauge_bare_sharp_upper R hk strip he hsg sx sv c
  have hupper := mul_le_mul_of_nonneg_left hfull
    (div_nonneg R.positive.u_pos.le R.positive.epsilon_pos.le)
  have hidentity : (p.u/p.epsilon)*(p.epsilon*(minimum+p.epsilon*remainder)+receiver)=
      p.u*minimum+p.epsilon*(p.u*remainder)+(p.u*receiver)/p.epsilon := by
    field_simp [R.positive.epsilon_pos.ne'] <;> ring
  change (p.u/p.epsilon)*(R.response k hk).bare
      (R.normalizedVelocityTrial hk strip he hsg x v c)
      (R.normalizedVelocityTrial hk strip he hsg x v c) ≤
    (p.u/p.epsilon)*(p.epsilon*(minimum+p.epsilon*remainder)+receiver) at hupper
  rw [hidentity] at hupper
  have hr0 := hreceiver p R.positive hsg hu heta hzeta heq he x v c
  have hr : (p.u*receiver)/p.epsilon ≤ A*p.epsilon*velocityInputSq (x,v,c) := by
    apply (div_le_iff₀ R.positive.epsilon_pos).mpr
    simpa only [receiver,sx,sv,pow_two,mul_assoc,mul_comm,mul_left_comm] using hr0
  have hc := mul_le_mul_of_nonneg_left (hcollar p hu heta x v c) R.positive.epsilon_pos.le
  change p.epsilon*(p.u*remainder) ≤ p.epsilon*(B*velocityInputSq (x,v,c)) at hc
  change (p.u/p.epsilon)*(R.response k hk).bare
      (R.normalizedVelocityTrial hk strip he hsg x v c)
      (R.normalizedVelocityTrial hk strip he hsg x v c) ≤
    p.u*minimum+(A+B)*p.epsilon*velocityInputSq (x,v,c)
  nlinarith [hupper,hr,hc]

end RitzPk.Completion.Planar
