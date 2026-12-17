import V09Audit.MovingBand
import RitzPk.Completion.Planar.VelocityTrialSequence
import RitzPk.Completion.Planar.ReceiverAnchoredBounds
import RitzPk.Completion.Planar.RecoveredGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry

/-- A velocity of minus the root makes the central child contract exactly.
The finite trial is constant on the receiver child. -/
theorem envelope {k : ℕ} (hk : 0 < k) (alpha u eta zeta : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧ ∃ b : PlanarState k alpha → ℝ,
      ∀ p : Parameters, ∀ R : PhysicalModel alpha p,
        FullSigns alpha p.u p.eta p.zeta p.epsilon →
        p.u = u → p.eta = eta → p.zeta = zeta → p.epsilon < d →
        ∀ x, R.receiverStationaryLoad hk x x ≤ b x := by
  let strip := recoveredFullStripLift k hk
  obtain ⟨d,hd,hd',htrial⟩ := normalizedVelocityTrial_final_threshold (alpha := alpha)
    hk strip u eta zeta 1 zero_lt_one
  obtain ⟨M,_,hM⟩ := normalizedVelocityLeadingAction_uniform_bound hk alpha u eta
  refine ⟨d,hd,hd',fun x => (M+1)*velocityInputSq
    (shortScale u x,-shortScale u x,0) / u,?_⟩
  intro p R hsg hu hη hζ he x
  subst u
  let y := shortScale p.u x
  have ht := he.le.trans hd'
  let U := R.normalizedVelocityTrial hk strip ht hsg y (-y) 0
  have hm := R.finiteResidual_nonnegative hk y U
    (R.normalizedVelocityTrial_root hk strip ht hsg y (-y) 0)
  unfold U at hm
  rw [R.normalizedVelocityTrial_residual hk strip ht hsg y (-y) 0] at hm
  have hn : R.normalizedCap hk y (-y) = -R.normalizedCap hk y y := (R.normalizedCap hk y).map_neg y
  have hn2 : R.normalizedCap hk (-y) (-y) = R.normalizedCap hk y y := by
    rw [(R.normalizedCap hk).map_neg y,LinearMap.neg_apply,hn,neg_neg]
  rw [hn,hn2] at hm
  have h1 := htrial p R hsg rfl hη hζ he ht y (-y) 0
  have h2 := hM p rfl hη (y,-y,0)
  rw [normalizedVelocityLeadingAction_diagonal hk p R.positive] at h2
  have h3 := mul_le_mul_of_nonneg_right R.positive.epsilon_lt.le
    (R.normalizedCap_nonnegative hk y)
  dsimp only
  rw [le_div_iff₀ R.positive.u_pos,mul_comm,R.receiverStationaryLoad_scaled]
  change R.normalizedCap hk y y ≤ (M+1)*velocityInputSq (y,-y,0)
  dsimp only at h1 h2
  linarith only [hm,h1,h2,h3]

end RitzPk.Completion.Planar.Material
end
