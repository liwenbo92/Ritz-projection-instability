import V09Audit.BandEstimate
import V09Audit.BandLeading
import V09Audit.ReceiverUniform
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb

variable {k : ℕ} {alpha : ℝ} {p : Parameters}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

abbrev Variables (k : ℕ) (alpha : ℝ) (W : Type*) :=
  PlanarState k alpha × (PlanarState k alpha × ℝ) × W

def base : Variables k alpha W →ₗ[ℝ] VelocityTrialInput k alpha :=
  (LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))

def bubble : Variables k alpha W →ₗ[ℝ] W :=
  (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

def central : ((PlanarState k alpha × ℝ) × W) →ₗ[ℝ] PlanarState k alpha :=
  (LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)

/-- Coordinates relative to the normal-energy minimizer, with the residual
in the normal-energy inner product on the zero-trace subspace. -/
def leading (hk : 0 < k) (p : Parameters) : RealAction (Variables k alpha W) :=
  pullAction (X := Variables k alpha W) (bandH (alpha := alpha) hk p) (base (W := W)) +
    pullAction (X := Variables k alpha W) (innerₗ W) (bubble (k := k) (alpha := alpha) (W := W))

theorem leading_diag (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) (w : W) :
    leading hk p (x,(v,c),w) (x,(v,c),w) =
      velocityCollarMinimumTotal hk p x v c + ‖w‖^2 := by
  change bandH hk p (x,v,c) (x,v,c) + inner ℝ w w = _
  rw [bandH_diag hk hp,real_inner_self_eq_norm_sq]

theorem leading_symm (hk : 0 < k) (p : Parameters) :
    actionSymmetric (leading (alpha := alpha) (W := W) hk p) := by
  intro z u
  change bandH hk p (base z) (base u) + inner ℝ (bubble z) (bubble u) =
    bandH hk p (base u) (base z) + inner ℝ (bubble u) (bubble z)
  rw [bandH_symm hk p,real_inner_comm]

theorem leading_pos (hk : 0 < k) (hp : Positive alpha p)
    (y : (PlanarState k alpha × ℝ) × W) (hy : y ≠ 0) :
    0 < leading hk p (0,y) (0,y) := by
  change 0 < bandH hk p (0,y.1) (0,y.1) + inner ℝ y.2 y.2
  rw [real_inner_self_eq_norm_sq]
  by_cases h : y.1 = 0
  · have he : y.2 ≠ 0 := fun e => hy (Prod.ext h e)
    rw [h,show ((0 : PlanarState k alpha),(0 : PlanarState k alpha × ℝ)) =
       (0 : VelocityTrialInput k alpha) from rfl,map_zero,zero_add]
    exact pow_pos (norm_pos_iff.mpr he) 2
  exact add_pos_of_pos_of_nonneg (bandH_pos hk hp _ h) (sq_nonneg _)

variable (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
  (L : Variables k alpha W →ₗ[ℝ] ReceiverFields k alpha p)
  (d : Fin 10 → ℝ) (B D : Fin 10 → RealAction (Variables k alpha W))
  (S : RealAction (PlanarState k alpha)) (hS : actionPSD S)

def satellite : Variables k alpha W →ₗ[ℝ] PlanarState k alpha :=
  (receiverInnerState hk hsg).comp ((receiverFibreProjection hk hsg S hS).comp L)

def load : RealAction (Variables k alpha W) :=
  pullAction (receiverCondensedAction hk hsg S hS) L

def divided (t : ℝ) : RealAction (Variables k alpha W) :=
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  objective (leading hk p) central S (load hk hsg L S hS) (cells d B D t) t

theorem zero_width (hp : Positive alpha p) (hs : actionSymmetric S)
    (x v : PlanarState k alpha) (c : ℝ) (w : W) :
    divided hk hsg L d B D S hS 0 (x,(v,c),w) (x,(v,c),w) =
    velocityCollarMinimumTotal hk p x v c + 2*S x v + ‖w‖^2 := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  unfold divided
  rw [objective_diag _ _ _ hs,leading_diag hk hp,cells_zero,LinearMap.zero_apply,
    LinearMap.zero_apply,zero_mul,add_zero,add_zero]
  exact add_right_comm _ _ _

end RitzPk.Completion.Planar.Material
end
