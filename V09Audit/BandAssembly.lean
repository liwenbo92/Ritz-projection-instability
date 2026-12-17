import V09Audit.BandCoordinates
import V09Audit.NormalLift
import V09Audit.NormalResidual
import V09Audit.CornerExpansion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace RitzPk.Completion.Planar.Material
open Set RitzPk.PlanarGeometry RitzPk.BandPerturb
variable {k : ℕ} {alpha : ℝ} {p : Parameters}
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable (hk : 0 < k) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
  (I : W →ₗ[ℝ] TenControl k) (J : W →ₗ[ℝ] ReceiverFields k alpha p)

def assemble (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    Variables k alpha W →ₗ[ℝ] SourceMidpointControl k :=
  (normalLift hk alpha p e).comp base + ((LinearMap.proj e).comp I).comp bubble

def corner : Variables k alpha W →ₗ[ℝ] ReceiverFields k alpha p :=
  (cornerLift hk hsg).comp base + J.comp bubble

theorem corner_zero (x v : PlanarState k alpha) (c : ℝ) :
    corner hk hsg J (x,(v,c),0) = cornerLift hk hsg (x,v,c) := by
  change cornerLift hk hsg (x,v,c) + J 0 = _
  rw [map_zero,add_zero]

def stripCost (alpha : ℝ) (p : Parameters) (t : ℝ) (z : Variables k alpha W) : ℝ :=
  ∑ e, sourceMidpointNormalizedEnergy (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (cutWeight alpha p.eta) t e
      (assemble hk I alpha p e z).1 (sourceRefinedRecovered (assemble hk I alpha p e z).2)

theorem strip_formula (hp : Positive alpha p) (hr : ∀ w, Residual (I w))
    (hi : ∀ w, normalAction alpha p (I w) (I w) = ‖w‖^2) :
    letI := auxGroup (PlanarState k alpha)
    letI := auxSpace (PlanarState k alpha)
    let d := tenShearT (cutWeight alpha p.eta)
    ∃ B D : Fin 10 → RealAction (Variables k alpha W),
      (∀ i, actionSymmetric (B i)) ∧ (∀ i, actionSymmetric (D i)) ∧
        ∀ t : ℝ, (∀ i, 0 < 1+t*d i) → ∀ z : Variables k alpha W,
          stripCost hk I alpha p t z = leading hk p z z + cells d B D t z z := by
  letI := auxGroup (PlanarState k alpha)
  letI := auxSpace (PlanarState k alpha)
  obtain ⟨A,B,D,_,hb,hd,hA,h⟩ := ten_integral_cells (Z := Variables k alpha W)
    (literalCollarEdge p) (literalCollarDisplacement alpha p)
    (literalCollar_cross_nonzero hp) (cutWeight alpha p.eta) (assemble hk I alpha p)
  refine ⟨B,D,hb,hd,?_⟩
  intro t ht z
  have pos (e j : Fin 4) : 0 < sourceMidpointTangentialFactor (cutWeight alpha p.eta) t e j := by
    have H := ht (owner (e,j))
    rw [owner_shear] at H
    exact H
  rw [stripCost,h t pos z,hA z]
  apply congrArg (· + _)
  rcases z with ⟨x,⟨v,c⟩,w⟩
  let u := fun e => normalLift hk alpha p e (x,v,c)
  have hu : normalAction alpha p u u = velocityCollarMinimumTotal hk p x v c := by
    rw [normalAction_diag]
    exact normalLift_energy hk hp x v c
  have H := normalAction_pythagoras hk hp x v c u (I w)
    (fun e => normalLift_root hk p e x v c) (fun e => normalLift_top hk p e x v c) hu (hr w)
  rw [normalAction_diag, hi] at H
  rw [leading_diag hk hp]
  exact H

/-- Energy on the ten material cells, the central child and the
eight-triangle receiver with its own child, using the same form. -/
def energy (S : RealAction (PlanarState k alpha)) (hS : actionPSD S)
    (t : ℝ) (z : Variables k alpha W) :=
  t * stripCost hk I alpha p t z +
    S (z.1 + t • z.2.1.1) (z.1 + t • z.2.1.1) +
    t^2 * load hk hsg (corner hk hsg J) S hS z z

def innerChild (S : RealAction (PlanarState k alpha)) (hS : actionPSD S)
    (z : Variables k alpha W) := satellite hk hsg (corner hk hsg J) S hS z

def firstOrder (S : RealAction (PlanarState k alpha)) (hS : actionPSD S)
    (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ) :=
  receiverInnerState hk hsg (receiverFibreProjection hk hsg S hS (cornerLift hk hsg (x,v)))

theorem stationary (R : PhysicalModel alpha p)
    (x : PlanarState k alpha) (v : PlanarState k alpha × ℝ) :
    firstOrder hk hsg (R.receiverStationaryLoad hk) (R.receiverStationaryLoad_nonnegative hk) x v =
      R.cornerAffine hk x - cornerRow hk p (x,v) • R.cornerKappa hk hsg :=
  R.cornerLift_split hk hsg (x,v)

end RitzPk.Completion.Planar.Material
end
