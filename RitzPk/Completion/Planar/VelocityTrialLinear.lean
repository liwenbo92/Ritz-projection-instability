import RitzPk.Completion.Planar.VelocityTrialActions

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {d k : ℕ} {alpha : ℝ} {p : Parameters}

/-- The unchanged global cardinal formula as a linear map on its actual
nodal data. There is no vertex-only replacement of the degree-k field. -/
def globalPkInterpolationLinear
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (V : Finset (E d)) :
    (E d → ℝ) →ₗ[ℝ]
      matchedLocalPk (fun _ : simplicialTopCells Q => k) (simplicialTopCellHull Q) where
  toFun := globalPkInterpolant Q V
  map_add' f g := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext z
    change (globalCellInterpolant (k := k) Q V i (f+g)).val z=
      (globalCellInterpolant (k := k) Q V i f).val z+(globalCellInterpolant (k := k) Q V i g).val z
    simp only [globalCellInterpolant,Pi.add_apply,add_mul,
      Finset.sum_add_distrib]
  map_smul' a f := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext z
    change (globalCellInterpolant (k := k) Q V i (a • f)).val z=
      a*(globalCellInterpolant (k := k) Q V i f).val z
    simp only [globalCellInterpolant,Pi.smul_apply,smul_eq_mul,
      mul_assoc,Finset.mul_sum]

def velocityRetainedPolynomialLinear (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (i : Fin 10) :
    VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 2 k :=
  let e := retainedCollarEdgeIndex i
  let j := retainedCollarCellIndex i
  (polynomialTrace (collarCellInverse (literalCollarStart p e) (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) p.epsilon j)).comp
      ((stripCellPolynomialLinear k j).comp
        ((materialStripBaseLinear k).comp ((literalCollarTraceLinear hk alpha e).comp
          velocityInputRoot)+p.epsilon • velocityTrialDeviationLinear hk strip alpha p e))

@[simp] theorem velocityRetainedPolynomialLinear_apply (hk : 0 < k)
    (strip : FullStripLift k) (hp : Positive alpha p) (i : Fin 10)
    (w : VelocityTrialInput k alpha) :
    velocityRetainedPolynomialLinear hk strip hp i w=
      velocityRetainedPolynomial hk strip hp w.1 w.2.1 w.2.2 i := by
  rcases w with ⟨x,v,c⟩
  apply Subtype.ext
  funext z
  change ((materialStripBase (literalCollarTrace hk x (retainedCollarEdgeIndex i))+
    p.epsilon • velocityTrialDeviationLinear hk strip alpha p (retainedCollarEdgeIndex i)
      (x,v,c)).val (retainedCollarCellIndex i)).val _=_
  rw [velocityTrialDeviationLinear_apply]
  rfl

def velocityTrialDataLinear (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) : VelocityTrialInput k alpha →ₗ[ℝ] (E 2 → ℝ) where
  toFun w := velocityTrialData hk strip hp w.1 w.2.1 w.2.2
  map_add' w z := by
    funext y
    simp only [velocityTrialData,Pi.add_apply]
    split_ifs with h
    · simpa only [velocityRetainedPolynomialLinear_apply] using!
        congrArg (fun f : totalDegreeSpace 2 k => f.val y)
          (map_add (velocityRetainedPolynomialLinear hk strip hp h.choose) w z)
    · rfl
  map_smul' a w := by
    funext y
    simp only [velocityTrialData,Pi.smul_apply,smul_eq_mul]
    split_ifs with h
    · simpa only [velocityRetainedPolynomialLinear_apply] using!
        congrArg (fun f : totalDegreeSpace 2 k => f.val y)
          (map_smul (velocityRetainedPolynomialLinear hk strip hp h.choose) a w)
    · rfl

@[simp] theorem velocityTrialDataLinear_apply (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (w : VelocityTrialInput k alpha) :
    velocityTrialDataLinear hk strip hp w=
      velocityTrialData hk strip hp w.1 w.2.1 w.2.2 := rfl

def velocityTrialInterpolantLinear (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    VelocityTrialInput k alpha →ₗ[ℝ]
      matchedLocalPk
        (fun _ : simplicialTopCells (receiverInterpolationComplex alpha p hsg) => k)
        (simplicialTopCellHull (receiverInterpolationComplex alpha p hsg)) :=
  (globalPkInterpolationLinear (receiverInterpolationComplex alpha p hsg)
    (receiverInterpolationVertices alpha p)).comp (velocityTrialDataLinear hk strip hp)

@[simp] theorem velocityTrialInterpolantLinear_apply (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) :
    velocityTrialInterpolantLinear hk strip hp hsg w=
      velocityTrialInterpolant hk strip hp hsg w.1 w.2.1 w.2.2 := rfl

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- The exact existing trial; only its linear structure is now exposed. -/
def normalizedVelocityTrialLinear (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    VelocityTrialInput k alpha →ₗ[ℝ] R.geometry.Gauge R.traceGeometry k where
  toFun w := R.normalizedVelocityTrial hk strip he hsg w.1 w.2.1 w.2.2
  map_add' w z := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h := congrArg
      (fun f => f.val (receiverInterpolationIndex hsg
        (RitzPk.PlanarGeometry.frameIndex (R.frameIndex.symm i))))
      (map_add ((velocityTrialInterpolantLinear hk strip R.positive hsg).comp
        (velocityInputShortScaleInv p.u)) w z)
    exact h
  map_smul' a w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h := congrArg
      (fun f => f.val (receiverInterpolationIndex hsg
        (RitzPk.PlanarGeometry.frameIndex (R.frameIndex.symm i))))
      (map_smul ((velocityTrialInterpolantLinear hk strip R.positive hsg).comp
        (velocityInputShortScaleInv p.u)) a w)
    exact h

@[simp] theorem normalizedVelocityTrialLinear_apply (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w : VelocityTrialInput k alpha) :
    R.normalizedVelocityTrialLinear hk strip he hsg w=
      R.normalizedVelocityTrial hk strip he hsg w.1 w.2.1 w.2.2 := rfl

def normalizedVelocityTrialAction (strip : FullStripLift k) (he : p.epsilon ≤ 1/4)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    RealAction (VelocityTrialInput k alpha) :=
  (p.u/p.epsilon) • pullAction (R.response k hk).bare
    (R.normalizedVelocityTrialLinear hk strip he hsg)

@[simp] theorem normalizedVelocityTrialAction_apply (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (w z : VelocityTrialInput k alpha) :
    R.normalizedVelocityTrialAction hk strip he hsg w z=
      (p.u/p.epsilon)*(R.response k hk).bare
        (R.normalizedVelocityTrial hk strip he hsg w.1 w.2.1 w.2.2)
        (R.normalizedVelocityTrial hk strip he hsg z.1 z.2.1 z.2.2) := rfl

theorem normalizedVelocityTrialAction_symmetric (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    actionSymmetric (R.normalizedVelocityTrialAction hk strip he hsg) := by
  intro w z
  rw [R.normalizedVelocityTrialAction_apply,R.normalizedVelocityTrialAction_apply,
    (R.response k hk).bareSymm]

end PhysicalModel
end RitzPk.Completion.Planar
