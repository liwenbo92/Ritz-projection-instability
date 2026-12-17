import RitzPk.Completion.Planar.CollarSourceCut

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

def physicalTrialEdgeTraceLinear (hk : 0 < k) (alpha : ℝ) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun x := physicalTrialEdgeTrace hk x e
  map_add' x y := by
    change edgePolynomial ((planarTraceLinearEquiv hk).symm (x+y)) e =
      edgePolynomial ((planarTraceLinearEquiv hk).symm x) e+
        edgePolynomial ((planarTraceLinearEquiv hk).symm y) e
    rw [map_add]
    fin_cases e <;> rfl
  map_smul' a x := by
    change edgePolynomial ((planarTraceLinearEquiv hk).symm (a • x)) e =
      a • edgePolynomial ((planarTraceLinearEquiv hk).symm x) e
    rw [map_smul]
    fin_cases e <;> rfl

def physicalTrialRawEdgeVelocityLinear (hk : 0 < k) (alpha eta : ℝ) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (physicalTrialEdgeTraceLinear hk alpha e).comp (physicalTrialGenerator hk alpha eta)+
    (lineConstantLinear k).comp
      ((physicalTrialCommonVelocity alpha eta).comp (stateBlockLinear k alpha 0))

@[simp] theorem physicalTrialRawEdgeVelocityLinear_apply (hk : 0 < k)
    (eta : ℝ) (e : Fin 4) (x : PlanarState k alpha) :
    physicalTrialRawEdgeVelocityLinear hk alpha eta e x =
      physicalTrialRawEdgeVelocity hk eta x e := rfl

def literalCollarPolynomialLinear (k : ℕ) (e : Fin 4) :
    Module.End ℝ (totalDegreeSpace 1 k) where
  toFun := literalCollarPolynomial e
  map_add' p q := by
    unfold literalCollarPolynomial
    split_ifs
    · apply Subtype.ext
      rfl
    · rfl
  map_smul' a p := by
    unfold literalCollarPolynomial
    split_ifs
    · apply Subtype.ext
      rfl
    · rfl

def literalCollarTraceLinear (hk : 0 < k) (alpha : ℝ) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (literalCollarPolynomialLinear k e).comp (physicalTrialEdgeTraceLinear hk alpha e)

def literalCollarVelocityLinear (hk : 0 < k) (alpha eta : ℝ) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (literalCollarPolynomialLinear k e).comp
    (physicalTrialRawEdgeVelocityLinear hk alpha eta e)

@[simp] theorem literalCollarTraceLinear_apply (hk : 0 < k)
    (e : Fin 4) (x : PlanarState k alpha) :
    literalCollarTraceLinear hk alpha e x = literalCollarTrace hk x e := rfl

@[simp] theorem literalCollarVelocityLinear_apply (hk : 0 < k)
    (eta : ℝ) (e : Fin 4) (x : PlanarState k alpha) :
    literalCollarVelocityLinear hk alpha eta e x =
      literalCollarVelocity hk eta x e := rfl

def materialStripBaseLinear (k : ℕ) : totalDegreeSpace 1 k →ₗ[ℝ] StripField k where
  toFun := materialStripBase
  map_add' p q := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  map_smul' a p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl

def materialStripCorrectionLinear (hk : 0 < k) (b : StripField 1) :
    totalDegreeSpace 1 k →ₗ[ℝ] StripField k where
  toFun := materialStripCorrection hk b
  map_add' p q := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (b.val i).val x*directional (linePoint 1) (p.val+q.val) (horizontalLinear x)=
      (b.val i).val x*directional (linePoint 1) p.val (horizontalLinear x)+
        (b.val i).val x*directional (linePoint 1) q.val (horizontalLinear x)
    rw [directional_add _
      ((totalDegree_contDiff p.property).differentiable (by simp))
      ((totalDegree_contDiff q.property).differentiable (by simp))]
    exact mul_add _ _ _
  map_smul' a p := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    change (b.val i).val x*directional (linePoint 1) (a • p.val) (horizontalLinear x)=
      a*((b.val i).val x*directional (linePoint 1) p.val (horizontalLinear x))
    rw [directional_smul _ a
      ((totalDegree_contDiff p.property).differentiable (by simp))]
    change _*(a*_) = a*(_*_)
    ring

def materialStripMismatchLinear (hk : 0 < k) (a : ℝ) :
    (totalDegreeSpace 1 k × totalDegreeSpace 1 k) →ₗ[ℝ] totalDegreeSpace 1 k :=
  LinearMap.snd ℝ _ _+
    (lineEulerLinear hk-a • lineDerivativeLinear k).comp (LinearMap.fst ℝ _ _)

@[simp] theorem materialStripMismatchLinear_apply (hk : 0 < k) (a : ℝ)
    (p d : totalDegreeSpace 1 k) :
    materialStripMismatchLinear hk a (p,d)=materialStripMismatch hk a p d := by
  change d+(lineEuler hk p-a • lineDerivative p)=d+lineEuler hk p-a • lineDerivative p
  abel

def materialStripDeviationLinear (hk : 0 < k) (strip : FullStripLift k) (a : ℝ) :
    (totalDegreeSpace 1 k × totalDegreeSpace 1 k) →ₗ[ℝ] StripField k :=
  strip.lift.comp (materialStripMismatchLinear hk a)+
    (materialStripCorrectionLinear hk (materialStripShear a)).comp (LinearMap.fst ℝ _ _)

@[simp] theorem materialStripDeviationLinear_apply (hk : 0 < k)
    (strip : FullStripLift k) (a : ℝ) (p d : totalDegreeSpace 1 k) :
    materialStripDeviationLinear hk strip a (p,d)=materialStripDeviation hk strip a p d := by
  change strip.lift (materialStripMismatchLinear hk a (p,d))+
    materialStripCorrection hk (materialStripShear a) p=_
  rw [materialStripMismatchLinear_apply]
  rfl

def literalCollarDeviationLinear (hk : 0 < k) (strip : FullStripLift k)
    (alpha : ℝ) (p : Parameters) (e : Fin 4) :
    PlanarState k alpha →ₗ[ℝ] StripField k :=
  (materialStripDeviationLinear hk strip
    (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))).comp
    ((literalCollarTraceLinear hk alpha e).prod
      (literalCollarVelocityLinear hk alpha p.eta e))

@[simp] theorem literalCollarDeviationLinear_apply (hk : 0 < k)
    (strip : FullStripLift k) (p : Parameters) (e : Fin 4) (x : PlanarState k alpha) :
    literalCollarDeviationLinear hk strip alpha p e x=
      materialStripDeviation hk strip
        (collarGeometricCenter (literalCollarEdge p e) (literalCollarDisplacement alpha p e))
        (literalCollarTrace hk x e) (literalCollarVelocity hk p.eta x e) := by
  exact materialStripDeviationLinear_apply hk strip _ _ _

/-- Derivatives are kept as complete degree-at-most-k semantic polynomials.
The embedding merely forgets the sharper derivative degree bound. -/
def trialPlaneDerivativeLinear (k : ℕ) (v : E 2) :
    Module.End ℝ (totalDegreeSpace 2 k) where
  toFun q := ⟨directional v q.val,
    totalDegreeSpace_mono (Nat.sub_le k 1) (directional_totalDegree_mem v q.property)⟩
  map_add' p q := Subtype.ext (directional_add v
    ((totalDegree_contDiff p.property).differentiable (by simp))
    ((totalDegree_contDiff q.property).differentiable (by simp)))
  map_smul' a p := Subtype.ext (directional_smul v a
    ((totalDegree_contDiff p.property).differentiable (by simp)))

def stripCellPolynomialLinear (k : ℕ) (i : Fin 2) :
    StripField k →ₗ[ℝ] totalDegreeSpace 2 k where
  toFun V := V.val i
  map_add' V W := rfl
  map_smul' a V := rfl

def horizontalPolynomialLinear (k : ℕ) :
    totalDegreeSpace 1 k →ₗ[ℝ] totalDegreeSpace 2 k :=
  (stripCellPolynomialLinear k 0).comp (materialStripBaseLinear k)

@[simp] theorem horizontalPolynomialLinear_apply (q : totalDegreeSpace 1 k) (x : E 2) :
    (horizontalPolynomialLinear k q).val x=lineValue q (x 0) := rfl

end RitzPk.Completion.Planar
