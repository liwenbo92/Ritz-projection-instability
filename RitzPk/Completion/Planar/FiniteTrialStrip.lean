import RitzPk.Completion.Planar.FiniteTrialCost

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

/-- The ordinary material shear is a*r on the lower triangle and
 a*r-(t+r-1) on the upper triangle. It is a continuous piecewise affine
function on the whole strip, with the original diagonal intact. -/
def materialStripShear (a : ℝ) : StripField 1 :=
  calibratedStripField (k := 1) (by omega) (lineConstant 0 a) (lineConstant 0 1) (-1)

theorem materialStripShear_bottom (a t : ℝ) :
    ((materialStripShear a).val 0).val (stripPoint t 0) = 0 := by
  change 0*a = 0
  ring

theorem materialStripShear_top (a t : ℝ) :
    ((materialStripShear a).val 1).val (stripPoint t 1) = a-t := by
  change 1*a+(-1)*((1+t-1)*1) = a-t
  ring

theorem materialStripShear_left (a r : ℝ) :
    ((materialStripShear a).val 0).val (stripPoint 0 r) = r*a := rfl

theorem materialStripShear_right (a r : ℝ) :
    ((materialStripShear a).val 1).val (stripPoint 1 r) = r*(a-1) := by
  change r*a+(-1)*((r+1-1)*1) = r*(a-1)
  ring

/-- The zero-order material lift is a tangential polynomial on both
triangles. It is not the physical tangential-coordinate ridge after the
shear. This distinction is needed for ordinary radial matching. -/
def materialStripBase (p : totalDegreeSpace 1 k) : StripField k :=
  ⟨fun _ => ⟨fun x => p.val (horizontalLinear x),
    totalDegree_comp_affine p.property horizontalLinear.toAffineMap⟩,
    by intro i j x hi hj; rfl⟩

/-- Multiplication by a piecewise affine shear preserves total degree:
p' has degree at most k-1. Agreement holds on the entire diagonal. -/
def materialStripCorrection (hk : 0 < k) (b : StripField 1)
    (p : totalDegreeSpace 1 k) : StripField k := by
  refine ⟨fun i => ⟨fun x => (b.val i).val x*
    directional (linePoint 1) p.val (horizontalLinear x),?_⟩,?_⟩
  · exact totalDegreeSpace_mono (show 1+(k-1) ≤ k by omega)
      (totalDegree_mul_mem (b.val i).property
        (totalDegree_comp_affine (directional_totalDegree_mem (linePoint 1) p.property)
          horizontalLinear.toAffineMap))
  · intro i j x hi hj
    change (b.val i).val x*_ = (b.val j).val x*_
    rw [b.property i j x hi hj]

@[simp] theorem materialStripBase_value (p : totalDegreeSpace 1 k)
    (i : Fin 2) (t r : ℝ) :
    ((materialStripBase p).val i).val (stripPoint t r) = lineValue p t := rfl

@[simp] theorem materialStripCorrection_value (hk : 0 < k) (b : StripField 1)
    (p : totalDegreeSpace 1 k) (i : Fin 2) (t r : ℝ) :
    ((materialStripCorrection hk b p).val i).val (stripPoint t r) =
      (b.val i).val (stripPoint t r)*lineValue (lineDerivative p) t := rfl

def materialStripMismatch (hk : 0 < k) (a : ℝ)
    (p d : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  d+lineEuler hk p-a • lineDerivative p

theorem materialStripMismatch_value (hk : 0 < k) (a t : ℝ)
    (p d : totalDegreeSpace 1 k) :
    lineValue (materialStripMismatch hk a p d) t =
      lineValue d t+(t-a)*lineValue (lineDerivative p) t := by
  change lineValue d t+t*lineValue (lineDerivative p) t-
    a*lineValue (lineDerivative p) t = _
  ring

def materialStripDeviation (hk : 0 < k) (strip : FullStripLift k) (a : ℝ)
    (p d : totalDegreeSpace 1 k) : StripField k :=
  strip.lift (materialStripMismatch hk a p d)+
    materialStripCorrection hk (materialStripShear a) p

/-- This field contains complete degree-k polynomials, with no endpoint
interpolation replacing the top polynomial. -/
def finiteMaterialStripTrial (hk : 0 < k) (strip : FullStripLift k)
    (a epsilon : ℝ) (p d : totalDegreeSpace 1 k) : StripField k :=
  materialStripBase p+epsilon • materialStripDeviation hk strip a p d

theorem materialStripDeviation_bottom (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((materialStripDeviation hk strip a p d).val 0).val (stripPoint t 0) = 0 := by
  change ((strip.lift (materialStripMismatch hk a p d)).val 0).val (stripPoint t 0)+
    ((materialStripCorrection hk (materialStripShear a) p).val 0).val (stripPoint t 0) = 0
  rw [strip.bottom _ t ht,materialStripCorrection_value,materialStripShear_bottom]
  ring

theorem materialStripDeviation_top (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((materialStripDeviation hk strip a p d).val 1).val (stripPoint t 1) = lineValue d t := by
  change ((strip.lift (materialStripMismatch hk a p d)).val 1).val (stripPoint t 1)+
    ((materialStripCorrection hk (materialStripShear a) p).val 1).val (stripPoint t 1) = _
  rw [strip.top _ t ht,materialStripCorrection_value,materialStripShear_top,
    materialStripMismatch_value]
  ring

theorem materialStripDeviation_left (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((materialStripDeviation hk strip a p d).val 0).val (stripPoint 0 r) = r*lineValue d 0 := by
  change ((strip.lift (materialStripMismatch hk a p d)).val 0).val (stripPoint 0 r)+
    ((materialStripCorrection hk (materialStripShear a) p).val 0).val (stripPoint 0 r) = _
  rw [strip.shortLeft _ r hr,materialStripCorrection_value,materialStripShear_left,
    materialStripMismatch_value]
  ring

theorem materialStripDeviation_right (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((materialStripDeviation hk strip a p d).val 1).val (stripPoint 1 r) = r*lineValue d 1 := by
  change ((strip.lift (materialStripMismatch hk a p d)).val 1).val (stripPoint 1 r)+
    ((materialStripCorrection hk (materialStripShear a) p).val 1).val (stripPoint 1 r) = _
  rw [strip.shortRight _ r hr,materialStripCorrection_value,materialStripShear_right,
    materialStripMismatch_value]
  ring

theorem finiteMaterialStripTrial_bottom (hk : 0 < k) (strip : FullStripLift k)
    (a epsilon : ℝ) (p d : totalDegreeSpace 1 k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((finiteMaterialStripTrial hk strip a epsilon p d).val 0).val (stripPoint t 0) =
      lineValue p t := by
  change ((materialStripBase p).val 0).val (stripPoint t 0)+
    epsilon*((materialStripDeviation hk strip a p d).val 0).val (stripPoint t 0) = _
  rw [materialStripBase_value,materialStripDeviation_bottom hk strip a p d t ht]
  ring

theorem finiteMaterialStripTrial_top (hk : 0 < k) (strip : FullStripLift k)
    (a epsilon : ℝ) (p d : totalDegreeSpace 1 k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((finiteMaterialStripTrial hk strip a epsilon p d).val 1).val (stripPoint t 1) =
      lineValue (p+epsilon • d) t := by
  change ((materialStripBase p).val 1).val (stripPoint t 1)+
    epsilon*((materialStripDeviation hk strip a p d).val 1).val (stripPoint t 1) = _
  rw [materialStripBase_value,materialStripDeviation_top hk strip a p d t ht] <;> rfl

/-- The exact corrected normal field is the full calibrated strip lift;
this is an attained normal energy, not a sum of unrelated infima. -/
theorem materialStripDeviation_corrected (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) :
    materialStripDeviation hk strip a p d-materialStripCorrection hk (materialStripShear a) p =
      strip.lift (materialStripMismatch hk a p d) := by
  unfold materialStripDeviation
  abel

theorem materialStripDeviation_normalPair (hk : 0 < k) (strip : FullStripLift k)
    (a : ℝ) (p d : totalDegreeSpace 1 k) :
    let W := materialStripDeviation hk strip a p d-
      materialStripCorrection hk (materialStripShear a) p
    stripNormalPair W W = stripPair k (materialStripMismatch hk a p d)
      (materialStripMismatch hk a p d) := by
  dsimp only
  simp only [materialStripDeviation_corrected]
  exact strip.normalPair _ _

/-- All four raw trial velocities share their physical corner values.
The same common constant is restored on every edge. -/
theorem physicalTrial_raw_vertex_matches (hk : 0 < k) (eta : ℝ) (x : PlanarState k alpha) :
    lineValue (physicalTrialRawEdgeVelocity hk eta x 1) 0 =
      lineValue (physicalTrialRawEdgeVelocity hk eta x 0) 0 ∧
    lineValue (physicalTrialRawEdgeVelocity hk eta x 1) 1 =
      lineValue (physicalTrialRawEdgeVelocity hk eta x 2) 1 ∧
    lineValue (physicalTrialRawEdgeVelocity hk eta x 3) 0 =
      lineValue (physicalTrialRawEdgeVelocity hk eta x 0) 1 ∧
    lineValue (physicalTrialRawEdgeVelocity hk eta x 3) 1 =
      lineValue (physicalTrialRawEdgeVelocity hk eta x 2) 0 := by
  let T := planarTraceOfState hk (physicalTrialGenerator hk alpha eta x)
  change lineValue T.U 0+_ = lineValue T.F 0+_ ∧
    lineValue T.U 1+_ = lineValue T.V 1+_ ∧
    lineValue T.B 0+_ = lineValue T.F 1+_ ∧
    lineValue T.B 1+_ = lineValue T.V 0+_
  rw [T.r_match,T.a_match,T.v_match,T.p_match]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Boundary-only source hat. Its two affine pieces are the permitted
short-side midpoint data; this definition makes no extra mesh claim. -/
def materialSourceHat (r : ℝ) : ℝ := if r ≤ 1/2 then 2*r else 2*(1-r)

@[simp] theorem materialSourceHat_zero : materialSourceHat 0 = 0 := by norm_num [materialSourceHat]
@[simp] theorem materialSourceHat_half : materialSourceHat (1/2) = 1 := by norm_num [materialSourceHat]
@[simp] theorem materialSourceHat_one : materialSourceHat 1 = 0 := by norm_num [materialSourceHat]

def materialSourceTrace (d lambda slope r : ℝ) : ℝ :=
  r*d+lambda*materialSourceHat r*slope

/-- Exact complete exterior receiver corner values in receiver order
(A,N,C,B). The signs distinguish F's right side from B's left side. -/
theorem materialSource_receiver_values (d lambda Fprime Bprime : ℝ) :
    (![materialSourceTrace d (-lambda) Fprime 1,
        materialSourceTrace d (-lambda) Fprime (1/2),
        materialSourceTrace d lambda Bprime 0,
        materialSourceTrace d lambda Bprime (1/2)] : Fin 4 → ℝ) =
      ![d,d/2-lambda*Fprime,0,d/2+lambda*Bprime] := by
  funext i
  fin_cases i <;> norm_num [materialSourceTrace,materialSourceHat] <;> ring

end RitzPk.Completion.Planar
