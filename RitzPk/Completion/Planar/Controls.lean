import RitzPk.Completion.Planar.Trace
import RitzPk.Completion.Planar.Strip

/-!
# All physical finite controls and complete limiting trajectories

The finite control space is the entire root-zero kernel of the actual
matched field. The limiting velocity space retains F, q, c and H. In
particular, the common physical child constant is not deleted when a
quotient trace is used to describe a state.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

abbrev FiniteControl := LinearMap.ker (R.response k hk).root

/-- Every root-zero mode is a control: bubbles, relative child constants,
whole-edge modes, and all remaining frame coordinates. -/
def fieldFor (x : R.geometry.Trace R.traceGeometry k) (v : R.FiniteControl hk) :
    R.geometry.Gauge R.traceGeometry k := (R.response k hk).zeroChild x+v.val

theorem fieldFor_root (x : R.geometry.Trace R.traceGeometry k) (v : R.FiniteControl hk) :
    (R.response k hk).root (R.fieldFor hk x v) = x := by
  have hv : (R.response k hk).root v.val = 0 := v.property
  simp only [fieldFor,map_add,(R.response k hk).rootSection,hv,add_zero]

def controlOfField (U : R.geometry.Gauge R.traceGeometry k) : R.FiniteControl hk :=
  ⟨U-(R.response k hk).zeroChild ((R.response k hk).root U),by
    rw [LinearMap.mem_ker,map_sub,(R.response k hk).rootSection,sub_self]⟩

theorem fieldFor_controlOfField (U : R.geometry.Gauge R.traceGeometry k) :
    R.fieldFor hk ((R.response k hk).root U) (R.controlOfField hk U) = U := by
  change _+(U-_) = U
  abel

theorem controlOfField_fieldFor (x : R.geometry.Trace R.traceGeometry k)
    (v : R.FiniteControl hk) :
    R.controlOfField hk (R.fieldFor hk x v) = v := by
  apply Subtype.ext
  change R.fieldFor hk x v-(R.response k hk).zeroChild
    ((R.response k hk).root (R.fieldFor hk x v)) = v.val
  rw [R.fieldFor_root]
  unfold fieldFor
  abel

/-- Exact parametrization of the complete physical root fibre. Surjectivity
is recorded as well as injectivity, so later minimizations cannot silently
restrict the class of legal competitors. -/
def finiteControlEquiv (x : R.geometry.Trace R.traceGeometry k) :
    R.FiniteControl hk ≃
      {U : R.geometry.Gauge R.traceGeometry k // (R.response k hk).root U = x} where
  toFun v := ⟨R.fieldFor hk x v, R.fieldFor_root hk x v⟩
  invFun U := R.controlOfField hk U.val
  left_inv v := R.controlOfField_fieldFor hk x v
  right_inv U := by
    apply Subtype.ext
    have h := R.fieldFor_controlOfField hk U.val
    simpa only [U.property] using h

def minimizingControl (x : R.geometry.Trace R.traceGeometry k) : R.FiniteControl hk :=
  R.controlOfField hk ((R.response k hk).lift
    (R.response k hk).stationaryResponse.S (R.response k hk).stationaryResponse.psd x)

theorem fieldFor_minimizingControl (x : R.geometry.Trace R.traceGeometry k) :
    R.fieldFor hk x (R.minimizingControl hk x) =
      (R.response k hk).lift (R.response k hk).stationaryResponse.S
        (R.response k hk).stationaryResponse.psd x := by
  have h := R.fieldFor_controlOfField hk
    ((R.response k hk).lift (R.response k hk).stationaryResponse.S
      (R.response k hk).stationaryResponse.psd x)
  simpa only [(R.response k hk).lift_trace] using! h

theorem minimizingControl_minimizes (x : R.geometry.Trace R.traceGeometry k)
    (v : R.FiniteControl hk) :
    (R.response k hk).loaded (R.response k hk).stationaryResponse.S
      (R.fieldFor hk x (R.minimizingControl hk x))
      (R.fieldFor hk x (R.minimizingControl hk x)) ≤
    (R.response k hk).loaded (R.response k hk).stationaryResponse.S
      (R.fieldFor hk x v) (R.fieldFor hk x v) := by
  rw [R.fieldFor_minimizingControl]
  exact ((R.response k hk).lift_minimizes
    (R.response k hk).stationaryResponse.S (R.response k hk).stationaryResponse.symm
    (R.response k hk).stationaryResponse.psd x).2 _ (R.fieldFor_root hk x v)

/-- Raw central F, with its *true child constant* restored. -/
def rawCentralF (U : R.geometry.Gauge R.traceGeometry k) : totalDegreeSpace 1 k :=
  ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 0) U)).1.val +
    lineConstant k (R.geometry.rawChild R.traceGeometry k (R.childIndex 0) U R.traceGeometry.anchor)

def characteristicMismatch (U : R.geometry.Gauge R.traceGeometry k) : totalDegreeSpace 1 k :=
  let F := ((physicalCoordinates R hk).equiv ((R.response k hk).root U)).1.val
  p.epsilon⁻¹ • (R.rawCentralF hk U-F)-characteristicVelocity hk alpha F

end PhysicalModel

/-- Entire limiting tangent constraint. All four state blocks remain variables. -/
def LegalVelocity (hk : 0 < k) (x v : PlanarState k alpha) : Prop :=
  v.1.val = characteristicVelocity hk alpha x.1.val

def longF (hk : 0 < k) (x v : PlanarState k alpha) : totalDegreeSpace 1 k :=
  v.2.1.val+lineEuler hk x.2.1.val

def longG (hk : 0 < k) (x v : PlanarState k alpha) : totalDegreeSpace 1 k :=
  v.2.2.1.val+lineEuler hk x.2.2.1.val+
    lineConstant k (alpha*lineValue (lineDerivative x.1.val) 0)

def shortVelocity (hk : 0 < k) (x v : PlanarState k alpha) : totalDegreeSpace 1 k :=
  v.2.2.2.val+lineEuler hk x.2.2.2.val

def runningCost (hk : 0 < k) (x v : PlanarState k alpha) : ℝ :=
  planarA alpha*stripPair k (longG hk x v) (longG hk x v)+
    planarB alpha*stripPair k (longG hk x v-longF hk x v) (longG hk x v-longF hk x v)+
    (1-alpha)*(∫ t in (0:ℝ)..1,
      lineValue (lineDerivative x.2.2.2.val) t*lineValue (lineDerivative x.2.2.2.val) t)+
    (1-alpha)⁻¹*stripPair k (shortVelocity hk x v) (shortVelocity hk x v)

theorem runningCost_nonneg (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (x v : PlanarState k alpha) : 0 ≤ runningCost hk x v := by
  have hab := planar_coefficients alpha ha ha'
  have hd : 0 < 1-alpha := by linarith
  unfold runningCost
  exact add_nonneg (add_nonneg
    (add_nonneg
      (mul_nonneg hab.1.le (stripPair_nonneg hk _))
      (mul_nonneg hab.2.1.le (stripPair_nonneg hk _)))
    (mul_nonneg hd.le (lineL2_nonneg _)))
    (mul_nonneg (inv_nonneg.mpr hd.le) (stripPair_nonneg hk _))

/-- The entire instantaneous zero-cost kernel. This is a preparatory
detectability statement, not a claim that a stationary kernel check by
itself proves stability of the attaining feedback. -/
theorem runningCost_eq_zero_iff (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3)
    (x v : PlanarState k alpha) :
    runningCost hk x v = 0 ↔
      longG hk x v = 0 ∧ longF hk x v = 0 ∧
      lineDerivative x.2.2.2.val = 0 ∧ shortVelocity hk x v = 0 := by
  have hab := planar_coefficients alpha ha ha'
  have hd : 0 < 1-alpha := by linarith
  have hg := stripPair_nonneg hk (longG hk x v)
  have hgf := stripPair_nonneg hk (longG hk x v-longF hk x v)
  have hH := lineL2_nonneg (lineDerivative x.2.2.2.val)
  have hs := stripPair_nonneg hk (shortVelocity hk x v)
  have tg := mul_nonneg hab.1.le hg
  have tgf := mul_nonneg hab.2.1.le hgf
  have tH := mul_nonneg hd.le hH
  have ts := mul_nonneg (inv_nonneg.mpr hd.le) hs
  constructor
  · intro h
    unfold runningCost at h
    have eg : longG hk x v = 0 := (stripPair_eq_zero_iff hk _).mp
      ((mul_eq_zero.mp (show planarA alpha *
        stripPair k (longG hk x v) (longG hk x v) = 0 by linarith)).resolve_left
        (ne_of_gt hab.1))
    have egf : longG hk x v-longF hk x v = 0 := (stripPair_eq_zero_iff hk _).mp
      ((mul_eq_zero.mp (show planarB alpha * stripPair k
        (longG hk x v-longF hk x v) (longG hk x v-longF hk x v) = 0 by
          linarith)).resolve_left (ne_of_gt hab.2.1))
    have eH : lineDerivative x.2.2.2.val = 0 := (lineL2_eq_zero_iff _).mp
      ((mul_eq_zero.mp (show (1-alpha) * (∫ t in (0 : ℝ)..1,
        lineValue (lineDerivative x.2.2.2.val) t *
          lineValue (lineDerivative x.2.2.2.val) t) = 0 by linarith)).resolve_left
        (ne_of_gt hd))
    have es : shortVelocity hk x v = 0 := (stripPair_eq_zero_iff hk _).mp
      ((mul_eq_zero.mp (show (1-alpha)⁻¹ * stripPair k
        (shortVelocity hk x v) (shortVelocity hk x v) = 0 by linarith)).resolve_left
        (inv_ne_zero (ne_of_gt hd)))
    refine ⟨eg, ?_, eH, es⟩
    exact (sub_eq_zero.mp egf).symm.trans eg
  · rintro ⟨eg, ef, eH, es⟩
    simp [runningCost, eg, ef, eH, es, stripPair, lineValue, lineTopCoefficient]

/-- In the zero-cost kernel the complete short-edge block vanishes because
both endpoints are anchored. This retains all interior coefficients of H. -/
theorem short_state_zero_of_runningCost_zero (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x v : PlanarState k alpha)
    (h : runningCost hk x v = 0) : x.2.2.2 = 0 := by
  apply Subtype.ext
  apply line_eq_zero_of_derivative_zero_of_anchor x.2.2.2.val
    ((runningCost_eq_zero_iff hk ha ha' x v).mp h).2.2.1 0
  exact x.2.2.2.property.1

def stateCoefficient (x : PlanarState k alpha) (block : Fin 4) (a : Exponent 1 k) : ℝ :=
  ![(polynomialEvalEquiv 1 k).symm x.1.val a,
    (polynomialEvalEquiv 1 k).symm x.2.1.val a,
    (polynomialEvalEquiv 1 k).symm x.2.2.1.val a,
    (polynomialEvalEquiv 1 k).symm x.2.2.2.val a] block

theorem stateCoefficient_ext (x y : PlanarState k alpha)
    (h : ∀ block a, stateCoefficient x block a = stateCoefficient y block a) : x = y := by
  have eF : x.1 = y.1 := Subtype.ext ((polynomialEvalEquiv 1 k).symm.injective
    (funext (fun a => h 0 a)))
  have eq : x.2.1 = y.2.1 := Subtype.ext ((polynomialEvalEquiv 1 k).symm.injective
    (funext (fun a => h 1 a)))
  have ec : x.2.2.1 = y.2.2.1 := Subtype.ext ((polynomialEvalEquiv 1 k).symm.injective
    (funext (fun a => h 2 a)))
  have eH : x.2.2.2 = y.2.2.2 := Subtype.ext ((polynomialEvalEquiv 1 k).symm.injective
    (funext (fun a => h 3 a)))
  exact Prod.ext eF (Prod.ext eq (Prod.ext ec eH))

theorem stateCoefficient_square_le (x : PlanarState k alpha)
    (block : Fin 4) (a : Exponent 1 k) :
    (stateCoefficient x block a)^2 ≤ stateSq x := by
  have hF := coefficient_square_le x.1.val a
  have hq := coefficient_square_le x.2.1.val a
  have hc := coefficient_square_le x.2.2.1.val a
  have hH := coefficient_square_le x.2.2.2.val a
  have nF := coefficientSq_nonneg x.1.val
  have nq := coefficientSq_nonneg x.2.1.val
  have nc := coefficientSq_nonneg x.2.2.1.val
  have nH := coefficientSq_nonneg x.2.2.2.val
  fin_cases block <;> simp [stateCoefficient] <;> unfold stateSq <;> linarith

/-- The legal trajectory class used by value verification. Exponential decay
is required for the complete state AND velocity, not only the q endpoint. -/
structure FullTrajectory (hk : 0 < k) where
  state : ℝ → PlanarState k alpha
  velocity : ℝ → PlanarState k alpha
  legal : ∀ s, 0 ≤ s → LegalVelocity hk (state s) (velocity s)
  derivative : ∀ s, 0 ≤ s → ∀ block a,
    HasDerivAt (fun t => stateCoefficient (state t) block a)
      (stateCoefficient (velocity s) block a) s
  /-- Continuity is relative to the closed time half-line, including right
  continuity at zero. Together with `derivative`, this is the source's C1
  legal class rather than merely an everywhere differentiable trajectory. -/
  velocity_continuous : ∀ block a,
    ContinuousOn (fun s => stateCoefficient (velocity s) block a) (Ici (0 : ℝ))
  exponential : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s, 0 ≤ s →
    stateSq (state s)+stateSq (velocity s) ≤ C^2*Real.exp (-2*c*s)
  integrable : IntegrableOn (fun s => runningCost hk (state s) (velocity s)) (Ici (0:ℝ))

def FullTrajectory.cost (hk : 0 < k) (T : FullTrajectory (alpha := alpha) hk) : ℝ :=
  ∫ s in Ici (0:ℝ), runningCost hk (T.state s) (T.velocity s)

theorem FullTrajectory.state_continuous (hk : 0 < k)
    (T : FullTrajectory (alpha := alpha) hk) (block : Fin 4) (a : Exponent 1 k) :
    ContinuousOn (fun s => stateCoefficient (T.state s) block a) (Ici (0 : ℝ)) := by
  intro s hs
  exact (T.derivative s hs block a).continuousAt.continuousWithinAt

/-- The algebraic equation obtained after both physical variational
inequalities and convergence of the actual optimizing controls. Stability
and infinite-time value verification are deliberately absent here. -/
structure AttainedBellmanEquation (hk : 0 < k) where
  P : RealAction (PlanarState k alpha)
  symmetric : actionSymmetric P
  nonnegative : actionPSD P
  residual_nonnegative : ∀ x v, LegalVelocity hk x v → 0 ≤ runningCost hk x v+2*P x v
  attained_control : ∀ x, ∃ v, LegalVelocity hk x v ∧ runningCost hk x v+2*P x v = 0

/-- Path attainment is additional to the attained nonnegative Bellman
residual. The latter alone permits unstable zero-cost feedback, so the
extension requires the complete exponentially decaying C1 legal class. -/
structure FullBellmanValue (hk : 0 < k) extends AttainedBellmanEquation (alpha := alpha) hk where
  attained_path : ∀ x, ∃ T : FullTrajectory (alpha := alpha) hk,
    T.state 0 = x ∧ T.cost hk = P x x
  lower_bound : ∀ T : FullTrajectory (alpha := alpha) hk,
    P (T.state 0) (T.state 0) ≤ T.cost hk

/-- Once both complete values are attained, the physical action identifies
their bilinear forms. This theorem makes no existence or stability claim. -/
theorem FullBellmanValue.unique (hk : 0 < k)
    (V W : FullBellmanValue (alpha := alpha) hk) : V.P = W.P := by
  have hd (x : PlanarState k alpha) : V.P x x = W.P x x := by
    obtain ⟨TV, hV0, hV⟩ := V.attained_path x
    obtain ⟨TW, hW0, hW⟩ := W.attained_path x
    have hVW := V.lower_bound TW
    have hWV := W.lower_bound TV
    rw [hW0, hW] at hVW
    rw [hV0, hV] at hWV
    exact le_antisymm hVW hWV
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [action_polarization V.P V.symmetric, action_polarization W.P W.symmetric,
    hd (x+y), hd (x-y)]

/-- Elementary penalty consequence used after a bound on *all* optimizing
controls and the complete mismatch has been established. -/
theorem penalty_square_bound {penalty regular mismatch C : ℝ}
    (hp : 0 < penalty) (hr : 0 ≤ regular)
    (h : regular+penalty*mismatch^2 ≤ C) : mismatch^2 ≤ C/penalty := by
  apply (le_div_iff₀ hp).2
  nlinarith

theorem penalty_mismatch_tendsto_zero
    (penalty mismatch : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ j, 0 < penalty j)
    (hbound : ∀ j, penalty j*(mismatch j)^2 ≤ C)
    (hdiv : Tendsto (fun j => C/penalty j) atTop (𝓝 0)) :
    Tendsto (fun j => (mismatch j)^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun j => sq_nonneg _) _ hdiv
  intro j
  exact (le_div_iff₀ (hp j)).2 (by simpa [mul_comm] using hbound j)

end RitzPk.Completion.Planar
