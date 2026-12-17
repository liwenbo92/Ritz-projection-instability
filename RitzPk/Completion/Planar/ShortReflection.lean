import RitzPk.Completion.Planar.BellmanForms

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

variable {k : ℕ} {alpha : ℝ}

def shortReflection (k : ℕ) (alpha : ℝ) : Module.End ℝ (PlanarState k alpha) where
  toFun x := (x.1, x.2.1, x.2.2.1, -x.2.2.2)
  map_add' x y := by
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    exact neg_add x.2.2.2 y.2.2.2
  map_smul' a x := by
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    exact (smul_neg a x.2.2.2).symm

@[simp] theorem shortReflection_involutive (x : PlanarState k alpha) :
    shortReflection k alpha (shortReflection k alpha x) = x := by
  rcases x with ⟨F,q,c,H⟩
  change (F,q,c,- -H) = (F,q,c,H)
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (neg_neg H)))

theorem shortReflection_coefficient (x : PlanarState k alpha)
    (block : Fin 4) (a : Exponent 1 k) :
    stateCoefficient (shortReflection k alpha x) block a =
      if block = 3 then -stateCoefficient x block a else stateCoefficient x block a := by
  fin_cases block <;> simp [shortReflection, stateCoefficient, map_neg]

@[simp] theorem coefficientSq_neg (q : totalDegreeSpace 1 k) :
    coefficientSq (-q) = coefficientSq q := by
  simp only [coefficientSq, map_neg, Pi.neg_apply, neg_sq]

@[simp] theorem shortReflection_stateSq (x : PlanarState k alpha) :
    stateSq (shortReflection k alpha x) = stateSq x := by
  change coefficientSq x.1.val + coefficientSq x.2.1.val +
    coefficientSq x.2.2.1.val + coefficientSq (-x.2.2.2.val) = stateSq x
  rw [coefficientSq_neg]
  rfl

theorem shortReflection_legal (hk : 0 < k) (x v : PlanarState k alpha)
    (h : LegalVelocity hk x v) :
    LegalVelocity hk (shortReflection k alpha x) (shortReflection k alpha v) := h

@[simp] theorem shortReflection_longF (hk : 0 < k) (x v : PlanarState k alpha) :
    longF hk (shortReflection k alpha x) (shortReflection k alpha v) = longF hk x v := rfl

@[simp] theorem shortReflection_longG (hk : 0 < k) (x v : PlanarState k alpha) :
    longG hk (shortReflection k alpha x) (shortReflection k alpha v) = longG hk x v := rfl

theorem shortReflection_shortVelocity (hk : 0 < k) (x v : PlanarState k alpha) :
    shortVelocity hk (shortReflection k alpha x) (shortReflection k alpha v) =
      -shortVelocity hk x v := by
  change -v.2.2.2.val + lineEulerLinear hk (-x.2.2.2.val) =
    -(v.2.2.2.val + lineEulerLinear hk x.2.2.2.val)
  rw [map_neg, neg_add]

theorem stripPair_neg_neg (q r : totalDegreeSpace 1 k) :
    stripPair k (-q) (-r) = stripPair k q r := by
  simp only [← stripAction_apply, map_neg, LinearMap.neg_apply, neg_neg]

/-- All short coefficients are reflected, so the exact spatial integral
and top-degree strip correction are both preserved. -/
@[simp] theorem shortReflection_runningCost (hk : 0 < k)
    (x v : PlanarState k alpha) :
    runningCost hk (shortReflection k alpha x) (shortReflection k alpha v) =
      runningCost hk x v := by
  have hD : lineDerivative (shortReflection k alpha x).2.2.2.val =
      -lineDerivative x.2.2.2.val := (lineDerivativeLinear k).map_neg _
  unfold runningCost
  rw [shortReflection_longF, shortReflection_longG, shortReflection_shortVelocity,
    stripPair_neg_neg, hD]
  have hn (p : totalDegreeSpace 1 k) (t : ℝ) : lineValue (-p) t = -lineValue p t := rfl
  simp only [hn, neg_mul_neg]

namespace FullTrajectory
variable (hk : 0 < k) (T : FullTrajectory (alpha := alpha) hk)

/-- A genuine trajectory operation, with every inherited field supplied. -/
def reflectShort : FullTrajectory (alpha := alpha) hk where
  state s := shortReflection k alpha (T.state s)
  velocity s := shortReflection k alpha (T.velocity s)
  legal s hs := shortReflection_legal hk _ _ (T.legal s hs)
  derivative s hs block a := by
    by_cases h : block = 3
    · simpa only [shortReflection_coefficient, h, if_true] using!
        (T.derivative s hs block a).neg
    · simpa only [shortReflection_coefficient, h, if_false] using T.derivative s hs block a
  velocity_continuous block a := by
    by_cases h : block = 3
    · simpa only [shortReflection_coefficient, h, if_true] using!
        (T.velocity_continuous block a).neg
    · simpa only [shortReflection_coefficient, h, if_false] using T.velocity_continuous block a
  exponential := by simpa only [shortReflection_stateSq] using T.exponential
  integrable := by simpa only [shortReflection_runningCost] using T.integrable

@[simp] theorem reflectShort_state (s : ℝ) :
    (T.reflectShort hk).state s = shortReflection k alpha (T.state s) := rfl

@[simp] theorem reflectShort_cost : (T.reflectShort hk).cost hk = T.cost hk := by
  simp only [cost, reflectShort, shortReflection_runningCost]

end FullTrajectory

namespace FullBellmanValue
variable (hk : 0 < k) (V : FullBellmanValue (alpha := alpha) hk)

/-- The actual attained infinite-time value is invariant under H-reflection. -/
theorem shortReflection_diagonal (x : PlanarState k alpha) :
    V.P (shortReflection k alpha x) (shortReflection k alpha x) = V.P x x := by
  have hle (z : PlanarState k alpha) :
      V.P (shortReflection k alpha z) (shortReflection k alpha z) ≤ V.P z z := by
    obtain ⟨T,hT0,hT⟩ := V.attained_path z
    have h := V.lower_bound (T.reflectShort hk)
    simpa only [FullTrajectory.reflectShort_state, FullTrajectory.reflectShort_cost,
      hT0,hT] using h
  exact le_antisymm (hle x) (by
    simpa only [shortReflection_involutive] using hle (shortReflection k alpha x))

theorem shortReflection_pairing (x y : PlanarState k alpha) :
    V.P (shortReflection k alpha x) (shortReflection k alpha y) = V.P x y := by
  have hp := V.shortReflection_diagonal hk (x+y)
  have hm := V.shortReflection_diagonal hk (x-y)
  simp only [(shortReflection k alpha).map_add x y] at hp
  have hsub : shortReflection k alpha (x-y) =
      shortReflection k alpha x - shortReflection k alpha y := by
    exact LinearMap.map_sub (M := PlanarState k alpha) (M₂ := PlanarState k alpha)
      (σ := RingHom.id ℝ) (shortReflection k alpha) x y
  rw [hsub] at hm
  rw [action_polarization V.P V.symmetric
    (shortReflection k alpha x) (shortReflection k alpha y),
    action_polarization V.P V.symmetric x y]
  rw [hp,hm]

/-- Reflection fixes the entire F,q,c sector and negates the whole H
sector.  Their value pairing vanishes without assuming either sector's
trajectory is a separately attained minimizer. -/
theorem short_long_orthogonal
    (H : endpointZeroBlock k (linePoint 0) (linePoint 1))
    (F : lineAnchor k alpha) (q : lineAnchor k 1) (c : lineAnchor k 0) :
    V.P (0,0,0,H) (F,q,c,0) = 0 := by
  have hs : shortReflection k alpha (0,0,0,H) = -((0,0,0,H) : PlanarState k alpha) := by
    simp [shortReflection]
    exact ⟨(@neg_zero (lineAnchor k alpha) _).symm, (@neg_zero (lineAnchor k 1) _).symm,
      (@neg_zero (lineAnchor k 0) _).symm⟩
  have hl : shortReflection k alpha (F,q,c,0) = (F,q,c,0) := by
    simp [shortReflection]
    exact @neg_zero (endpointZeroBlock k (linePoint 0) (linePoint 1)) _
  have h := V.shortReflection_pairing hk (0,0,0,H) (F,q,c,0)
  rw [hs,hl,← neg_one_smul ℝ ((0,0,0,H) : PlanarState k alpha),map_smul,LinearMap.smul_apply,smul_eq_mul,neg_one_mul] at h
  linarith

/-- The precise reduction needed by the inherited mixed-row theorem.
It removes only the independent short block from the *pairing*, not
from the original full trajectory space. -/
theorem mixed_pairing_remove_short (q : lineAnchor k 1) (c : lineAnchor k 0)
    (H : endpointZeroBlock k (linePoint 0) (linePoint 1)) (F : lineAnchor k alpha) :
    V.P (0,q,c,H) (F,0,0,0) = V.P (0,q,c,0) (F,0,0,0) := by
  have hsplit : ((0,q,c,H) : PlanarState k alpha) = (0,q,c,0)+(0,0,0,H) := by
    simp
  rw [hsplit,map_add,LinearMap.add_apply,V.short_long_orthogonal hk,add_zero]

end FullBellmanValue
end RitzPk.Completion.Planar
