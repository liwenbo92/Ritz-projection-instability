import RitzPk.Interface.MatchedLocalPk
import RitzPk.Seeds.PlanarTraceLinear
import RitzPk.Completion.Planar.EndpointAdapters
import RitzPk.Polynomial.DerivativeDegree

/-!
# Complete normal strip problem and one-dimensional operators

The normal action is an actual integral over the two original triangles.
The diagonal is kept whole; no invariance under arbitrary diagonal
subdivision is asserted.  The full degree-k space is used on each triangle.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

variable {k : ℕ}

theorem lineValue_eq_zero_of_Ioo (q : totalDegreeSpace 1 k)
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, lineValue q t = 0) : q = 0 := by
  apply Subtype.ext
  apply totalDegree_eq_zero_of_eqOn_open q.property
    (U := {x : E 1 | x 0 ∈ Ioo (0 : ℝ) 1})
    (isOpen_Ioo.preimage (coordinate_contDiff 1 0).continuous)
  · refine ⟨linePoint (1 / 2), ?_⟩
    norm_num [linePoint]
  · intro x hx
    have h := hz (x 0) hx
    simpa only [lineValue, linePoint_coordinate] using h

theorem lineValue_exists_nonzero (q : totalDegreeSpace 1 k) (hq : q ≠ 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1, lineValue q t ≠ 0 := by
  by_contra h
  apply hq
  apply lineValue_eq_zero_of_Ioo
  intro t ht
  by_contra hne
  exact h ⟨t, ht, hne⟩

/-- Strict positivity uses the continuous interval integral, not a positivity
postulate for a chosen coefficient matrix. This also holds in degree zero. -/
theorem lineL2_positive (q : totalDegreeSpace 1 k) (hq : q ≠ 0) :
    0 < ∫ t in (0 : ℝ)..1, lineValue q t * lineValue q t := by
  obtain ⟨t, ht, hne⟩ := lineValue_exists_nonzero q hq
  apply intervalIntegral.integral_pos (by norm_num)
    ((lineValue_continuous q).mul (lineValue_continuous q)).continuousOn
  · intro s hs
    exact mul_self_nonneg _
  · refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    simpa only [pow_two] using! sq_pos_of_ne_zero hne

theorem lineL2_nonneg (q : totalDegreeSpace 1 k) :
    0 ≤ ∫ t in (0 : ℝ)..1, lineValue q t * lineValue q t := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact mul_self_nonneg _

theorem lineL2_eq_zero_iff (q : totalDegreeSpace 1 k) :
    (∫ t in (0 : ℝ)..1, lineValue q t * lineValue q t) = 0 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have hp := lineL2_positive q hq
    linarith
  · rintro rfl
    simp [lineValue]

/-- t q'(t), still degree at most k, rather than an artificial degree k+1. -/
def lineEuler (hk : 0 < k) (q : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  ⟨fun x => x 0 * directional (linePoint 1) q.val x,
    totalDegreeSpace_mono (show 1+(k-1) ≤ k by omega)
      (totalDegree_mul_mem (coordinate_mem 1 0)
        (directional_totalDegree_mem (linePoint 1) q.property))⟩

@[simp] theorem lineDerivative_zero : lineDerivative (0 : totalDegreeSpace 1 k) = 0 :=
  Subtype.ext (directional_const (linePoint 1) 0)

@[simp] theorem lineEuler_zero (hk : 0 < k) : lineEuler hk (0 : totalDegreeSpace 1 k) = 0 := by
  apply Subtype.ext
  funext x
  change x 0 * directional (linePoint 1) (fun _ => (0 : ℝ)) x = 0
  rw [directional_const, Pi.zero_apply, mul_zero]

/-- A zero line derivative forces a global constant; all ambient directions
are multiples of the actual Euclidean vector `linePoint 1`. -/
theorem lineValue_constant_of_derivative_zero (q : totalDegreeSpace 1 k)
    (h : lineDerivative q = 0) : ∀ t, lineValue q t = lineValue q 0 := by
  have hd (x : E 1) : fderiv ℝ q.val x (linePoint 1) = 0 :=
    congrArg (fun p : totalDegreeSpace 1 k => p.val x) h
  have hg (x : E 1) : fderiv ℝ q.val x = 0 := by
    ext v
    have hv : v = (v 0) • linePoint 1 :=
      (linePoint_coordinate v).symm.trans (linePoint_eq_smul (v 0))
    change fderiv ℝ q.val x v = 0
    rw [hv, map_smul, hd, smul_zero]
  have hc := totalDegree_constant_of_fderiv_zero_on_open q.property
    (U := univ) isOpen_univ ⟨0, mem_univ 0⟩ (fun x hx => hg x)
  intro t
  exact (hc (linePoint t)).trans (hc (linePoint 0)).symm

theorem line_eq_zero_of_derivative_zero_of_anchor (q : totalDegreeSpace 1 k)
    (h : lineDerivative q = 0) (a : ℝ) (ha : lineValue q a = 0) : q = 0 := by
  have hc := lineValue_constant_of_derivative_zero q h
  apply lineValue_eq_zero_of_Ioo
  intro t ht
  exact (hc t).trans ((hc a).symm.trans ha)

theorem lineDerivative_eq_zero_of_euler_zero (hk : 0 < k)
    (q : totalDegreeSpace 1 k) (h : lineEuler hk q = 0) : lineDerivative q = 0 := by
  apply lineValue_eq_zero_of_Ioo
  intro t ht
  have he := congrArg (fun p : totalDegreeSpace 1 k => lineValue p t) h
  change t * lineValue (lineDerivative q) t = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt ht.1)

def characteristicVelocity (hk : 0 < k) (alpha : ℝ)
    (F : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  -(lineEuler hk F-alpha • lineDerivative F)

theorem characteristicVelocity_anchor (hk : 0 < k) (alpha : ℝ)
    (F : totalDegreeSpace 1 k) : lineValue (characteristicVelocity hk alpha F) alpha = 0 := by
  change -(alpha * directional (linePoint 1) F.val (linePoint alpha) -
    alpha * directional (linePoint 1) F.val (linePoint alpha)) = 0
  ring

/-- Fixed coefficient Euclidean square; no topology on the space of all
functions is silently substituted for the finite polynomial topology. -/
def coefficientSq (q : totalDegreeSpace 1 k) : ℝ :=
  ∑ a : Exponent 1 k, ((polynomialEvalEquiv 1 k).symm q a)^2

theorem coefficientSq_nonneg (q : totalDegreeSpace 1 k) : 0 ≤ coefficientSq q :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coefficient_square_le (q : totalDegreeSpace 1 k) (a : Exponent 1 k) :
    ((polynomialEvalEquiv 1 k).symm q a)^2 ≤ coefficientSq q :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

@[simp] theorem coefficientSq_zero : coefficientSq (0 : totalDegreeSpace 1 k) = 0 := by
  simp [coefficientSq]

theorem coefficientSq_eq_zero_iff (q : totalDegreeSpace 1 k) :
    coefficientSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply (polynomialEvalEquiv 1 k).symm.injective
    have hc : (polynomialEvalEquiv 1 k).symm q = 0 := by
      funext a
      by_contra ha
      have hp := sq_pos_of_ne_zero ha
      have hb := coefficient_square_le q a
      rw [h] at hb
      linarith
    simpa only [map_zero] using hc
  · rintro rfl
    exact coefficientSq_zero

theorem coefficientSq_positive (q : totalDegreeSpace 1 k) (hq : q ≠ 0) :
    0 < coefficientSq q := by
  by_contra h
  exact hq ((coefficientSq_eq_zero_iff q).mp
    (le_antisymm (le_of_not_gt h) (coefficientSq_nonneg q)))

theorem coefficient_abs_le_sqrt (q : totalDegreeSpace 1 k) (a : Exponent 1 k) :
    |(polynomialEvalEquiv 1 k).symm q a| ≤ Real.sqrt (coefficientSq q) := by
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg (coefficientSq q))
  rw [Real.sq_sqrt (coefficientSq_nonneg q)]
  exact coefficient_square_le q a

def stateSq {alpha : ℝ} (x : PlanarState k alpha) : ℝ :=
  coefficientSq x.1.val+coefficientSq x.2.1.val+
    coefficientSq x.2.2.1.val+coefficientSq x.2.2.2.val

theorem stateSq_nonneg {alpha : ℝ} (x : PlanarState k alpha) : 0 ≤ stateSq x := by
  unfold stateSq
  linarith [coefficientSq_nonneg x.1.val, coefficientSq_nonneg x.2.1.val,
    coefficientSq_nonneg x.2.2.1.val, coefficientSq_nonneg x.2.2.2.val]

@[simp] theorem stateSq_zero {alpha : ℝ} : stateSq (0 : PlanarState k alpha) = 0 := by
  simp [stateSq]

/-- The square sees all four state blocks; no bubble or anchored endpoint
mode can disappear from this finite-coordinate control norm. -/
theorem stateSq_eq_zero_iff {alpha : ℝ} (x : PlanarState k alpha) :
    stateSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hF := coefficientSq_nonneg x.1.val
    have hq := coefficientSq_nonneg x.2.1.val
    have hc := coefficientSq_nonneg x.2.2.1.val
    have hH := coefficientSq_nonneg x.2.2.2.val
    unfold stateSq at h
    have eF : x.1 = 0 := Subtype.ext
      ((coefficientSq_eq_zero_iff x.1.val).mp (by linarith))
    have eq : x.2.1 = 0 := Subtype.ext
      ((coefficientSq_eq_zero_iff x.2.1.val).mp (by linarith))
    have ec : x.2.2.1 = 0 := Subtype.ext
      ((coefficientSq_eq_zero_iff x.2.2.1.val).mp (by linarith))
    have eH : x.2.2.2 = 0 := Subtype.ext
      ((coefficientSq_eq_zero_iff x.2.2.2.val).mp (by linarith))
    exact Prod.ext eF (Prod.ext eq (Prod.ext ec eH))
  · rintro rfl
    exact stateSq_zero

theorem stateSq_positive {alpha : ℝ} (x : PlanarState k alpha) (hx : x ≠ 0) :
    0 < stateSq x := by
  by_contra h
  exact hx ((stateSq_eq_zero_iff x).mp
    (le_antisymm (le_of_not_gt h) (stateSq_nonneg x)))

theorem stripCoefficient_pos (hk : 0 < k) : 0 < stripCoefficient k := by
  have hchoose : 0 < (Nat.choose (2*k) k : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show k ≤ 2*k by omega))
  unfold stripCoefficient
  positivity

theorem stripPair_symmetric (q y : totalDegreeSpace 1 k) : stripPair k q y = stripPair k y q := by
  simp [stripPair,mul_comm,mul_left_comm,mul_assoc]

theorem stripPair_nonneg (hk : 0 < k) (q : totalDegreeSpace 1 k) : 0 ≤ stripPair k q q := by
  have hi : 0 ≤ ∫ t in (0:ℝ)..1, lineValue q t*lineValue q t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    exact mul_self_nonneg _
  unfold stripPair
  have hc := stripCoefficient_pos hk
  nlinarith [sq_nonneg (lineTopCoefficient k q)]

/-- A project-specific strict norm assertion, obtained from the integral
term and polynomial uniqueness on (0,1). It is not a new norm axiom. -/
theorem stripPair_positive (hk : 0 < k) (q : totalDegreeSpace 1 k) (hq : q ≠ 0) :
    0 < stripPair k q q := by
  have hi := lineL2_positive q hq
  have hc := stripCoefficient_pos hk
  unfold stripPair
  nlinarith [mul_nonneg hc.le (sq_nonneg (lineTopCoefficient k q))]

theorem stripPair_eq_zero_iff (hk : 0 < k) (q : totalDegreeSpace 1 k) :
    stripPair k q q = 0 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have hp := stripPair_positive hk q hq
    linarith
  · rintro rfl
    simp [stripPair, lineValue, lineTopCoefficient]

def stripCell (i : Fin 2) : Set (E 2) :=
  if i = 0 then {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1}
  else {x | x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1}

abbrev StripField (k : ℕ) := matchedLocalPk (fun _ : Fin 2 => k) stripCell

def stripPoint (t r : ℝ) : E 2 := WithLp.toLp 2 ![t,r]

def stripBottomZero (U : StripField k) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (U.val 0).val (stripPoint t 0) = 0

def stripTop (U : StripField k) (q : totalDegreeSpace 1 k) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (U.val 1).val (stripPoint t 1) = lineValue q t

def stripNormalPair (U V : StripField k) : ℝ :=
  ∑ i : Fin 2, ∫ x in stripCell i,
    directional (stripPoint 0 1) (U.val i).val x *
      directional (stripPoint 0 1) (V.val i).val x

/-- The completion and recovered code use literally the same Euclidean
points.  Equality of cell sets is proved separately below. -/
theorem stripPoint_eq_recovered (t r : ℝ) :
    stripPoint t r = RitzPk.Strip.point t r := rfl

theorem stripCell_zero_eq_recovered : stripCell 0 = RitzPk.Strip.lowerTriangle := by
  ext x
  rw [RitzPk.Strip.lower_mem_iff]
  change (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1) ↔
    (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ x 1 ∧ x 1 ≤ 1-x 0)
  constructor
  · intro h
    exact ⟨⟨h.1, by linarith [h.2.1, h.2.2]⟩,
      ⟨h.2.1, by linarith [h.2.2]⟩⟩
  · intro h
    exact ⟨h.1.1, h.2.1, by linarith [h.2.2]⟩

theorem stripCell_one_eq_recovered : stripCell 1 = RitzPk.Strip.upperTriangle := by
  ext x
  rw [RitzPk.Strip.upper_mem_iff]
  change (x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1) ↔
    (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (1-x 0 ≤ x 1 ∧ x 1 ≤ 1)
  constructor
  · intro h
    exact ⟨⟨by linarith [h.2.1, h.2.2], h.1⟩,
      ⟨by linarith [h.2.2], h.2.1⟩⟩
  · intro h
    exact ⟨h.1.2, h.2.2, by linarith [h.2.1]⟩

/-- Every bottom-zero completion field is a recovered full competitor.
No condition is imposed on either short edge. -/
def stripToRecovered (U : StripField k) (hbottom : stripBottomZero U) :
    RitzPk.Strip.Field k where
  lower := U.val 0
  upper := U.val 1
  bottom := hbottom
  diagonal := by
    intro t ht
    apply U.property 0 1 (stripPoint t (1-t))
    · change 0 ≤ t ∧ 0 ≤ 1-t ∧ t+(1-t) ≤ 1
      exact ⟨ht.1, by linarith [ht.2], by linarith⟩
    · change t ≤ 1 ∧ 1-t ≤ 1 ∧ 1 ≤ t+(1-t)
      exact ⟨ht.2, by linarith [ht.1], by linarith⟩

/-- Recover the whole matched two-cell field.  Matching is checked on
the actual intersection, not merely at the diagonal endpoints. -/
def stripFromRecovered (U : RitzPk.Strip.Field k) : StripField k := by
  refine ⟨![U.lower, U.upper], ?_⟩
  intro i j x hi hj
  fin_cases i <;> fin_cases j
  · rfl
  · have hl : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 := by
      simpa [stripCell] using hi
    have hu : x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 := by
      simpa [stripCell] using hj
    have he : RitzPk.Strip.point (x 0) (1-x 0) = x := by
      ext a
      fin_cases a
      · rfl
      · change 1-x 0 = x 1
        linarith [hl.2.2, hu.2.2]
    change U.lower.val x = U.upper.val x
    simpa only [he] using U.diagonal (x 0) ⟨hl.1, hu.1⟩
  · have hl : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 := by
      simpa [stripCell] using hj
    have hu : x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 := by
      simpa [stripCell] using hi
    have he : RitzPk.Strip.point (x 0) (1-x 0) = x := by
      ext a
      fin_cases a
      · rfl
      · change 1-x 0 = x 1
        linarith [hl.2.2, hu.2.2]
    change U.upper.val x = U.lower.val x
    simpa only [he] using (U.diagonal (x 0) ⟨hl.1, hu.1⟩).symm
  · rfl

theorem stripFromRecovered_bottom (U : RitzPk.Strip.Field k) :
    stripBottomZero (stripFromRecovered U) := U.bottom

theorem stripFromRecovered_toRecovered (U : StripField k)
    (hbottom : stripBottomZero U) :
    stripFromRecovered (stripToRecovered U hbottom) = U := by
  apply Subtype.ext
  funext i
  fin_cases i <;> rfl

theorem stripToRecovered_fromRecovered (U : RitzPk.Strip.Field k) :
    stripToRecovered (stripFromRecovered U) (stripFromRecovered_bottom U) = U := by
  cases U
  rfl

/-- Identification of the actual physical bilinear forms, including
both closed triangular cells with their common Lebesgue measure. -/
theorem stripNormalPair_eq_recovered (U V : StripField k)
    (hU : stripBottomZero U) (hV : stripBottomZero V) :
    stripNormalPair U V =
      RitzPk.Strip.normalPair (stripToRecovered U hU) (stripToRecovered V hV) := by
  unfold stripNormalPair RitzPk.Strip.normalPair RitzPk.Strip.normalDerivative
    RitzPk.Strip.vertical
  rw [Fin.sum_univ_two, stripCell_zero_eq_recovered, stripCell_one_eq_recovered]
  rfl

theorem stripNormalPair_fromRecovered (U V : RitzPk.Strip.Field k) :
    stripNormalPair (stripFromRecovered U) (stripFromRecovered V) =
      RitzPk.Strip.normalPair U V := by
  rw [stripNormalPair_eq_recovered _ _
    (stripFromRecovered_bottom U) (stripFromRecovered_bottom V),
    stripToRecovered_fromRecovered, stripToRecovered_fromRecovered]

theorem stripToRecovered_top_of_stripTop (U : StripField k)
    (hU : stripBottomZero U) (q : totalDegreeSpace 1 k) (htop : stripTop U q) :
    (stripToRecovered U hU).top = linePolynomialOf q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).mono
  intro t ht
  rw [Set.mem_setOf_eq, RitzPk.Strip.Field.top_eval, linePolynomialOf_eval]
  exact htop t ⟨ht.1.le, ht.2.le⟩

/-- Projection to the actual horizontal Euclidean coordinate. -/
def horizontalLinear : E 2 →ₗ[ℝ] E 1 where
  toFun x := linePoint (x 0)
  map_add' x y := by ext i; rfl
  map_smul' r x := by ext i; rfl

def stripLowerPolynomial (hk : 0 < k) (p : totalDegreeSpace 1 (k-1)) :
    totalDegreeSpace 2 k :=
  ⟨fun x => x 1*p.val (linePoint (x 0)),
    totalDegreeSpace_mono (show 1+(k-1) ≤ k by omega)
      (totalDegree_mul_mem (coordinate_mem 2 1)
        (totalDegree_comp_affine p.property horizontalLinear.toAffineMap))⟩

def diagonalAffine : totalDegreeSpace 2 1 :=
  ⟨fun x => x 1+x 0-1,(totalDegreeSpace 2 1).sub_mem
    ((totalDegreeSpace 2 1).add_mem (coordinate_mem 2 1) (coordinate_mem 2 0))
    (const_mem 2 1 1)⟩

def stripUpperPolynomial (hk : 0 < k) (p D : totalDegreeSpace 1 (k-1)) (a : ℝ) :
    totalDegreeSpace 2 k :=
  stripLowerPolynomial hk p+a •
    ⟨fun x => (x 1+x 0-1)*D.val (linePoint (x 0)),
      totalDegreeSpace_mono (show 1+(k-1) ≤ k by omega)
        (totalDegree_mul_mem diagonalAffine.property
          (totalDegree_comp_affine D.property horizontalLinear.toAffineMap))⟩

def calibratedStripField (hk : 0 < k) (p D : totalDegreeSpace 1 (k-1)) (a : ℝ) :
    StripField k := by
  refine ⟨![stripLowerPolynomial hk p,stripUpperPolynomial hk p D a],?_⟩
  intro i j x hi hj
  fin_cases i <;> fin_cases j
  · rfl
  · have hl : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 := by simpa [stripCell] using hi
    have hu : x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 := by simpa [stripCell] using hj
    have hd : x 1+x 0-1 = 0 := by linarith [hl.2.2,hu.2.2]
    change x 1*p.val (linePoint (x 0)) =
      x 1*p.val (linePoint (x 0))+a*((x 1+x 0-1)*D.val (linePoint (x 0)))
    rw [hd]
    ring
  · have hl : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 := by simpa [stripCell] using hj
    have hu : x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0+x 1 := by simpa [stripCell] using hi
    have hd : x 1+x 0-1 = 0 := by linarith [hl.2.2,hu.2.2]
    change x 1*p.val (linePoint (x 0))+a*((x 1+x 0-1)*D.val (linePoint (x 0))) =
      x 1*p.val (linePoint (x 0))
    rw [hd]
    ring
  · rfl

theorem calibratedStripField_bottom (hk : 0 < k)
    (p D : totalDegreeSpace 1 (k-1)) (a : ℝ) :
    stripBottomZero (calibratedStripField hk p D a) := by
  intro t ht
  change 0*p.val (linePoint t) = 0
  ring

theorem calibratedStripField_top (hk : 0 < k)
    (p D : totalDegreeSpace 1 (k-1)) (a t : ℝ) :
    ((calibratedStripField hk p D a).val 1).val (stripPoint t 1) =
      lineValue p t+a*t*lineValue D t := by
  change 1*p.val (linePoint t)+a*((1+t-1)*D.val (linePoint t)) = _
  unfold lineValue
  ring

theorem calibratedStripField_short (hk : 0 < k)
    (p D : totalDegreeSpace 1 (k-1)) (a r : ℝ) :
    ((calibratedStripField hk p D a).val 0).val (stripPoint 0 r) = r*lineValue p 0 ∧
    ((calibratedStripField hk p D a).val 1).val (stripPoint 1 r) =
      r*(lineValue p 1+a*lineValue D 1) := by
  constructor
  · rfl
  · change r*p.val (linePoint 1)+a*((r+1-1)*D.val (linePoint 1)) = _
    unfold lineValue
    ring

/-- One full linear minimizing lift, including the whole affine short traces.
The `normalPair` field is the physical identification of N_k, not a definition
of a surrogate energy. -/
structure FullStripLift (k : ℕ) where
  lift : totalDegreeSpace 1 k →ₗ[ℝ] StripField k
  bottom : ∀ q, stripBottomZero (lift q)
  top : ∀ q, stripTop (lift q) q
  shortLeft : ∀ q r, r ∈ Icc (0:ℝ) 1 →
    ((lift q).val 0).val (stripPoint 0 r) = r*lineValue q 0
  shortRight : ∀ q r, r ∈ Icc (0:ℝ) 1 →
    ((lift q).val 1).val (stripPoint 1 r) = r*lineValue q 1
  normalPair : ∀ q y, stripNormalPair (lift q) (lift y) = stripPair k q y
  minimizes : ∀ q U, stripBottomZero U → stripTop U q →
    stripNormalPair (lift q) (lift q) ≤ stripNormalPair U U
  unique : ∀ q U, stripBottomZero U → stripTop U q →
    stripNormalPair U U = stripPair k q q → U = lift q

theorem recovered_topScale_add (p q : Polynomial ℝ) :
    RitzPk.Strip.topScale k (p+q) =
      RitzPk.Strip.topScale k p + RitzPk.Strip.topScale k q := by
  simp only [RitzPk.Strip.topScale, Polynomial.coeff_add, add_div]

theorem recovered_topScale_smul (r : ℝ) (q : Polynomial ℝ) :
    RitzPk.Strip.topScale k (Polynomial.C r*q) = r*RitzPk.Strip.topScale k q := by
  rw [RitzPk.Strip.topScale, Polynomial.coeff_C_mul, RitzPk.Strip.topScale]
  ring

theorem recovered_lowPart_add (p q : Polynomial ℝ) :
    RitzPk.Strip.lowPart k (p+q) = RitzPk.Strip.lowPart k p + RitzPk.Strip.lowPart k q := by
  simp only [RitzPk.Strip.lowPart, recovered_topScale_add, Polynomial.C_add]
  ring

theorem recovered_lowPart_smul (r : ℝ) (q : Polynomial ℝ) :
    RitzPk.Strip.lowPart k (Polynomial.C r*q) = Polynomial.C r*RitzPk.Strip.lowPart k q := by
  simp only [RitzPk.Strip.lowPart, recovered_topScale_smul, Polynomial.C_mul]
  ring

/-- The actual recovered calibrated minimizer, as a linear map on the
completion's full semantic polynomial space. -/
def recoveredStripLift (hk : 0 < k) : totalDegreeSpace 1 k →ₗ[ℝ] StripField k where
  toFun q := stripFromRecovered (RitzPk.Strip.calibratedField k hk
    (linePolynomialOf q) (linePolynomialOf_degree q))
  map_add' q y := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    fin_cases i
    · change RitzPk.Strip.liftLower k (linePolynomialOf (q+y)) x =
        RitzPk.Strip.liftLower k (linePolynomialOf q) x +
          RitzPk.Strip.liftLower k (linePolynomialOf y) x
      rw [linePolynomialOf_add]
      simp only [RitzPk.Strip.liftLower, recovered_lowPart_add, Polynomial.eval_add]
      ring
    · change RitzPk.Strip.liftUpper k (linePolynomialOf (q+y)) x =
        RitzPk.Strip.liftUpper k (linePolynomialOf q) x +
          RitzPk.Strip.liftUpper k (linePolynomialOf y) x
      rw [linePolynomialOf_add]
      simp only [RitzPk.Strip.liftUpper, RitzPk.Strip.liftLower,
        recovered_lowPart_add, recovered_topScale_add, Polynomial.eval_add]
      ring
  map_smul' r q := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    fin_cases i
    · change RitzPk.Strip.liftLower k (linePolynomialOf (r • q)) x =
        r*RitzPk.Strip.liftLower k (linePolynomialOf q) x
      rw [linePolynomialOf_smul]
      simp only [RitzPk.Strip.liftLower, recovered_lowPart_smul,
        Polynomial.eval_mul, Polynomial.eval_C]
      ring
    · change RitzPk.Strip.liftUpper k (linePolynomialOf (r • q)) x =
        r*RitzPk.Strip.liftUpper k (linePolynomialOf q) x
      rw [linePolynomialOf_smul]
      simp only [RitzPk.Strip.liftUpper, RitzPk.Strip.liftLower,
        recovered_lowPart_smul, recovered_topScale_smul,
        Polynomial.eval_mul, Polynomial.eval_C]
      ring

theorem recoveredStripLift_bottom (hk : 0 < k) (q : totalDegreeSpace 1 k) :
    stripBottomZero (recoveredStripLift hk q) :=
  stripFromRecovered_bottom _

theorem recoveredStripLift_top (hk : 0 < k) (q : totalDegreeSpace 1 k) :
    stripTop (recoveredStripLift hk q) q := by
  intro t ht
  have h := RitzPk.Strip.Field.top_eval
    (RitzPk.Strip.calibratedField k hk (linePolynomialOf q) (linePolynomialOf_degree q)) t
  rw [RitzPk.Strip.calibrated_top, linePolynomialOf_eval] at h
  exact h.symm

/-- PINT + PNORM + PSTRIP, constructed from actual triangle integration,
full Legendre calibration and uniqueness against every full competitor. -/
def recoveredFullStripLift (k : ℕ) (hk : 0 < k) : FullStripLift k where
  lift := recoveredStripLift hk
  bottom := recoveredStripLift_bottom hk
  top := recoveredStripLift_top hk
  shortLeft := by
    intro q r hr
    simpa only [linePolynomialOf_eval] using!
      RitzPk.Strip.calibrated_short_zero k hk (linePolynomialOf q) (linePolynomialOf_degree q) r
  shortRight := by
    intro q r hr
    simpa only [linePolynomialOf_eval] using!
      RitzPk.Strip.calibrated_short_one k hk (linePolynomialOf q) (linePolynomialOf_degree q) r
  normalPair := by
    intro q y
    change stripNormalPair
      (stripFromRecovered (RitzPk.Strip.calibratedField k hk
        (linePolynomialOf q) (linePolynomialOf_degree q)))
      (stripFromRecovered (RitzPk.Strip.calibratedField k hk
        (linePolynomialOf y) (linePolynomialOf_degree y))) = _
    rw [stripNormalPair_fromRecovered, RitzPk.Strip.calibrated_normalPair,
      RitzPk.Strip.calibrated_top, ← stripPair_eq_exactPair]
  minimizes := by
    intro q U hbottom htop
    have hmin := RitzPk.Strip.calibrated_minimum hk
      (linePolynomialOf q) (linePolynomialOf_degree q) (stripToRecovered U hbottom)
      (stripToRecovered_top_of_stripTop U hbottom q htop)
    have hself : stripNormalPair (recoveredStripLift hk q) (recoveredStripLift hk q) =
        RitzPk.Strip.exactPair k (linePolynomialOf q) (linePolynomialOf q) := by
      change stripNormalPair
        (stripFromRecovered (RitzPk.Strip.calibratedField k hk
          (linePolynomialOf q) (linePolynomialOf_degree q)))
        (stripFromRecovered (RitzPk.Strip.calibratedField k hk
          (linePolynomialOf q) (linePolynomialOf_degree q))) = _
      rw [stripNormalPair_fromRecovered, RitzPk.Strip.calibrated_normalPair,
        RitzPk.Strip.calibrated_top]
    rw [hself, stripNormalPair_eq_recovered U U hbottom hbottom]
    exact hmin
  unique := by
    intro q U hbottom htop henergy
    have he : RitzPk.Strip.normalPair (stripToRecovered U hbottom) (stripToRecovered U hbottom) =
        RitzPk.Strip.exactPair k (linePolynomialOf q) (linePolynomialOf q) := by
      rw [← stripNormalPair_eq_recovered U U hbottom hbottom,
        henergy, stripPair_eq_exactPair]
    have hu := RitzPk.Strip.calibrated_unique hk
      (linePolynomialOf q) (linePolynomialOf_degree q) (stripToRecovered U hbottom)
      (stripToRecovered_top_of_stripTop U hbottom q htop) he
    have h := congrArg stripFromRecovered hu
    rw [stripFromRecovered_toRecovered] at h
    exact h

theorem fullStripLift_exists (k : ℕ) (hk : 0 < k) : Nonempty (FullStripLift k) :=
  ⟨recoveredFullStripLift k hk⟩

end RitzPk.Completion.Planar
