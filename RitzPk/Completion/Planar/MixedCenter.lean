import RitzPk.Completion.Planar.EndpointAdapters
import RitzPk.Seeds.PlanarTraceCoordinates
import RitzPk.Analysis.WeakHarmonicPolynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The all-degree positive mixed column

This is the scalar part of the planar argument. The complete strip endpoint
calibration is its input, and no physical width, cap limit, receiver, or
Bellman-value theorem is needed to choose the center. The exact factor
`1 / (1 + endpointRate alpha)` is retained in the quantitative lower bound.

The center depends on the fixed degree and its actual calibrated endpoint
polynomial. No degree-uniform center or physical-width bound is asserted.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Topology

variable {k : ℕ} {alpha : ℝ}

def endpointDimension (k : ℕ) : ℝ := k*(k+1)
def endpointSign (k : ℕ) : ℝ := (-1:ℝ)^(k+1)
def endpointRate (alpha : ℝ) : ℝ := Real.sqrt (1-3*alpha/2)

def characteristicSource (C : EndpointCalibration k) (alpha : ℝ) : lineAnchor k alpha :=
  ⟨C.Kone-lineConstant k (lineValue C.Kone alpha),by
    change lineValue C.Kone alpha-lineValue C.Kone alpha = 0
    ring⟩

def mixedFunctional (alpha : ℝ) (F : totalDegreeSpace 1 k) : ℝ :=
  ((5/3:ℝ)*alpha/(endpointDimension k*endpointRate alpha))*
    ∫ r in (0:ℝ)..1, Real.rpow r (endpointRate alpha)*
      lineValue (lineDerivative F) (alpha*(1-r))

theorem endpointDimension_pos (hk : 0 < k) : 0 < endpointDimension k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold endpointDimension
  positivity

theorem endpointRate_pos (ha' : alpha < 2/3) : 0 < endpointRate alpha := by
  apply Real.sqrt_pos.2
  linarith

@[simp] theorem endpointSign_abs (k : ℕ) : |endpointSign k| = 1 := by
  simp [endpointSign, abs_pow]

/-- Subtracting the actual common endpoint value changes only the quotient
representative, not any derivative in the mixed-column integral. -/
theorem characteristicSource_derivative (C : EndpointCalibration k) (alpha : ℝ) :
    lineDerivative (characteristicSource C alpha).val = lineDerivative C.Kone := by
  apply Subtype.ext
  change directional (linePoint 1)
    (C.Kone.val-(fun _ : E 1 => lineValue C.Kone alpha)) =
      directional (linePoint 1) C.Kone.val
  rw [directional_sub _
    ((totalDegree_contDiff C.Kone.property).differentiable (by simp))
    (differentiable_const (lineValue C.Kone alpha)), directional_const, sub_zero]

/-- The characteristic evaluation argument remains in the same fixed
positive interval on every point of the full integration interval. -/
theorem characteristic_argument_mem (ha : 0 ≤ alpha)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : alpha*(1-r) ∈ Icc (0 : ℝ) alpha := by
  constructor
  · exact mul_nonneg ha (sub_nonneg.mpr hr.2)
  · nlinarith [mul_nonneg ha hr.1]

/-- The ordinary Mathlib real-power integral, specialized only to this
positive characteristic rate. This includes the endpoint r=0. -/
theorem characteristic_weight_integral (ha' : alpha < 2/3) :
    (∫ r in (0 : ℝ)..1, Real.rpow r (endpointRate alpha)) =
      1/(1+endpointRate alpha) := by
  have hmu := endpointRate_pos ha'
  change (∫ r in (0 : ℝ)..1, r ^ (endpointRate alpha)) = _
  rw [integral_rpow (Or.inl (by linarith : -1 < endpointRate alpha))]
  simp only [Real.one_rpow,
    Real.zero_rpow (ne_of_gt (by linarith : 0 < endpointRate alpha+1)), sub_zero]
  rw [add_comm (endpointRate alpha) 1]

/-- Quantitative mixed-column margin from the endpoint derivative bound.
The derivative may change sign outside [0,alpha]; only the actual
characteristic image of the full integration interval is used. -/
theorem mixedFunctional_signed_lower (hk : 0 < k) (ha : 0 < alpha)
    (ha' : alpha < 2/3) (C : EndpointCalibration k)
    (hsign : ∀ t ∈ Icc (0 : ℝ) alpha,
      endpointDimension k/2 ≤ endpointSign k*lineValue (lineDerivative C.Kone) t) :
    (5/3 : ℝ)*alpha/(2*endpointRate alpha*(1+endpointRate alpha)) ≤
      endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val := by
  have hD := endpointDimension_pos hk
  have hmu := endpointRate_pos ha'
  have hw : Continuous (fun r : ℝ => Real.rpow r (endpointRate alpha)) :=
    Real.continuous_rpow_const hmu.le
  have harg : Continuous (fun r : ℝ => alpha*(1-r)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hd : Continuous (fun r : ℝ =>
      endpointSign k*lineValue (lineDerivative C.Kone) (alpha*(1-r))) :=
    continuous_const.mul ((lineValue_continuous (lineDerivative C.Kone)).comp harg)
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (0 : ℝ) ≤ 1)
    ((hw.mul continuous_const).intervalIntegrable 0 1)
    ((hw.mul hd).intervalIntegrable 0 1)
    (fun r hr => mul_le_mul_of_nonneg_left
      (hsign _ (characteristic_argument_mem ha.le hr)) (Real.rpow_nonneg hr.1 _))
  have hweighted : endpointDimension k/2/(1+endpointRate alpha) ≤
      ∫ r in (0 : ℝ)..1, Real.rpow r (endpointRate alpha)*
        (endpointSign k*lineValue (lineDerivative C.Kone) (alpha*(1-r))) := by
    calc
      endpointDimension k/2/(1+endpointRate alpha) =
          (∫ r in (0 : ℝ)..1, Real.rpow r (endpointRate alpha)) *
            (endpointDimension k/2) := by
        rw [characteristic_weight_integral ha']
        ring
      _ = ∫ r in (0 : ℝ)..1,
          Real.rpow r (endpointRate alpha)*(endpointDimension k/2) :=
        (intervalIntegral.integral_mul_const _ _).symm
      _ ≤ _ := hmono
  have hrewrite : endpointSign k*
      mixedFunctional alpha (characteristicSource C alpha).val =
      ((5/3 : ℝ)*alpha/(endpointDimension k*endpointRate alpha))*
        ∫ r in (0 : ℝ)..1, Real.rpow r (endpointRate alpha)*
          (endpointSign k*lineValue (lineDerivative C.Kone) (alpha*(1-r))) := by
    unfold mixedFunctional
    rw [characteristicSource_derivative]
    have hfun : (fun r : ℝ => Real.rpow r (endpointRate alpha)*
        (endpointSign k*lineValue (lineDerivative C.Kone) (alpha*(1-r)))) =
        (fun r : ℝ => endpointSign k*(Real.rpow r (endpointRate alpha)*
          lineValue (lineDerivative C.Kone) (alpha*(1-r)))) := by
      funext r
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring
  rw [hrewrite]
  calc
    (5/3 : ℝ)*alpha/(2*endpointRate alpha*(1+endpointRate alpha)) =
        ((5/3 : ℝ)*alpha/(endpointDimension k*endpointRate alpha))*
          (endpointDimension k/2/(1+endpointRate alpha)) := by
      field_simp [ne_of_gt hD, ne_of_gt hmu,
        ne_of_gt (by linarith : 0 < 1+endpointRate alpha)] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (by positivity)

/-- The calibrated center may be chosen below ANY already frozen positive
geometric upper bound. This cofinal form reconciles the endpoint column
with the recovered embedding without demanding a degree-uniform center.
The parameter order is still center, u, eta, zeta, epsilon. -/
theorem positive_center_below_with_margin (k : ℕ) (hk : 0 < k)
    (C : EndpointCalibration k) (bound : ℝ) (hbound : 0 < bound) :
    ∃ alpha : ℝ, 0 < alpha ∧ alpha < bound ∧ alpha < 1/3 ∧
      (∀ t ∈ Icc (0 : ℝ) alpha,
        endpointDimension k/2 ≤ endpointSign k*lineValue (lineDerivative C.Kone) t) ∧
      (5/3 : ℝ)*alpha/(2*endpointRate alpha*(1+endpointRate alpha)) ≤
        endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val := by
  have hD := endpointDimension_pos hk
  have hvalue : endpointSign k*lineValue (lineDerivative C.Kone) 0 =
      endpointDimension k := C.sign_derivative
  have hc : Continuous (fun t : ℝ =>
      endpointSign k*lineValue (lineDerivative C.Kone) t) :=
    continuous_const.mul (lineValue_continuous (lineDerivative C.Kone))
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ),
      endpointDimension k/2 < endpointSign k*lineValue (lineDerivative C.Kone) t :=
    hc.continuousAt.tendsto.eventually (Ioi_mem_nhds (by rw [hvalue]; linarith))
  obtain ⟨radius, hradius, hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let alpha : ℝ := min (radius/2) (min (1/4) (bound/2))
  have ha : 0 < alpha :=
    lt_min (half_pos hradius) (lt_min (by norm_num) (half_pos hbound))
  have halpha : alpha ≤ radius/2 := min_le_left _ _
  have haquarter : alpha ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have habound : alpha ≤ bound/2 := (min_le_right _ _).trans (min_le_right _ _)
  have habound' : alpha < bound := by linarith
  have hasmall : alpha < 1/3 := by linarith
  have hsign : ∀ t ∈ Icc (0 : ℝ) alpha,
      endpointDimension k/2 ≤ endpointSign k*lineValue (lineDerivative C.Kone) t := by
    intro t ht
    apply le_of_lt
    apply hnear
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  exact ⟨alpha, ha, habound', hasmall, hsign,
    mixedFunctional_signed_lower hk ha (by linarith) C hsign⟩

/-- Original margin interface, retained with its exact type. -/
theorem positive_center_with_margin (k : ℕ) (hk : 0 < k) (C : EndpointCalibration k) :
    ∃ alpha : ℝ, 0 < alpha ∧ alpha < 1/3 ∧
      (∀ t ∈ Icc (0 : ℝ) alpha,
        endpointDimension k/2 ≤ endpointSign k*lineValue (lineDerivative C.Kone) t) ∧
      (5/3 : ℝ)*alpha/(2*endpointRate alpha*(1+endpointRate alpha)) ≤
        endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val := by
  obtain ⟨alpha, ha, _, ha', hsign, hmargin⟩ :=
    positive_center_below_with_margin k hk C 1 (by norm_num)
  exact ⟨alpha, ha, ha', hsign, hmargin⟩

/-- Positive spectral column inside a prescribed cofinal geometric window.
The finite-dimensional physical geometry has not been assumed here. -/
theorem positive_center_below (k : ℕ) (hk : 0 < k) (C : EndpointCalibration k)
    (bound : ℝ) (hbound : 0 < bound) :
    ∃ alpha : ℝ, 0 < alpha ∧ alpha < bound ∧ alpha < 2/3 ∧
      0 < endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val := by
  obtain ⟨alpha, ha, habound, ha', hsign, hmargin⟩ :=
    positive_center_below_with_margin k hk C bound hbound
  have hmu := endpointRate_pos (show alpha < 2/3 by linarith)
  have hpos : 0 < (5/3 : ℝ)*alpha/
      (2*endpointRate alpha*(1+endpointRate alpha)) := by positivity
  exact ⟨alpha, ha, habound, by linarith, hpos.trans_le hmargin⟩

/-- The original all-degree center theorem, now a consequence of the
quantitative margin. No cap-limit or receiver existence is used. -/
theorem positive_center_exists (k : ℕ) (hk : 0 < k) (C : EndpointCalibration k) :
    ∃ alpha : ℝ, 0 < alpha ∧ alpha < 2/3 ∧
      0 < endpointSign k*mixedFunctional alpha (characteristicSource C alpha).val := by
  obtain ⟨alpha, ha, ha', hsign, hmargin⟩ := positive_center_with_margin k hk C
  have hmu := endpointRate_pos (show alpha < 2/3 by linarith)
  have hpos : 0 < (5/3 : ℝ)*alpha/
      (2*endpointRate alpha*(1+endpointRate alpha)) := by positivity
  exact ⟨alpha, ha, by linarith, hpos.trans_le hmargin⟩

end RitzPk.Completion.Planar
