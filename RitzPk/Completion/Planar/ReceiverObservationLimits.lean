import RitzPk.Completion.Planar.ReceiverAugmentedCoercivity
import RitzPk.Completion.Planar.ReceiverRestriction

/-!
# Whole physical receiver observations and complete moving-state control

The characteristic and contact observations are identified with the
actual receiver's complete anchored F and V edge polynomials. The short
normalization leaves both unchanged. Coefficient convergence of these
two observations gives the stated q(0) limit and a uniform bound of
every original state coordinate by positive augmented cap coercivity.

The energy and whole-edge convergence hypotheses below are explicit
inputs for the still-open singular receiver construction. They are not
asserted to follow from fixed-positive-geometry estimates.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def lineCoefficientGenerator (k : ℕ) (a : Exponent 1 k) : totalDegreeSpace 1 k :=
  (polynomialEvalEquiv 1 k) (Pi.single a 1)

theorem lineCoefficient_reconstruct (q : totalDegreeSpace 1 k) :
    (∑ a : Exponent 1 k, (polynomialEvalEquiv 1 k).symm q a •
      lineCoefficientGenerator k a)=q := by
  have hcoord : (∑ a : Exponent 1 k,
      (polynomialEvalEquiv 1 k).symm q a • (Pi.single a 1 : Exponent 1 k → ℝ))=
      (polynomialEvalEquiv 1 k).symm q := by
    funext a
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  calc
    _ = (polynomialEvalEquiv 1 k) (∑ a : Exponent 1 k,
        (polynomialEvalEquiv 1 k).symm q a • (Pi.single a 1 : Exponent 1 k → ℝ)) := by
      simp only [map_sum,map_smul,lineCoefficientGenerator]
    _ = _ := by rw [hcoord,LinearEquiv.apply_symm_apply]

theorem lineValue_tendsto_of_coefficients (q : ℕ → totalDegreeSpace 1 k)
    (r : totalDegreeSpace 1 k)
    (h : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (q j) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm r a))) (t : ℝ) :
    Tendsto (fun j => lineValue (q j) t) atTop (𝓝 (lineValue r t)) := by
  let ℓ := (lineEval k t).comp (polynomialEvalEquiv 1 k).toLinearMap
  have hc : Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (q j))
      atTop (𝓝 ((polynomialEvalEquiv 1 k).symm r)) := tendsto_pi_nhds.mpr h
  have hh := (ℓ.continuous_of_finiteDimensional.tendsto _).comp hc
  simpa only [ℓ,Function.comp_def,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using! hh

theorem coefficientSq_tendsto_of_coefficients (q : ℕ → totalDegreeSpace 1 k)
    (r : totalDegreeSpace 1 k)
    (h : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (q j) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm r a))) :
    Tendsto (fun j => coefficientSq (q j)) atTop (𝓝 (coefficientSq r)) := by
  exact tendsto_finsetSum Finset.univ (fun a _ => (h a).pow 2)

theorem receiverObservation_shortScale (u : ℝ) (x : PlanarState k alpha) :
    (shortScale u x).1=x.1 ∧
      receiverContactPolynomial k alpha (shortScale u x)=receiverContactPolynomial k alpha x :=
  ⟨rfl,rfl⟩

theorem receiverInnerState_characteristic (hk : 0 < k)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    (receiverInnerState hk hsg U).1.val=receiverInnerAnchoredEdge k alpha p 0 U := rfl

theorem receiverInnerState_contact (hk : 0 < k)
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) :
    receiverContactPolynomial k alpha (receiverInnerState hk hsg U)=
      receiverInnerAnchoredEdge k alpha p 2 U := by
  change ((receiverInnerFullTrace hsg U).U-
      lineConstant k (lineValue (receiverInnerFullTrace hsg U).F 0))+
      lineConstant k (lineValue (receiverInnerFullTrace hsg U).F 0)-
      ((receiverInnerFullTrace hsg U).U-(receiverInnerFullTrace hsg U).V)=_
  change _=(receiverInnerFullTrace hsg U).V
  abel

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

theorem normalizedReceiverTrace_characteristic
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) :
    (R.normalizedReceiverTrace hk U).1.val=
      receiverInnerAnchoredEdge k alpha p 0 (R.receiverRestriction k U) := by
  have h := R.receiverRestriction_innerState hk hsg U
  change ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 1) U)).1.val=_
  rw [← h,receiverInnerState_characteristic]

theorem normalizedReceiverTrace_contact
    (hsg : RitzPk.PlanarGeometry.FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) :
    receiverContactPolynomial k alpha (R.normalizedReceiverTrace hk U)=
      receiverInnerAnchoredEdge k alpha p 2 (R.receiverRestriction k U) := by
  have h := R.receiverRestriction_innerState hk hsg U
  change receiverContactPolynomial k alpha (shortScale p.u
    ((physicalCoordinates R hk).equiv ((R.response k hk).child (R.childIndex 1) U)))=_
  rw [(receiverObservation_shortScale p.u _).2,← h,receiverInnerState_contact]

end PhysicalModel

def receiverLimitContact (hk : 0 < k) : totalDegreeSpace 1 k :=
  lineEndpointAffine hk (-(1/3:ℝ)) 0

/-- The observed V endpoint is F(0)-q(0), because c retains its true
anchor c(0)=0. No limit of the complete c or H block is required. -/
theorem receiver_q_zero_of_observations (hk : 0 < k)
    (z : ℕ → PlanarState k alpha)
    (hF : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (z j).1.val a) atTop (𝓝 0))
    (hV : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (receiverContactPolynomial k alpha (z j)) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a))) :
    Tendsto (fun j => lineValue (z j).2.1.val 0) atTop (𝓝 (1/3:ℝ)) := by
  have hF0 : Tendsto (fun j => lineValue (z j).1.val 0) atTop (𝓝 0) := by
    simpa only [lineValue_zero] using lineValue_tendsto_of_coefficients
      (fun j => (z j).1.val) 0 (by simpa only [map_zero,Pi.zero_apply] using hF) 0
  have hV0 : Tendsto (fun j => lineValue (receiverContactPolynomial k alpha (z j)) 0)
      atTop (𝓝 (-(1/3:ℝ))) := by
    simpa only [receiverLimitContact,lineEndpointAffine_zero] using
      lineValue_tendsto_of_coefficients _ _ hV 0
  have he (j : ℕ) : lineValue (z j).1.val 0-
      lineValue (receiverContactPolynomial k alpha (z j)) 0=lineValue (z j).2.1.val 0 := by
    change lineValue (z j).1.val 0-
      (lineValue (z j).2.2.1.val 0+lineValue (z j).1.val 0-lineValue (z j).2.1.val 0)=_
    rw [show lineValue (z j).2.2.1.val 0 = 0 from (z j).2.2.1.property]
    ring
  simpa only [he,zero_sub,neg_neg] using hF0.sub hV0

theorem receiverObservationSq_tendsto (hk : 0 < k) (z : ℕ → PlanarState k alpha)
    (hF : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (z j).1.val a) atTop (𝓝 0))
    (hV : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (receiverContactPolynomial k alpha (z j)) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a))) :
    Tendsto (fun j => receiverObservationSq (z j)) atTop
      (𝓝 (coefficientSq (receiverLimitContact hk))) := by
  have hF' := coefficientSq_tendsto_of_coefficients (fun j => (z j).1.val) 0
    (by simpa only [map_zero,Pi.zero_apply] using hF)
  have hV' := coefficientSq_tendsto_of_coefficients
    (fun j => receiverContactPolynomial k alpha (z j)) (receiverLimitContact hk) hV
  simpa only [receiverObservationSq,coefficientSq_zero,zero_add] using hF'.add hV'

/-- The all-index bound includes the actual finite prefix and requires
no quantitative rate of convergence for the observations. -/
theorem receiverObservationSq_bound (hk : 0 < k) (z : ℕ → PlanarState k alpha)
    (hF : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (z j).1.val a) atTop (𝓝 0))
    (hV : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (receiverContactPolynomial k alpha (z j)) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a))) :
    ∃ O : ℝ, 0 < O ∧ ∀ j, receiverObservationSq (z j) ≤ O := by
  let b := coefficientSq (receiverLimitContact hk)
  have hevent : ∀ᶠ j in atTop, receiverObservationSq (z j) < b+1 :=
    (receiverObservationSq_tendsto hk z hF hV).eventually (gt_mem_nhds (by dsimp [b]; linarith))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hevent
  let O : ℝ := b+1+∑ j ∈ Finset.range N, receiverObservationSq (z j)
  have hb : 0 ≤ b := coefficientSq_nonneg _
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, receiverObservationSq (z j) :=
    Finset.sum_nonneg (fun j _ => receiverObservationSq_nonnegative _)
  refine ⟨O,by dsimp [O]; linarith,?_⟩
  intro j
  by_cases hj : N ≤ j
  · have h := hN j hj
    dsimp [O]
    linarith
  · have h := Finset.single_le_sum (fun i _ => receiverObservationSq_nonnegative (z i))
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))
    dsimp [O]
    linarith

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

/-- This bridge concerns the SAME actual receiver fields, cap action
and physical sequence. The two convergence inputs concern the complete
anchored physical edges, rather than endpoint values or proxy fields. -/
theorem receiver_control_of_physical_edges (ha : 0 < alpha) (ha' : alpha < 2/3)
    (hsg : ∀ j, RitzPk.PlanarGeometry.FullSigns alpha (L.sequence.parameters j).u
      (L.sequence.parameters j).eta (L.sequence.parameters j).zeta (L.sequence.parameters j).epsilon)
    (U : ∀ j, (L.sequence.model j).geometry.Gauge (L.sequence.model j).traceGeometry k)
    (E : ℝ)
    (henergy : ∀ j,
      (L.sequence.parameters j).u*matchedEnergy ((L.sequence.model j).receiverRestriction k (U j))
        ((L.sequence.model j).receiverRestriction k (U j))+
      (L.sequence.model j).normalizedCap hk
        ((L.sequence.model j).normalizedReceiverTrace hk (U j))
        ((L.sequence.model j).normalizedReceiverTrace hk (U j)) ≤ E)
    (hF : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
      (receiverInnerAnchoredEdge k alpha (L.sequence.parameters j) 0
        ((L.sequence.model j).receiverRestriction k (U j))) a) atTop (𝓝 0))
    (hV : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
      (receiverInnerAnchoredEdge k alpha (L.sequence.parameters j) 2
        ((L.sequence.model j).receiverRestriction k (U j))) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a))) :
    (∃ B : ℝ, 0 < B ∧ ∀ j, stateSq ((L.sequence.model j).normalizedReceiverTrace hk (U j)) ≤ B) ∧
    Tendsto (fun j => lineValue ((L.sequence.model j).normalizedReceiverTrace hk (U j)).2.1.val 0)
      atTop (𝓝 (1/3:ℝ)) := by
  let z : ℕ → PlanarState k alpha := fun j =>
    (L.sequence.model j).normalizedReceiverTrace hk (U j)
  have hF' : ∀ a, Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (z j).1.val a) atTop (𝓝 0) := by
    have hpoly (j : ℕ) : (z j).1.val=receiverInnerAnchoredEdge k alpha
        (L.sequence.parameters j) 0 ((L.sequence.model j).receiverRestriction k (U j)) :=
      (L.sequence.model j).normalizedReceiverTrace_characteristic hk (hsg j) (U j)
    simpa only [hpoly] using hF
  have hV' : ∀ a, Tendsto (fun j =>
      (polynomialEvalEquiv 1 k).symm (receiverContactPolynomial k alpha (z j)) a) atTop
      (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a)) := by
    have hpoly (j : ℕ) : receiverContactPolynomial k alpha (z j)=receiverInnerAnchoredEdge k alpha
        (L.sequence.parameters j) 2 ((L.sequence.model j).receiverRestriction k (U j)) :=
      (L.sequence.model j).normalizedReceiverTrace_contact hk (hsg j) (U j)
    simpa only [hpoly] using hV
  obtain ⟨O,hO,hObound⟩ := receiverObservationSq_bound hk z hF' hV'
  have hcap (j : ℕ) : (L.sequence.model j).normalizedCap hk (z j) (z j) ≤ E := by
    have hnon := mul_nonneg (L.sequence.model j).positive.u_pos.le
      (matchedEnergy_self_nonneg ((L.sequence.model j).receiverRestriction k (U j)))
    have h := henergy j
    change _+(L.sequence.model j).normalizedCap hk (z j) (z j) ≤ E at h
    linarith
  exact ⟨L.receiver_full_state_bound ha ha' z E O hcap hObound,
    receiver_q_zero_of_observations hk z hF' hV'⟩

end PhysicalLimit
end RitzPk.Completion.Planar
