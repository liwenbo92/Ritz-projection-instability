import RitzPk.Completion.Planar.ReceiverCharacteristicEnergy
import RitzPk.Completion.Planar.ReceiverJointSequence

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

def receiverCharacteristicConstant (hk : 0 < k) (alpha u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1/8 then
    (PhysicalModel.sourceReceiver_characteristic_full_error_window hk alpha h.1 h.2).choose
  else 1

def receiverCharacteristicRadius (hk : 0 < k) (alpha u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1/8 then
    (PhysicalModel.sourceReceiver_characteristic_full_error_window hk alpha h.1 h.2).choose_spec.2.choose
  else 1

theorem receiverCharacteristicConstant_ge_one (hk : 0 < k) (alpha u : ℝ) :
    1 ≤ receiverCharacteristicConstant hk alpha u := by
  unfold receiverCharacteristicConstant
  split_ifs with h
  · exact (PhysicalModel.sourceReceiver_characteristic_full_error_window hk alpha h.1 h.2).choose_spec.1
  · exact le_rfl

theorem receiverCharacteristicRadius_pos (hk : 0 < k) (alpha u : ℝ) :
    0 < receiverCharacteristicRadius hk alpha u := by
  unfold receiverCharacteristicRadius
  split_ifs with h
  · exact (PhysicalModel.sourceReceiver_characteristic_full_error_window hk alpha h.1 h.2).choose_spec.2.choose_spec.1
  · exact zero_lt_one

theorem receiverCharacteristicWindow_spec (hk : 0 < k) (alpha : ℝ)
    (p : Parameters) (R : PhysicalModel alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (heta : p.eta < receiverCharacteristicRadius hk alpha p.u)
    (hratio : p.zeta/p.eta < receiverCharacteristicRadius hk alpha p.u) :
    coefficientSq (receiverCharacteristicAnchored k alpha p
      (R.receiverCharacteristicSourceError hk hsg)) ≤
      2*receiverCharacteristicConstant hk alpha p.u*p.eta*
        matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
          (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  have hu := R.positive.u_pos
  have hu' := R.positive.u_lt
  unfold receiverCharacteristicRadius at heta hratio
  unfold receiverCharacteristicConstant
  rw [dif_pos ⟨hu,hu'⟩] at heta hratio ⊢
  have hh := (PhysicalModel.sourceReceiver_characteristic_full_error_window hk alpha hu hu').choose_spec.2.choose_spec.2 p rfl R hsg heta hratio
  exact (le_add_of_nonneg_left (coefficientSq_nonneg _)).trans hh

theorem receiverCharacteristicRawWindow_spec (hk : 0 < k) (alpha : ℝ)
    (p : Parameters) (R : PhysicalModel alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (heta : p.eta < receiverCharacteristicRadius hk alpha p.u)
    (hratio : p.zeta/p.eta < receiverCharacteristicRadius hk alpha p.u) :
    coefficientSq (receiverCharacteristicInner k p
      (R.receiverCharacteristicSourceError hk hsg)) ≤
      2*receiverCharacteristicConstant hk alpha p.u*p.eta*
        matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
          (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  have hu := R.positive.u_pos
  have hu' := R.positive.u_lt
  unfold receiverCharacteristicRadius at heta hratio
  unfold receiverCharacteristicConstant
  rw [dif_pos ⟨hu,hu'⟩] at heta hratio ⊢
  have hh := (PhysicalModel.sourceReceiver_characteristic_full_error_window hk alpha hu hu').choose_spec.2.choose_spec.2 p rfl R hsg heta hratio
  exact (le_add_of_nonneg_right (coefficientSq_nonneg _)).trans hh

/-- All later error constants are paid as actual earlier-parameter
functions. The possibly unbounded fixed-u constant appears explicitly. -/
def sourceReceiverCharacteristicTolerances (hk : 0 < k) (alpha : ℝ) :
    OrderedPhysicalTolerances where
  uTol := fun _ => 1/8
  uTol_pos := fun _ => by norm_num
  etaTol := fun _ u => min (receiverBareEnergyRadius hk alpha u)
    (min (receiverCharacteristicRadius hk alpha u)
      (u^2/(2*receiverCharacteristicConstant hk alpha u)))
  etaTol_pos := by
    intro j u hu
    apply lt_min (receiverBareEnergyRadius_pos hk alpha u)
    apply lt_min (receiverCharacteristicRadius_pos hk alpha u)
    have hC : 0 < receiverCharacteristicConstant hk alpha u :=
      lt_of_lt_of_le zero_lt_one (receiverCharacteristicConstant_ge_one hk alpha u)
    exact div_pos (sq_pos_of_pos hu) (mul_pos (by norm_num) hC)
  zetaTol := fun _ u eta => eta*min (receiverBareEnergyRadius hk alpha u)
    (receiverCharacteristicRadius hk alpha u)
  zetaTol_pos := by
    intro j u eta hu heta
    exact mul_pos heta (lt_min (receiverBareEnergyRadius_pos hk alpha u)
      (receiverCharacteristicRadius_pos hk alpha u))
  epsilonTol := fun _ u _ _ => Real.sqrt u
  epsilonTol_pos := fun _ u _ _ hu _ _ => Real.sqrt_pos.2 hu

/-- Same actual tuples, models, sign witnesses, final-width witnesses and
source indices. Only the stronger tolerance is forgotten. -/
def OrderedPhysicalWitness.characteristicEnergyWitness (hk : 0 < k)
    {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) Q) :
    OrderedPhysicalWitness (sourceReceiverPhysicalTolerances hk alpha) Q where
  sourceIndex := W.sourceIndex
  sourceIndex_strict := W.sourceIndex_strict
  fullSigns := W.fullSigns
  epsilon_quarter := W.epsilon_quarter
  bounds := by
    intro j
    have h := W.bounds j
    refine ⟨h.u_tol,?_,?_,h.epsilon_tol,h.u_scale,h.eta_ratio_scale,h.zeta_scale,h.epsilon_scale⟩
    · exact h.eta_tol.trans_le (min_le_left _ _)
    · exact h.zeta_tol.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _)
        (Q.model j).positive.eta_pos.le)

theorem OrderedPhysicalWitness.characteristic_window_bounds (hk : 0 < k)
    {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) Q)
    (j : ℕ) :
    (Q.parameters j).eta < receiverCharacteristicRadius hk alpha (Q.parameters j).u ∧
    (Q.parameters j).zeta/(Q.parameters j).eta <
      receiverCharacteristicRadius hk alpha (Q.parameters j).u ∧
    2*receiverCharacteristicConstant hk alpha (Q.parameters j).u*(Q.parameters j).eta ≤
      (Q.parameters j).u^2 := by
  have h := W.bounds j
  have heta := h.eta_tol.trans_le (min_le_right _ _)
  have hratio : (Q.parameters j).zeta < (Q.parameters j).eta*
      receiverCharacteristicRadius hk alpha (Q.parameters j).u :=
    h.zeta_tol.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (Q.model j).positive.eta_pos.le)
  have hC : 0 < receiverCharacteristicConstant hk alpha (Q.parameters j).u :=
    lt_of_lt_of_le zero_lt_one (receiverCharacteristicConstant_ge_one hk alpha (Q.parameters j).u)
  refine ⟨heta.trans_le (min_le_left _ _),?_,?_⟩
  · apply (div_lt_iff₀ (Q.model j).positive.eta_pos).mpr
    simpa only [mul_comm] using hratio
  · have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hC)).mp
      (heta.trans_le (min_le_right _ _))
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hh.le

/-- Complete coefficient convergence follows from a vanishing complete
coefficient square. No polynomial endpoint criterion is used. -/
theorem coefficient_tendsto_zero_of_coefficientSq (q : ℕ → totalDegreeSpace 1 k)
    (hq : Tendsto (fun j => coefficientSq (q j)) atTop (𝓝 0)) (a : Exponent 1 k) :
    Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (q j) a) atTop (𝓝 0) := by
  have hs : Tendsto (fun j => Real.sqrt (coefficientSq (q j))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using! (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hq
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero] using hs.neg) hs
    (fun j => (abs_le.mp (coefficient_abs_le_sqrt (q j) a)).1)
    (fun j => (abs_le.mp (coefficient_abs_le_sqrt (q j) a)).2)

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

/-- The fixed-u constant has been paid before eta. The resulting
all-index estimate has a single actual receiver-energy constant and
vanishes with u even if the fixed-u coercivity constants diverge. -/
theorem sourceReceiver_characteristic_error_sq_bound
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E) (j : ℕ) :
    coefficientSq (receiverCharacteristicAnchored k alpha (L.sequence.parameters j)
      ((L.sequence.model j).receiverCharacteristicSourceError hk (W.fullSigns j))) ≤
      E*(L.sequence.parameters j).u := by
  obtain ⟨heta,hratio,hpay⟩ := W.characteristic_window_bounds hk j
  have herr := receiverCharacteristicWindow_spec hk alpha (L.sequence.parameters j)
    (L.sequence.model j) (W.fullSigns j) heta hratio
  have hnon := matchedEnergy_self_nonneg
    ((L.sequence.model j).receiverRestriction k
      ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
  calc
    _ ≤ _ := herr
    _ ≤ (L.sequence.parameters j).u^2*matchedEnergy
        ((L.sequence.model j).receiverRestriction k
          ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
        ((L.sequence.model j).receiverRestriction k
          ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) :=
      mul_le_mul_of_nonneg_right hpay hnon
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (henergy j) (L.sequence.model j).positive.u_pos.le
      nlinarith

theorem sourceReceiver_characteristic_error_sq_zero
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E) :
    Tendsto (fun j => coefficientSq (receiverCharacteristicAnchored k alpha
      (L.sequence.parameters j)
      ((L.sequence.model j).receiverCharacteristicSourceError hk (W.fullSigns j)))) atTop (𝓝 0) := by
  apply squeeze_zero (fun j => coefficientSq_nonneg _)
    (L.sourceReceiver_characteristic_error_sq_bound W E henergy)
  simpa only [mul_zero] using L.sequence.u_zero.const_mul E

/-- Actual complete F convergence on the same receiver family. The
explicit affine phi target tends to zero and the full error polynomial
has just been controlled by the genuine derivative energy. -/
theorem sourceReceiver_characteristic_coefficients_zero
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E)
    (a : Exponent 1 k) :
    Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
      ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)).1.val a) atTop (𝓝 0) := by
  let error := fun j => receiverCharacteristicAnchored k alpha (L.sequence.parameters j)
    ((L.sequence.model j).receiverCharacteristicSourceError hk (W.fullSigns j))
  have he := coefficient_tendsto_zero_of_coefficientSq error
    (L.sourceReceiver_characteristic_error_sq_zero W E henergy) a
  have hs : Tendsto (fun j =>
      (L.sequence.parameters j).eta*(1-(L.sequence.parameters j).zeta)*
      (1-2*(L.sequence.parameters j).eta)*(L.sequence.parameters j).u/
        (2+(L.sequence.parameters j).eta)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have hh := (((L.sequence.eta_zero.mul (h1.sub W.zeta_zero)).mul
      (h1.sub (L.sequence.eta_zero.const_mul 2))).mul L.sequence.u_zero).div
      (h2.add L.sequence.eta_zero) (by norm_num : (2 : ℝ)+0 ≠ 0)
    simpa only [mul_zero,zero_mul,zero_div] using! hh
  have hdecomp (j : ℕ) : (polynomialEvalEquiv 1 k).symm
      ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j)).1.val a=
      (polynomialEvalEquiv 1 k).symm (error j) a+
      ((L.sequence.parameters j).eta*(1-(L.sequence.parameters j).zeta)*
        (1-2*(L.sequence.parameters j).eta)*(L.sequence.parameters j).u/
          (2+(L.sequence.parameters j).eta))*
        (polynomialEvalEquiv 1 k).symm (lineEndpointAffine hk alpha (alpha-1)) a := by
    rw [(L.sequence.model j).sourceReceiver_characteristic_decomposition hk (W.fullSigns j)]
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,error]
  simp_rw [hdecomp]
  simpa only [zero_mul,zero_add] using he.add (hs.mul_const
    ((polynomialEvalEquiv 1 k).symm (lineEndpointAffine hk alpha (alpha-1)) a))

theorem sourceReceiver_characteristic_raw_error_sq_bound
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E) (j : ℕ) :
    coefficientSq (receiverCharacteristicInner k (L.sequence.parameters j)
      ((L.sequence.model j).receiverCharacteristicSourceError hk (W.fullSigns j))) ≤
      E*(L.sequence.parameters j).u := by
  obtain ⟨heta,hratio,hpay⟩ := W.characteristic_window_bounds hk j
  have herr := receiverCharacteristicRawWindow_spec hk alpha (L.sequence.parameters j)
    (L.sequence.model j) (W.fullSigns j) heta hratio
  have hnon := matchedEnergy_self_nonneg
    ((L.sequence.model j).receiverRestriction k
      ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
  have hh := mul_le_mul_of_nonneg_right hpay hnon
  have he := mul_le_mul_of_nonneg_left (henergy j) (L.sequence.model j).positive.u_pos.le
  exact herr.trans (hh.trans (by nlinarith))

/-- The one common raw physical anchor tends to zero. This is stronger
than vanishing of anchored F, and is used when forming the contact
observation with exactly the original anchor subtraction. -/
theorem sourceReceiver_innerAnchor_zero
    (W : OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E) :
    Tendsto (fun j => receiverInnerAnchor k alpha (L.sequence.parameters j)
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))) atTop (𝓝 0) := by
  let q := fun j => receiverCharacteristicInner k (L.sequence.parameters j)
    ((L.sequence.model j).receiverCharacteristicSourceError hk (W.fullSigns j))
  have hsq : Tendsto (fun j => coefficientSq (q j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => coefficientSq_nonneg _)
      (L.sourceReceiver_characteristic_raw_error_sq_bound W E henergy)
    simpa only [mul_zero] using L.sequence.u_zero.const_mul E
  have hval : Tendsto (fun j => lineValue (q j) alpha) atTop (𝓝 0) := by
    let c := fun j => (polynomialEvalEquiv 1 k).symm (q j)
    have hc : Tendsto c atTop (𝓝 (0 : Exponent 1 k → ℝ)) :=
      tendsto_pi_nhds.mpr (fun a => coefficient_tendsto_zero_of_coefficientSq q hsq a)
    let ℓ := (lineEval k alpha).comp (polynomialEvalEquiv 1 k).toLinearMap
    have hh := (ℓ.continuous_of_finiteDimensional.tendsto 0).comp hc
    rw [map_zero] at hh
    simpa only [ℓ,c,Function.comp_def,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using! hh
  let Y := fun j => (receiverCharacteristicLine (L.sequence.parameters j) 5 6 (linePoint alpha)) 1
  have hY : Tendsto Y atTop (𝓝 (1/3 : ℝ)) := by
    have hr := L.sequence.receiverChild_coordinate_tendsto W 1 1
    have hv := L.sequence.receiverChild_coordinate_tendsto W 2 1
    have hh := (hr.const_mul (1-alpha)).add (hv.const_mul alpha)
    convert hh using 1
    · funext j
      let p := L.sequence.parameters j
      change AffineMap.lineMap (receiverCharacteristicVertex p 5)
        (receiverCharacteristicVertex p 6) alpha 1 = _
      rw [AffineMap.lineMap_apply_module]
      rfl
    · apply congrArg (𝓝 : ℝ → Filter ℝ)
      change 1/3 = (1-alpha)*(s 0+0)+alpha*s 0
      unfold s
      ring
  have hdatum : Tendsto (fun j =>
      receiverLeftTrialValue (L.sequence.parameters j).eta (Y j)-
        (L.sequence.parameters j).eta*alpha) atTop (𝓝 0) := by
    have h2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have hh := (L.sequence.eta_zero.mul ((hY.add_const 1).add L.sequence.eta_zero)).div
      (h2.add L.sequence.eta_zero) (by norm_num : (2 : ℝ)+0 ≠ 0)
    simpa only [receiverLeftTrialValue,zero_mul,zero_div,sub_zero] using!
      hh.sub (L.sequence.eta_zero.mul_const alpha)
  have hid (j : ℕ) : receiverInnerAnchor k alpha (L.sequence.parameters j)
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))=
      lineValue (q j) alpha+
        (receiverLeftTrialValue (L.sequence.parameters j).eta (Y j)-
          (L.sequence.parameters j).eta*alpha) := by
    have hh : q j=
        receiverInnerRawTrace k alpha (L.sequence.parameters j)
          ((L.sequence.model j).receiverRestriction k
            ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) 0-
        receiverCharacteristicInner k (L.sequence.parameters j)
          (fun _ => receiverCharacteristicDatum hk alpha (L.sequence.parameters j)) := by
      dsimp only [q,PhysicalModel.receiverCharacteristicSourceError]
      rw [map_sub,receiverCharacteristicInner_pullback (L.sequence.model j).positive.eta_pos.ne']
    have he := congrArg (fun f : totalDegreeSpace 1 k => lineValue f alpha) hh
    rw [lineValue_sub] at he
    have hd : lineValue (receiverCharacteristicInner k (L.sequence.parameters j)
        (fun _ => receiverCharacteristicDatum hk alpha (L.sequence.parameters j))) alpha=
        receiverLeftTrialValue (L.sequence.parameters j).eta (Y j)-
          (L.sequence.parameters j).eta*alpha :=
      receiverCharacteristicDatum_value hk _
    rw [hd] at he
    change lineValue (receiverInnerRawTrace k alpha (L.sequence.parameters j)
      ((L.sequence.model j).receiverRestriction k
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) 0) alpha=_
    linarith only [he]
  simp_rw [hid]
  simpa only [zero_add] using hval.add hdatum

end PhysicalLimit

end RitzPk.Completion.Planar
