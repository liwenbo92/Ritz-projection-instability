import RitzPk.Completion.Planar.ReceiverObservationLimits
import RitzPk.Completion.Planar.ReceiverContactEnergy
import RitzPk.Completion.Planar.ReceiverCharacteristicSequence

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

def receiverContactConstant (hk : 0 < k) (alpha u eta : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1/8 ∧ 0 < eta ∧ eta < 1/100 then
    (PhysicalModel.sourceReceiver_contact_error_window hk alpha h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 1

def receiverContactRadius (hk : 0 < k) (alpha u eta : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1/8 ∧ 0 < eta ∧ eta < 1/100 then
    (PhysicalModel.sourceReceiver_contact_error_window hk alpha h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.2.choose
  else 1

theorem receiverContactConstant_ge_one (hk : 0 < k) (alpha u eta : ℝ) :
    1 ≤ receiverContactConstant hk alpha u eta := by
  unfold receiverContactConstant
  split_ifs with h
  · exact (PhysicalModel.sourceReceiver_contact_error_window hk alpha h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.1
  · exact le_rfl

theorem receiverContactRadius_pos (hk : 0 < k) (alpha u eta : ℝ) :
    0 < receiverContactRadius hk alpha u eta := by
  unfold receiverContactRadius
  split_ifs with h
  · exact (PhysicalModel.sourceReceiver_contact_error_window hk alpha h.1 h.2.1 h.2.2.1 h.2.2.2).choose_spec.2.choose_spec.1
  · exact zero_lt_one

theorem receiverContactWindow_spec (hk : 0 < k) (alpha : ℝ)
    (p : Parameters) (R : PhysicalModel alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (hzeta : p.zeta < receiverContactRadius hk alpha p.u p.eta) :
    coefficientSq (receiverTwoCellInner k (receiverContactActualVertex p)
      (R.receiverContactSourceError hk hsg)) ≤
      2*receiverContactConstant hk alpha p.u p.eta*receiverContactWidth p*
        matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
          (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  have hp : 0 < p.u ∧ p.u < 1/8 ∧ 0 < p.eta ∧ p.eta < 1/100 :=
    ⟨R.positive.u_pos,R.positive.u_lt,R.positive.eta_pos,R.positive.eta_lt⟩
  unfold receiverContactRadius at hzeta
  unfold receiverContactConstant
  rw [dif_pos hp] at hzeta ⊢
  exact (PhysicalModel.sourceReceiver_contact_error_window hk alpha hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).choose_spec.2.choose_spec.2 p rfl rfl R hsg hzeta

def sourceReceiverObservationTolerances (hk : 0 < k) (alpha : ℝ) : OrderedPhysicalTolerances where
  uTol := (sourceReceiverCharacteristicTolerances hk alpha).uTol
  uTol_pos := (sourceReceiverCharacteristicTolerances hk alpha).uTol_pos
  etaTol := (sourceReceiverCharacteristicTolerances hk alpha).etaTol
  etaTol_pos := (sourceReceiverCharacteristicTolerances hk alpha).etaTol_pos
  zetaTol := fun j u eta => min
    ((sourceReceiverCharacteristicTolerances hk alpha).zetaTol j u eta)
    (min (receiverContactRadius hk alpha u eta) (u/(2*receiverContactConstant hk alpha u eta)))
  zetaTol_pos := by
    intro j u eta hu heta
    apply lt_min ((sourceReceiverCharacteristicTolerances hk alpha).zetaTol_pos j u eta hu heta)
    apply lt_min (receiverContactRadius_pos hk alpha u eta)
    have hC : 0 < receiverContactConstant hk alpha u eta :=
      lt_of_lt_of_le zero_lt_one (receiverContactConstant_ge_one hk alpha u eta)
    exact div_pos hu (mul_pos (by norm_num) hC)
  epsilonTol := (sourceReceiverCharacteristicTolerances hk alpha).epsilonTol
  epsilonTol_pos := (sourceReceiverCharacteristicTolerances hk alpha).epsilonTol_pos

def OrderedPhysicalWitness.observationCharacteristicWitness (hk : 0 < k)
    {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (sourceReceiverObservationTolerances hk alpha) Q) :
    OrderedPhysicalWitness (sourceReceiverCharacteristicTolerances hk alpha) Q where
  sourceIndex := W.sourceIndex
  sourceIndex_strict := W.sourceIndex_strict
  fullSigns := W.fullSigns
  epsilon_quarter := W.epsilon_quarter
  bounds := by
    intro j
    have h := W.bounds j
    exact ⟨h.u_tol,h.eta_tol,h.zeta_tol.trans_le (min_le_left _ _),h.epsilon_tol,
      h.u_scale,h.eta_ratio_scale,h.zeta_scale,h.epsilon_scale⟩

theorem OrderedPhysicalWitness.contact_window_bounds (hk : 0 < k)
    {Q : PhysicalSequence alpha}
    (W : OrderedPhysicalWitness (sourceReceiverObservationTolerances hk alpha) Q) (j : ℕ) :
    (Q.parameters j).zeta < receiverContactRadius hk alpha (Q.parameters j).u (Q.parameters j).eta ∧
    2*receiverContactConstant hk alpha (Q.parameters j).u (Q.parameters j).eta*
      receiverContactWidth (Q.parameters j) ≤ (Q.parameters j).u^2 := by
  have h := (W.bounds j).zeta_tol.trans_le (min_le_right _ _)
  have hC : 0 < receiverContactConstant hk alpha (Q.parameters j).u (Q.parameters j).eta :=
    lt_of_lt_of_le zero_lt_one (receiverContactConstant_ge_one hk alpha
      (Q.parameters j).u (Q.parameters j).eta)
  have hpay : 2*receiverContactConstant hk alpha (Q.parameters j).u (Q.parameters j).eta*
      (Q.parameters j).zeta ≤ (Q.parameters j).u := by
    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hC)).mp
      (h.trans_le (min_le_right _ _))
    simpa only [mul_comm,mul_assoc,mul_left_comm] using hh.le
  have hD : receiverContactWidth (Q.parameters j) ≤ (Q.parameters j).zeta*(Q.parameters j).u := by
    unfold receiverContactWidth
    have hnon := mul_nonneg (Q.model j).positive.zeta_pos.le (Q.model j).positive.u_pos.le
    have heta := (Q.model j).positive.eta_pos
    nlinarith
  refine ⟨h.trans_le (min_le_left _ _),?_⟩
  have h1 := mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num : (0 : ℝ)≤2) hC.le)
  have h2 := mul_le_mul_of_nonneg_right hpay (Q.model j).positive.u_pos.le
  nlinarith

/-- Endpoint interpolation is a genuine map into the full line space.
It is used for the explicit affine datum only, never for the minimizer. -/
def lineEndpointPairLinear (hk : 0 < k) : (ℝ × ℝ) →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun x := lineEndpointAffine hk x.1 x.2
  map_add' x y := lineEndpointAffine_add hk x.1 x.2 y.1 y.2
  map_smul' c x := lineEndpointAffine_smul hk c x.1 x.2

theorem lineEndpointAffine_coefficient_tendsto (hk : 0 < k)
    (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (i : Exponent 1 k) :
    Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (lineEndpointAffine hk (a j) (b j)) i)
      atTop (𝓝 ((polynomialEvalEquiv 1 k).symm (lineEndpointAffine hk A B) i)) := by
  let row : (ℝ × ℝ) →ₗ[ℝ] ℝ := (trialCoefficientLinear k i).comp (lineEndpointPairLinear hk)
  exact (row.continuous_of_finiteDimensional.tendsto (A,B)).comp (ha.prodMk_nhds hb)

def receiverContactDatumValue (alpha : ℝ) (p : Parameters) (v : Fin 4) : ℝ :=
  (3*(receiverChild p.u p.eta p.zeta v).1-(receiverChild p.u p.eta p.zeta v).2-3)/10-p.eta*alpha

theorem receiverContactDatum_inner (hk : 0 < k) (alpha : ℝ) (p : Parameters) :
    receiverTwoCellInner k (receiverContactActualVertex p) (fun _ => receiverContactDatum hk alpha p)=
      lineEndpointAffine hk (receiverContactDatumValue alpha p 3) (receiverContactDatumValue alpha p 0) := by
  apply lineValue_injective
  funext t
  change (receiverContactDatum hk alpha p).val (receiverContactLine p 7 4 (linePoint t))=_
  rw [receiverContactDatum_value]
  have hline : receiverContactLine p 7 4 (linePoint t) =
      AffineMap.lineMap (receiverContactVertex p 7) (receiverContactVertex p 4) t := rfl
  rw [hline,AffineMap.lineMap_apply_module]
  let y (i : Fin 4) :=
    3*(receiverChild p.u p.eta p.zeta i).1-(receiverChild p.u p.eta p.zeta i).2
  change ((1-t)*y 3+t*y 0-3)/10-p.eta*alpha =
    (y 3-3)/10-p.eta*alpha+((y 0-3)/10-p.eta*alpha-((y 3-3)/10-p.eta*alpha))*t
  ring

theorem PhysicalSequence.receiverContactDatumValue_tendsto (Q : PhysicalSequence alpha)
    {T : OrderedPhysicalTolerances} (W : OrderedPhysicalWitness T Q) (v : Fin 4) :
    Tendsto (fun j => receiverContactDatumValue alpha (Q.parameters j) v) atTop
      (𝓝 ((3*(parent 0 v).1-(parent 0 v).2-3)/10)) := by
  have hx := Q.receiverChild_coordinate_tendsto W v 0
  have hy := Q.receiverChild_coordinate_tendsto W v 1
  have hh := ((((hx.const_mul 3).sub hy).sub_const 3).div_const 10).sub (Q.eta_zero.mul_const alpha)
  simpa only [receiverContactDatumValue,ofPoint,zero_mul,sub_zero] using! hh

namespace PhysicalLimit
variable {hk : 0 < k} (L : PhysicalLimit (alpha := alpha) hk)

theorem sourceReceiver_contact_error_sq_bound
    (W : OrderedPhysicalWitness (sourceReceiverObservationTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E)
    (j : ℕ) :
    coefficientSq (receiverTwoCellInner k (receiverContactActualVertex (L.sequence.parameters j))
      ((L.sequence.model j).receiverContactSourceError hk (W.fullSigns j))) ≤ E*(L.sequence.parameters j).u := by
  obtain ⟨hzeta,hpay⟩ := W.contact_window_bounds hk j
  have herr := receiverContactWindow_spec hk alpha (L.sequence.parameters j) (L.sequence.model j)
    (W.fullSigns j) hzeta
  have hn := matchedEnergy_self_nonneg ((L.sequence.model j).receiverRestriction k
    ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
  have h1 := mul_le_mul_of_nonneg_right hpay hn
  have h2 := mul_le_mul_of_nonneg_left (henergy j) (L.sequence.model j).positive.u_pos.le
  exact herr.trans (h1.trans (by nlinarith))

/-- Complete contact polynomial convergence, after the original common
inner anchor has been subtracted. The datum limit includes the earlier
eta target bias and its zeta correction; neither is silently removed. -/
theorem sourceReceiver_contact_coefficients_limit
    (W : OrderedPhysicalWitness (sourceReceiverObservationTolerances hk alpha) L.sequence)
    (E : ℝ)
    (henergy : ∀ j, (L.sequence.parameters j).u*matchedEnergy
      ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
      ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) ≤ E)
    (a : Exponent 1 k) :
    Tendsto (fun j => (polynomialEvalEquiv 1 k).symm
      (receiverContactPolynomial k alpha ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))) a)
      atTop (𝓝 ((polynomialEvalEquiv 1 k).symm (receiverLimitContact hk) a)) := by
  let error := fun j => receiverTwoCellInner k (receiverContactActualVertex (L.sequence.parameters j))
    ((L.sequence.model j).receiverContactSourceError hk (W.fullSigns j))
  have hsq : Tendsto (fun j => coefficientSq (error j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun j => coefficientSq_nonneg _) (L.sourceReceiver_contact_error_sq_bound W E henergy)
    simpa only [mul_zero] using L.sequence.u_zero.const_mul E
  have he := coefficient_tendsto_zero_of_coefficientSq error hsq a
  have hp : Tendsto (fun j => receiverContactDatumValue alpha (L.sequence.parameters j) 3)
      atTop (𝓝 (-(1/3 : ℝ))) := by
    have h := L.sequence.receiverContactDatumValue_tendsto W 3
    norm_num [parent_coord3,s] at h ⊢
    exact h
  have ha : Tendsto (fun j => receiverContactDatumValue alpha (L.sequence.parameters j) 0)
      atTop (𝓝 (0 : ℝ)) := by
    have h := L.sequence.receiverContactDatumValue_tendsto W 0
    norm_num [parent_coord0,s] at h ⊢
    exact h
  have hd := lineEndpointAffine_coefficient_tendsto hk _ _ (-(1/3 : ℝ)) 0 hp ha a
  let anchor := fun j => receiverInnerAnchor k alpha (L.sequence.parameters j)
    ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))
  have hanchor : Tendsto anchor atTop (𝓝 0) :=
    L.sourceReceiver_innerAnchor_zero (W.observationCharacteristicWitness hk) E henergy
  let row : ℝ →ₗ[ℝ] ℝ := (trialCoefficientLinear k a).comp (lineConstantLinear k)
  have hc : Tendsto (fun j => (polynomialEvalEquiv 1 k).symm (lineConstant k (anchor j)) a)
      atTop (𝓝 0) := by
    have hh := (row.continuous_of_finiteDimensional.tendsto 0).comp hanchor
    rw [map_zero] at hh
    exact hh
  have hid (j : ℕ) : (polynomialEvalEquiv 1 k).symm
      (receiverContactPolynomial k alpha ((L.sequence.model j).sourceReceiverState hk (W.fullSigns j))) a=
      (polynomialEvalEquiv 1 k).symm (error j) a+
        (polynomialEvalEquiv 1 k).symm (lineEndpointAffine hk
          (receiverContactDatumValue alpha (L.sequence.parameters j) 3)
          (receiverContactDatumValue alpha (L.sequence.parameters j) 0)) a-
        (polynomialEvalEquiv 1 k).symm (lineConstant k (anchor j)) a := by
    change (polynomialEvalEquiv 1 k).symm
      (receiverContactPolynomial k alpha ((L.sequence.model j).normalizedReceiverTrace hk
        ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j)))) a=_
    rw [(L.sequence.model j).normalizedReceiverTrace_contact hk (W.fullSigns j)]
    change (polynomialEvalEquiv 1 k).symm
      (receiverInnerRawTrace k alpha (L.sequence.parameters j)
        ((L.sequence.model j).receiverRestriction k ((L.sequence.model j).sourceReceiverField hk (W.fullSigns j))) 2-
        lineConstant k (anchor j)) a=_
    rw [(L.sequence.model j).sourceReceiver_contact_raw_decomposition hk (W.fullSigns j),receiverContactDatum_inner]
    simp only [map_sub,map_add,Pi.sub_apply,Pi.add_apply,error]
  simp_rw [hid]
  simpa only [zero_add,sub_zero,receiverLimitContact] using (he.add hd).sub hc

end PhysicalLimit

end RitzPk.Completion.Planar
