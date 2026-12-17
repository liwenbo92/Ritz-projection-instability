import RitzPk.Completion.Planar.ReceiverContactMaps

/-!
# Full contact coercivity and the actual Delta energy factor

At fixed u and eta both limiting stretched triangles are nondegenerate,
and the whole exterior/common edges have nonzero tangential span. The
same full polynomial kernel theorem used for the characteristic pair
therefore applies. Its constant and zeta-neighborhood are constructed
before zeta or epsilon, and may depend on u and eta.

The exact physical determinant is -a^2*Delta/5. The full horizontal
directional derivative is bounded with the resulting Delta factor in
the actual physical energy. The final theorem produces the concrete
raw whole contact-edge error bound with no supplied estimate premise.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem receiverContact_coercivity_near_zero (hk : 0 < k)
    {u eta : ℝ} (hu : 0 < u) (hu' : u < 1/8) (heta : 0 < eta) (heta' : eta < 1/100) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ zeta in 𝓝 (0 : ℝ), ∀ U : ReceiverCharacteristicPair k,
      coefficientSq (receiverTwoCellInner k (receiverContactExtendedVertex u eta zeta) U) ≤
        C*receiverTwoCellAugmentedAction k (receiverContactExtendedVertex u eta zeta) U U := by
  letI : FiniteDimensional ℝ (totalDegreeSpace 2 k) := totalDegreeSpace_finiteDimensional 2 k
  let v := receiverContactExtendedVertex u eta
  let A := fun zeta => receiverTwoCellAugmentedAction k (v zeta)
  let B := fun zeta => pullAction (trialLineCoefficientAction k) (receiverTwoCellInner k (v zeta))
  have hlim := receiverContact_limit_geometry u eta
  have hdet (i : Fin 2) : receiverTwoCellDet (v 0) i ≠ 0 := by
    have h1 : 0 < 1-2*eta := by linarith
    have h2 : 0 < 1-u := by linarith
    fin_cases i
    · change receiverTwoCellDet (receiverContactExtendedVertex u eta 0) 0 ≠ 0
      rw [hlim.1]
      exact mul_ne_zero (by norm_num) heta.ne'
    · change receiverTwoCellDet (receiverContactExtendedVertex u eta 0) 1 ≠ 0
      rw [hlim.2.1]
      exact mul_ne_zero (mul_ne_zero (by norm_num) h1.ne') h2.ne'
  have houter : v 0 1 1 ≠ v 0 0 1 := by
    intro he
    have hh := hlim.2.2.1
    rw [he,sub_self] at hh
    linarith
  have hjoint : v 0 2 1 ≠ v 0 0 1 := by
    intro he
    have hh := hlim.2.2.2
    rw [he,sub_self] at hh
    linarith
  have hB (U V : ReceiverCharacteristicPair k) :
      Continuous (fun zeta => B zeta U V) :=
    polynomialAction_continuous_of_values hk (trialLineCoefficientAction k) _ _
      (receiverTwoCellEdge_value_continuous v (receiverContactExtendedVertex_continuous u eta) 3 2 (U 1))
      (receiverTwoCellEdge_value_continuous v (receiverContactExtendedVertex_continuous u eta) 3 2 (V 1))
  obtain ⟨C,hC,hbound⟩ := positiveAction_moving_target_domination
    (𝓝 (0 : ℝ)) A B (A 0) (B 0)
    (receiverTwoCellAugmentedAction_symmetric _)
    (receiverTwoCellAugmentedAction_positive _ hdet houter hjoint)
    (fun U V => (receiverTwoCellAugmentedAction_continuous hk v
      (receiverContactExtendedVertex_continuous u eta) U V).tendsto 0)
    (fun U V => (hB U V).tendsto 0)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with zeta hz
  intro U
  simpa only [A,B,v,pullAction_apply,trialLineCoefficientAction_diagonal] using hz U

theorem receiverContactActualDet (hD : receiverContactWidth p ≠ 0) (i : Fin 2) :
    receiverContactWidth p*receiverTwoCellDet (receiverContactActualVertex p) i=
      -10*receiverDet p.u p.eta p.zeta (receiverContactOwner i) := by
  simp only [receiverTwoCellDet,receiverContactActualVertex_face,
    receiverContactVertex,planeCross,receiverStripPoint_x,receiverStripPoint_y,PiLp.sub_apply,receiverDet,orient,det,Prod.fst_sub,Prod.snd_sub]
  field_simp [hD]
  ring

theorem receiverContactActualDet_ne_zero
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (hD : receiverContactWidth p ≠ 0) (i : Fin 2) :
    receiverTwoCellDet (receiverContactActualVertex p) i ≠ 0 := by
  intro hz
  have hd := receiverMaterialCell_det_ne_zero hsg (receiverContactOwner i)
  rw [receiverMaterialCell_det] at hd
  have he := receiverContactActualDet hD i
  rw [hz,mul_zero] at he
  apply hd
  linarith

theorem receiverContactPhysicalMap_continuous : Continuous (receiverContactPhysicalMap alpha p) :=
  (receiverContactLinear alpha p).continuous_of_finiteDimensional.const_add (receiverContactOffset alpha p)

theorem receiverContactLinear_det : LinearMap.det (receiverContactLinear alpha p)=
    -(receiverMaterialRatio alpha p)^2*receiverContactWidth p/5 := by
  rw [receiverContactLinear,planeColumns_det]
  simp only [planeCross,PiLp.smul_apply,smul_eq_mul,receiverStripPoint_x,receiverStripPoint_y]
  ring

theorem receiverContactPhysicalMap_injective (hp : Positive alpha p) :
    Function.Injective (receiverContactPhysicalMap alpha p) := by
  have hdet : planeCross
      ((receiverMaterialRatio alpha p*receiverContactWidth p/5) • stripPoint (-2) (-1))
      ((receiverMaterialRatio alpha p/5) • stripPoint (-1) 2) ≠ 0 := by
    rw [← planeColumns_det]
    change LinearMap.det (receiverContactLinear alpha p) ≠ 0
    rw [receiverContactLinear_det]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (receiverMaterialRatio_pos hp).ne'))
      (receiverContactWidth_pos hp).ne') (by norm_num)
  intro x y hxy
  apply planeColumns_injective _ _ hdet
  exact add_left_cancel hxy

theorem receiverContact_integral_image (hp : Positive alpha p) (i : Fin 2) (f : E 2 → ℝ) :
    (∫ z in frameTriangle alpha p (receiverFrameIndex (receiverContactOwner i)), f z)=
      ((receiverMaterialRatio alpha p)^2*receiverContactWidth p/5)*
        ∫ z in receiverContactTriangle p i, f (receiverContactPhysicalMap alpha p z) := by
  rw [← receiverContactTriangle_image (receiverContactWidth_pos hp).ne']
  have hder (z : E 2) : HasFDerivAt (receiverContactPhysicalMap alpha p)
      (receiverContactLinear alpha p).toContinuousLinearMap z :=
    (receiverContactLinear alpha p).toContinuousLinearMap.hasFDerivAt.const_add (receiverContactOffset alpha p)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (realTriangle_isCompact (receiverTwoCellVertex (receiverContactActualVertex p) i)).isClosed.measurableSet
    (fun z _ => (hder z).hasFDerivWithinAt) (receiverContactPhysicalMap_injective hp).injOn f
  have habs : |-(receiverMaterialRatio alpha p)^2*receiverContactWidth p/5|=
      (receiverMaterialRatio alpha p)^2*receiverContactWidth p/5 := by
    rw [neg_mul,neg_div,abs_neg,abs_of_nonneg
      (div_nonneg (mul_nonneg (sq_nonneg _) (receiverContactWidth_pos hp).le) (by norm_num))]
  have hdet : (receiverContactLinear alpha p).toContinuousLinearMap.det =
      -(receiverMaterialRatio alpha p)^2*receiverContactWidth p/5 := receiverContactLinear_det
  simp only [smul_eq_mul,integral_const_mul,hdet,habs] at h
  exact h

theorem receiverContact_derivative_density_bound (U : ReceiverFields k alpha p)
    (i : Fin 2) (z : E 2) :
    (directional stripDirectionT (receiverContactPullback k alpha p U i).val z)^2 ≤
      (receiverContactWidth p*((receiverMaterialRatio alpha p)^2*receiverContactWidth p/5))*
        ‖gradient (U.val (receiverContactOwner i)).val (receiverContactPhysicalMap alpha p z)‖^2 := by
  let a := receiverMaterialRatio alpha p
  let D := receiverContactWidth p
  let y := receiverContactPhysicalMap alpha p z
  let f := (U.val (receiverContactOwner i)).val
  have hd : directional (stripPoint (-2) (-1)) f y= -2*gradient f y 0-gradient f y 1 := by
    rw [directional,plane_fderiv_apply,← plane_gradient_zero,← plane_gradient_one]
    ring
  rw [receiverContactDerivative_pullback,hd]
  have hscalar : (-2*gradient f y 0-gradient f y 1)^2 ≤
      5*((gradient f y 0)^2+(gradient f y 1)^2) := by
    nlinarith [sq_nonneg (gradient f y 0-2*gradient f y 1)]
  calc
    _ = (a*D/5)^2*(-2*gradient f y 0-gradient f y 1)^2 := by ring
    _ ≤ (a*D/5)^2*(5*((gradient f y 0)^2+(gradient f y 1)^2)) :=
      mul_le_mul_of_nonneg_left hscalar (sq_nonneg _)
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq,plane_inner]
      change (a*D/5)^2*(5*((gradient f y 0)^2+(gradient f y 1)^2))=
        (D*(a^2*D/5))*(gradient f y 0*gradient f y 0+gradient f y 1*gradient f y 1)
      ring

theorem receiverContact_derivative_cell_energy_bound (hp : Positive alpha p)
    (U : ReceiverFields k alpha p) (i : Fin 2) :
    (∫ z in receiverContactTriangle p i,
      (directional stripDirectionT (receiverContactPullback k alpha p U i).val z)^2) ≤
      receiverContactWidth p*∫ z in frameTriangle alpha p (receiverFrameIndex (receiverContactOwner i)),
        ‖gradient (U.val (receiverContactOwner i)).val z‖^2 := by
  let f := (U.val (receiverContactOwner i)).val
  let A := receiverContactPhysicalMap alpha p
  let J : ℝ := (receiverMaterialRatio alpha p)^2*receiverContactWidth p/5
  have hc : IsCompact (receiverContactTriangle p i) := realTriangle_isCompact _
  have hiD : IntegrableOn
      (fun z => (directional stripDirectionT (receiverContactPullback k alpha p U i).val z)^2)
      (receiverContactTriangle p i) :=
    ((totalDegree_contDiff (directional_totalDegree_mem stripDirectionT
      (receiverContactPullback k alpha p U i).property)).continuous.pow 2).continuousOn.integrableOn_compact hc
  have hiG : IntegrableOn (fun z => ‖gradient f (A z)‖^2) (receiverContactTriangle p i) :=
    (((polynomialGradient_continuous (U.val (receiverContactOwner i)).property).comp receiverContactPhysicalMap_continuous).norm.pow 2).continuousOn.integrableOn_compact hc
  have hi := integral_mono hiD (hiG.const_mul (receiverContactWidth p*J))
    (fun z => receiverContact_derivative_density_bound U i z)
  rw [integral_const_mul] at hi
  rw [receiverContact_integral_image hp]
  exact hi.trans_eq (by ring)

theorem receiverContact_derivative_total_energy_bound (hp : Positive alpha p)
    (U : ReceiverFields k alpha p) :
    (∑ i : Fin 2, ∫ z in receiverContactTriangle p i,
      (directional stripDirectionT (receiverContactPullback k alpha p U i).val z)^2) ≤
      2*receiverContactWidth p*matchedEnergy U U := by
  have hcell (i : Fin 2) :
      (∫ z in frameTriangle alpha p (receiverFrameIndex (receiverContactOwner i)),
        ‖gradient (U.val (receiverContactOwner i)).val z‖^2) ≤ matchedEnergy U U := by
    have hh := Finset.single_le_sum
      (f := fun j : Fin 8 => ∫ z in frameTriangle alpha p (receiverFrameIndex j),
        ‖gradient (U.val j).val z‖^2)
      (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
      (Finset.mem_univ (receiverContactOwner i))
    simpa only [matchedEnergy,real_inner_self_eq_norm_sq] using hh
  have h (i : Fin 2) := (receiverContact_derivative_cell_energy_bound hp U i).trans
    (mul_le_mul_of_nonneg_left (hcell i) (receiverContactWidth_pos hp).le)
  rw [Fin.sum_univ_two]
  linarith [h 0,h 1]

/-- Complete raw contact edge coercivity at fixed u,eta, on an actual
positive zeta interval. No conclusion-shaped source hypothesis is used. -/
theorem receiverContact_whole_edge_window (hk : 0 < k) (alpha : ℝ)
    {u eta : ℝ} (hu : 0 < u) (hu' : u < 1/8) (heta : 0 < eta) (heta' : eta < 1/100) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ (p : Parameters), p.u=u → p.eta=eta → ∀ (hp : Positive alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon), p.zeta < delta →
        ∀ U : ReceiverCharacteristicPair k,
        receiverTwoCellOuter k (receiverContactActualVertex p) U=0 →
        receiverTwoCellJoint k (receiverContactActualVertex p) U=0 →
        coefficientSq (receiverTwoCellInner k (receiverContactActualVertex p) U) ≤
          C*∑ i : Fin 2, ∫ z in receiverContactTriangle p i,
            (directional stripDirectionT (U i).val z)^2 := by
  obtain ⟨C,hC,hnear⟩ := receiverContact_coercivity_near_zero hk hu hu' heta heta'
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨C,hC,delta,hdelta,?_⟩
  intro p hpu hpe hp hsg hzeta U hout hjoint
  have hz : p.zeta ∈ Metric.ball (0:ℝ) delta := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp.zeta_pos] using hzeta
  have hh := hball hz U
  rw [← hpu,← hpe,← receiverContactActualVertex_extended (receiverContactWidth_pos hp).ne'] at hh
  simp only [receiverTwoCellAugmentedAction,LinearMap.add_apply,pullAction_apply,
    hout,hjoint,map_zero,LinearMap.zero_apply,add_zero] at hh
  rw [receiverTwoCellDerivativeAction_integral _
    (receiverContactActualDet_ne_zero hsg (receiverContactWidth_pos hp).ne')] at hh
  exact hh

namespace PhysicalModel

/-- Actual source receiver, actual complete error polynomial and actual
Delta factor, produced before zeta and final width are selected. -/
theorem sourceReceiver_contact_error_window (hk : 0 < k) (alpha : ℝ)
    {u eta : ℝ} (hu : 0 < u) (hu' : u < 1/8) (heta : 0 < eta) (heta' : eta < 1/100) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ (p : Parameters), p.u=u → p.eta=eta → ∀ (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon), p.zeta < delta →
        coefficientSq (receiverTwoCellInner k (receiverContactActualVertex p)
          (R.receiverContactSourceError hk hsg)) ≤
          2*C*receiverContactWidth p*
            matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
              (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  obtain ⟨C,hC,delta,hdelta,hwindow⟩ := receiverContact_whole_edge_window hk alpha hu hu' heta heta'
  refine ⟨C,hC,delta,hdelta,?_⟩
  intro p hpu hpe R hsg hzeta
  have hh := hwindow p hpu hpe R.positive hsg hzeta
    (R.receiverContactSourceError hk hsg)
    (R.receiverContactSourceError_outer hk hsg) (R.receiverContactSourceError_joint hk hsg)
  simp_rw [R.receiverContactSourceError_derivative hk hsg] at hh
  exact hh.trans (by
    have hb := mul_le_mul_of_nonneg_left
      (receiverContact_derivative_total_energy_bound R.positive
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))) (le_trans zero_le_one hC)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hb)

end PhysicalModel
end RitzPk.Completion.Planar
