import RitzPk.Completion.Planar.ReceiverDirectionalCoercivity

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open RitzPk.PlanarGeometry
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem realTriangleAffine_continuous (v : Fin 3 → E 2) :
    Continuous (realTriangleAffine v) :=
  (planeColumns (v 1-v 0) (v 2-v 0)).continuous_of_finiteDimensional.const_add (v 0)

theorem realTriangle_isCompact (v : Fin 3 → E 2) : IsCompact (realTriangle v) := by
  rw [realTriangle_eq_affine_standard]
  exact (stripCell_isCompact 0).image (realTriangleAffine_continuous v)

theorem realTriangle_integral_reference (v : Fin 3 → E 2)
    (hd : planeCross (v 1-v 0) (v 2-v 0) ≠ 0) (f : E 2 → ℝ) :
    (∫ z in realTriangle v, f z)=
      |planeCross (v 1-v 0) (v 2-v 0)| *∫ z in stripCell 0, f (realTriangleAffine v z) := by
  have hinj : Function.Injective (realTriangleAffine v) := by
    intro x y hxy
    apply planeColumns_injective (v 1-v 0) (v 2-v 0) hd
    exact add_left_cancel hxy
  have hder (z : E 2) : HasFDerivAt (realTriangleAffine v)
      (planeColumns (v 1-v 0) (v 2-v 0)).toContinuousLinearMap z :=
    (planeColumns (v 1-v 0) (v 2-v 0)).toContinuousLinearMap.hasFDerivAt.const_add (v 0)
  rw [realTriangle_eq_affine_standard]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (stripCell_isCompact 0).isClosed.measurableSet
    (fun z _ => (hder z).hasFDerivWithinAt) hinj.injOn f
  have hdet : (planeColumns (v 1-v 0) (v 2-v 0)).toContinuousLinearMap.det =
      planeCross (v 1-v 0) (v 2-v 0) := planeColumns_det _ _
  simp only [smul_eq_mul,integral_const_mul,hdet] at h
  exact h

/-- The determinant weights are the actual Jacobian factors. -/
theorem receiverTwoCellDerivativeAction_integral (v : Fin 4 → E 2)
    (hd : ∀ i, receiverTwoCellDet v i ≠ 0) (U : ReceiverCharacteristicPair k) :
    receiverTwoCellDerivativeAction k v U U=
      ∑ i : Fin 2, ∫ z in realTriangle (receiverTwoCellVertex v i),
        (directional stripDirectionT (U i).val z)^2 := by
  simp only [receiverTwoCellDerivativeAction,LinearMap.sum_apply,
    LinearMap.smul_apply,pullAction_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [realTriangle_integral_reference _ (hd i)]
  simp only [trialPlaneL2Action_apply,pow_two]
  rfl

def receiverCharacteristicActualVertex (p : Parameters) : Fin 4 → E 2 :=
  fun v => receiverCharacteristicVertex p (receiverCharacteristicLocalVertex v)

theorem receiverCharacteristicActualVertex_chart (he : p.eta ≠ 0) :
    receiverCharacteristicActualVertex p=
      receiverCharacteristicExtendedVertex p.u (p.eta,p.zeta/p.eta) := by
  have hz : p.eta*(p.zeta/p.eta)=p.zeta := by field_simp [he]
  funext v
  rw [← receiverCharacteristicVertex_chart p.u p.eta (p.zeta/p.eta) he v]
  simp only [receiverCharacteristicActualVertex,receiverCharacteristicVertex,
    receiverSharpLimitParameters,hz]

theorem receiverCharacteristicActualVertex_face (i : Fin 2) (j : Fin 3) :
    receiverTwoCellVertex (receiverCharacteristicActualVertex p) i j=
      receiverCharacteristicVertex p (receiverFaces (receiverCharacteristicOwner i) j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem receiverCharacteristicActualTriangle (i : Fin 2) :
    realTriangle (receiverTwoCellVertex (receiverCharacteristicActualVertex p) i)=
      receiverCharacteristicTriangle p i := by
  unfold realTriangle receiverCharacteristicTriangle
  congr 2
  funext j
  exact receiverCharacteristicActualVertex_face i j

theorem receiverCharacteristicActualDet (he : p.eta ≠ 0) (i : Fin 2) :
    p.eta*receiverTwoCellDet (receiverCharacteristicActualVertex p) i=
      receiverDet p.u p.eta p.zeta (receiverCharacteristicOwner i) := by
  simp only [receiverTwoCellDet,receiverCharacteristicActualVertex_face,
    receiverCharacteristicVertex,planeCross,receiverStripPoint_x,receiverStripPoint_y,PiLp.sub_apply,receiverDet,orient,det,Prod.fst_sub,Prod.snd_sub]
  field_simp [he]

theorem receiverCharacteristicActualDet_ne_zero
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (he : p.eta ≠ 0) (i : Fin 2) :
    receiverTwoCellDet (receiverCharacteristicActualVertex p) i ≠ 0 := by
  intro hz
  have hd := receiverMaterialCell_det_ne_zero hsg (receiverCharacteristicOwner i)
  rw [receiverMaterialCell_det] at hd
  apply hd
  rw [← receiverCharacteristicActualDet he,hz,mul_zero]

@[simp] theorem receiverTwoCellOuter_actual :
    receiverTwoCellOuter k (receiverCharacteristicActualVertex p)=receiverCharacteristicOuter k p := rfl

@[simp] theorem receiverTwoCellJoint_actual :
    receiverTwoCellJoint k (receiverCharacteristicActualVertex p)=receiverCharacteristicJoint k p := rfl

@[simp] theorem receiverTwoCellInner_actual :
    receiverTwoCellInner k (receiverCharacteristicActualVertex p)=receiverCharacteristicInner k p := rfl

@[simp] theorem receiverTwoCellAnchored_actual :
    receiverTwoCellAnchored k alpha (receiverCharacteristicActualVertex p)=
      receiverCharacteristicAnchored k alpha p := rfl

theorem receiverCharacteristicPhysicalMap_continuous :
    Continuous (receiverCharacteristicPhysicalMap alpha p) :=
  (receiverCharacteristicLinear alpha p).continuous_of_finiteDimensional.const_add
    (receiverMaterialOffset alpha p)

theorem receiverCharacteristicLinear_det :
    LinearMap.det (receiverCharacteristicLinear alpha p)=
      2*p.eta*(receiverMaterialRatio alpha p)^2 := by
  rw [receiverCharacteristicLinear,planeColumns_det]
  simp only [planeCross,PiLp.smul_apply,smul_eq_mul,receiverStripPoint_x,receiverStripPoint_y]
  ring

theorem receiverMaterialRatio_pos (hp : Positive alpha p) : 0 < receiverMaterialRatio alpha p := by
  unfold receiverMaterialRatio
  exact div_pos (mul_pos (mul_pos hp.epsilon_pos hp.u_pos) (by linarith [hp.alpha_lt]))
    (by norm_num)

theorem receiverCharacteristicPhysicalMap_injective (hp : Positive alpha p) :
    Function.Injective (receiverCharacteristicPhysicalMap alpha p) := by
  have hdet : planeCross
      (p.eta • (receiverMaterialRatio alpha p • stripPoint (-1) 1))
      (receiverMaterialRatio alpha p • stripPoint (-1) (-1)) ≠ 0 := by
    have he : planeCross
        (p.eta • (receiverMaterialRatio alpha p • stripPoint (-1) 1))
        (receiverMaterialRatio alpha p • stripPoint (-1) (-1))=
        2*p.eta*(receiverMaterialRatio alpha p)^2 := by
      rw [← planeColumns_det]
      exact receiverCharacteristicLinear_det
    rw [he]
    have heta := hp.eta_pos
    have ha := receiverMaterialRatio_pos hp
    exact ne_of_gt (by positivity)
  intro x y hxy
  apply planeColumns_injective _ _ hdet
  exact add_left_cancel hxy

theorem receiverCharacteristicTriangle_isCompact (i : Fin 2) :
    IsCompact (receiverCharacteristicTriangle p i) := by
  rw [← receiverCharacteristicActualTriangle]
  exact realTriangle_isCompact _

/-- Exact physical change of variables for the complete directional
pullback. The physical scale cancels from the later inequality. -/
theorem receiverCharacteristic_integral_image (hp : Positive alpha p) (i : Fin 2)
    (f : E 2 → ℝ) :
    (∫ z in frameTriangle alpha p (receiverFrameIndex (receiverCharacteristicOwner i)), f z)=
      (2*p.eta*(receiverMaterialRatio alpha p)^2)*
        ∫ z in receiverCharacteristicTriangle p i, f (receiverCharacteristicPhysicalMap alpha p z) := by
  rw [← receiverCharacteristicTriangle_image hp.eta_pos.ne']
  have hder (z : E 2) : HasFDerivAt (receiverCharacteristicPhysicalMap alpha p)
      (receiverCharacteristicLinear alpha p).toContinuousLinearMap z :=
    (receiverCharacteristicLinear alpha p).toContinuousLinearMap.hasFDerivAt.const_add
      (receiverMaterialOffset alpha p)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (receiverCharacteristicTriangle_isCompact (p := p) i).isClosed.measurableSet
    (fun z _ => (hder z).hasFDerivWithinAt)
    (receiverCharacteristicPhysicalMap_injective hp).injOn f
  have hdet : (receiverCharacteristicLinear alpha p).toContinuousLinearMap.det =
      2*p.eta*(receiverMaterialRatio alpha p)^2 := receiverCharacteristicLinear_det
  have hpos : 0 ≤ 2*p.eta*(receiverMaterialRatio alpha p)^2 :=
    mul_nonneg (mul_nonneg (by norm_num) hp.eta_pos.le) (sq_nonneg _)
  simpa only [smul_eq_mul,integral_const_mul,hdet,abs_of_nonneg hpos] using h

theorem receiverCharacteristic_derivative_density_bound (hp : Positive alpha p)
    (U : ReceiverFields k alpha p) (i : Fin 2) (z : E 2) :
    (directional stripDirectionT (receiverCharacteristicPullback k alpha p U i).val z)^2 ≤
      (p.eta*(2*p.eta*(receiverMaterialRatio alpha p)^2))*
        ‖gradient (U.val (receiverCharacteristicOwner i)).val
          (receiverCharacteristicPhysicalMap alpha p z)‖^2 := by
  let a := receiverMaterialRatio alpha p
  let y := receiverCharacteristicPhysicalMap alpha p z
  let f := (U.val (receiverCharacteristicOwner i)).val
  have hd : directional (a • stripPoint (-1) 1) f y=
      a*(-gradient f y 0+gradient f y 1) := by
    simp only [directional,map_smul,smul_eq_mul]
    rw [plane_fderiv_apply,← plane_gradient_zero,← plane_gradient_one]
    ring
  change ((receiverCharacteristicDerivative k (receiverCharacteristicPullback k alpha p U) i).val z)^2 ≤ _
  rw [receiverCharacteristicDerivative_pullback,hd]
  have hscalar : (-gradient f y 0+gradient f y 1)^2 ≤
      2*((gradient f y 0)^2+(gradient f y 1)^2) := by
    nlinarith [sq_nonneg (gradient f y 0+gradient f y 1)]
  calc
    _ = (p.eta*a)^2*(-gradient f y 0+gradient f y 1)^2 := by ring
    _ ≤ (p.eta*a)^2*(2*((gradient f y 0)^2+(gradient f y 1)^2)) :=
      mul_le_mul_of_nonneg_left hscalar (sq_nonneg _)
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq,plane_inner]
      change (p.eta*a)^2*(2*((gradient f y 0)^2+(gradient f y 1)^2))=
        (p.eta*(2*p.eta*a^2))*(gradient f y 0*gradient f y 0+gradient f y 1*gradient f y 1)
      ring

/-- Each full characteristic derivative cell is controlled by eta times
its actual physical cell energy, with no affine-minimizer assumption. -/
theorem receiverCharacteristic_derivative_cell_energy_bound (hp : Positive alpha p)
    (U : ReceiverFields k alpha p) (i : Fin 2) :
    (∫ z in receiverCharacteristicTriangle p i,
      (directional stripDirectionT (receiverCharacteristicPullback k alpha p U i).val z)^2) ≤
      p.eta*∫ z in frameTriangle alpha p (receiverFrameIndex (receiverCharacteristicOwner i)),
        ‖gradient (U.val (receiverCharacteristicOwner i)).val z‖^2 := by
  let f := (U.val (receiverCharacteristicOwner i)).val
  let A := receiverCharacteristicPhysicalMap alpha p
  let J : ℝ := 2*p.eta*(receiverMaterialRatio alpha p)^2
  have hiD : IntegrableOn
      (fun z => (directional stripDirectionT (receiverCharacteristicPullback k alpha p U i).val z)^2)
      (receiverCharacteristicTriangle p i) :=
    ((totalDegree_contDiff (directional_totalDegree_mem stripDirectionT
      (receiverCharacteristicPullback k alpha p U i).property)).continuous.pow 2).continuousOn.integrableOn_compact (receiverCharacteristicTriangle_isCompact i)
  have hiG : IntegrableOn (fun z => ‖gradient f (A z)‖^2)
      (receiverCharacteristicTriangle p i) :=
    (((polynomialGradient_continuous (U.val (receiverCharacteristicOwner i)).property).comp receiverCharacteristicPhysicalMap_continuous).norm.pow 2).continuousOn.integrableOn_compact (receiverCharacteristicTriangle_isCompact i)
  have hi := integral_mono hiD (hiG.const_mul (p.eta*J))
    (fun z => receiverCharacteristic_derivative_density_bound hp U i z)
  rw [integral_const_mul] at hi
  rw [receiverCharacteristic_integral_image hp]
  exact hi.trans_eq (by ring)

theorem receiverCharacteristic_derivative_total_energy_bound (hp : Positive alpha p)
    (U : ReceiverFields k alpha p) :
    (∑ i : Fin 2, ∫ z in receiverCharacteristicTriangle p i,
      (directional stripDirectionT (receiverCharacteristicPullback k alpha p U i).val z)^2) ≤
      2*p.eta*matchedEnergy U U := by
  have hcell (i : Fin 2) :
      (∫ z in frameTriangle alpha p (receiverFrameIndex (receiverCharacteristicOwner i)),
        ‖gradient (U.val (receiverCharacteristicOwner i)).val z‖^2) ≤ matchedEnergy U U := by
    have hh := Finset.single_le_sum
      (f := fun j : Fin 8 => ∫ z in frameTriangle alpha p (receiverFrameIndex j),
        ‖gradient (U.val j).val z‖^2)
      (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
      (Finset.mem_univ (receiverCharacteristicOwner i))
    simpa only [matchedEnergy,real_inner_self_eq_norm_sq] using hh
  have h (i : Fin 2) := (receiverCharacteristic_derivative_cell_energy_bound hp U i).trans
    (mul_le_mul_of_nonneg_left (hcell i) hp.eta_pos.le)
  rw [Fin.sum_univ_two]
  linarith [h 0,h 1]

/-- Fixed-u ordered whole-edge window on the literal two moving cells.
Every complete pair with zero whole outer and common polynomials is
covered, including the actual minimizing-field error constructed earlier. -/
theorem receiverCharacteristic_whole_edge_window (hk : 0 < k) (alpha : ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ (p : Parameters), p.u=u → ∀ (hp : Positive alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.eta < delta → p.zeta/p.eta < delta →
        ∀ U : ReceiverCharacteristicPair k,
        receiverCharacteristicOuter k p U=0 → receiverCharacteristicJoint k p U=0 →
        coefficientSq (receiverCharacteristicAnchored k alpha p U) ≤
          C*∑ i : Fin 2, ∫ z in receiverCharacteristicTriangle p i,
            (directional stripDirectionT (U i).val z)^2 := by
  obtain ⟨C,hC,hnear⟩ := receiverCharacteristic_coercivity_near_zero hk alpha hu hu'
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨C,hC,delta,hdelta,?_⟩
  intro p hpu hp hsg heta hratio U hout hjoint
  have hdist : dist (p.eta,p.zeta/p.eta) ((0,0) : ℝ × ℝ) < delta := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_zero,abs_of_pos hp.eta_pos,abs_of_pos (div_pos hp.zeta_pos hp.eta_pos)]
    exact max_lt heta hratio
  have hh := hball hdist U
  rw [← hpu,← receiverCharacteristicActualVertex_chart hp.eta_pos.ne'] at hh
  simp only [receiverTwoCellAugmentedAction,LinearMap.add_apply,pullAction_apply,
    receiverTwoCellOuter_actual,receiverTwoCellJoint_actual,receiverTwoCellAnchored_actual,
    hout,hjoint,map_zero,LinearMap.zero_apply,add_zero] at hh
  rw [receiverTwoCellDerivativeAction_integral _
    (receiverCharacteristicActualDet_ne_zero hsg hp.eta_pos.ne')] at hh
  simpa only [receiverCharacteristicActualTriangle] using hh

theorem receiverCharacteristic_full_edge_window (hk : 0 < k) (alpha : ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ (p : Parameters), p.u=u → ∀ (hp : Positive alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.eta < delta → p.zeta/p.eta < delta →
        ∀ U : ReceiverCharacteristicPair k,
        receiverCharacteristicOuter k p U=0 → receiverCharacteristicJoint k p U=0 →
        coefficientSq (receiverCharacteristicInner k p U)+
          coefficientSq (receiverCharacteristicAnchored k alpha p U) ≤
          C*∑ i : Fin 2, ∫ z in receiverCharacteristicTriangle p i,
            (directional stripDirectionT (U i).val z)^2 := by
  obtain ⟨C,hC,hnear⟩ := receiverCharacteristic_full_coercivity_near_zero hk alpha hu hu'
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨C,hC,delta,hdelta,?_⟩
  intro p hpu hp hsg heta hratio U hout hjoint
  have hdist : dist (p.eta,p.zeta/p.eta) ((0,0) : ℝ × ℝ) < delta := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_zero,abs_of_pos hp.eta_pos,abs_of_pos (div_pos hp.zeta_pos hp.eta_pos)]
    exact max_lt heta hratio
  have hh := hball hdist U
  rw [← hpu,← receiverCharacteristicActualVertex_chart hp.eta_pos.ne'] at hh
  simp only [receiverTwoCellAugmentedAction,LinearMap.add_apply,pullAction_apply,
    receiverTwoCellOuter_actual,receiverTwoCellJoint_actual,receiverTwoCellInner_actual,
    receiverTwoCellAnchored_actual,hout,hjoint,map_zero,LinearMap.zero_apply,add_zero] at hh
  rw [receiverTwoCellDerivativeAction_integral _
    (receiverCharacteristicActualDet_ne_zero hsg hp.eta_pos.ne')] at hh
  simpa only [receiverCharacteristicActualTriangle] using hh

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- Actual loaded receiver error: a uniform complete characteristic
edge estimate at fixed u, with the exact eta factor in physical energy. -/
theorem sourceReceiver_characteristic_error_bound
    (C : ℝ) (hC : 0 ≤ C)
    (hwindow : ∀ U : ReceiverCharacteristicPair k,
      receiverCharacteristicOuter k p U=0 → receiverCharacteristicJoint k p U=0 →
      coefficientSq (receiverCharacteristicAnchored k alpha p U) ≤
        C*∑ i : Fin 2, ∫ z in receiverCharacteristicTriangle p i,
          (directional stripDirectionT (U i).val z)^2)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    coefficientSq (receiverCharacteristicAnchored k alpha p
      (R.receiverCharacteristicSourceError hk hsg)) ≤
      2*C*p.eta*matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
        (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  have hh := hwindow (R.receiverCharacteristicSourceError hk hsg)
    (R.receiverCharacteristicSourceError_outer hk hsg)
    (R.receiverCharacteristicSourceError_joint hk hsg)
  have hder := R.receiverCharacteristicSourceError_derivative hk hsg
  have he (i : Fin 2) : directional stripDirectionT
      (R.receiverCharacteristicSourceError hk hsg i).val=
      directional stripDirectionT (receiverCharacteristicPullback k alpha p
        (R.receiverRestriction k (R.sourceReceiverField hk hsg)) i).val :=
    congrArg (fun D : Fin 2 → totalDegreeSpace 2 (k-1) => (D i).val) hder
  simp_rw [he] at hh
  exact hh.trans (by
    have hb := mul_le_mul_of_nonneg_left
      (receiverCharacteristic_derivative_total_energy_bound R.positive
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))) hC
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hb)

/-- Concrete producer with no supplied coercivity premise. Its constants
and window are chosen before the later physical geometry or loaded solve. -/
theorem sourceReceiver_characteristic_error_window (hk : 0 < k) (alpha : ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ (p : Parameters), p.u=u → ∀ (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.eta < delta → p.zeta/p.eta < delta →
        coefficientSq (receiverCharacteristicAnchored k alpha p
          (R.receiverCharacteristicSourceError hk hsg)) ≤
          2*C*p.eta*matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
            (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  obtain ⟨C,hC,delta,hdelta,hwindow⟩ := receiverCharacteristic_whole_edge_window hk alpha hu hu'
  refine ⟨C,hC,delta,hdelta,?_⟩
  intro p hpu R hsg heta hratio
  exact R.sourceReceiver_characteristic_error_bound hk C (le_trans zero_le_one hC)
    (hwindow p hpu R.positive hsg heta hratio) hsg

/-- The common raw anchor is controlled together with the anchored F
polynomial, with one constant and one earlier geometric window. -/
theorem sourceReceiver_characteristic_full_error_window (hk : 0 < k) (alpha : ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1/8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ delta : ℝ, 0 < delta ∧
      ∀ (p : Parameters), p.u=u → ∀ (R : PhysicalModel alpha p)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
        p.eta < delta → p.zeta/p.eta < delta →
        coefficientSq (receiverCharacteristicInner k p
          (R.receiverCharacteristicSourceError hk hsg))+
        coefficientSq (receiverCharacteristicAnchored k alpha p
          (R.receiverCharacteristicSourceError hk hsg)) ≤
          2*C*p.eta*matchedEnergy (R.receiverRestriction k (R.sourceReceiverField hk hsg))
            (R.receiverRestriction k (R.sourceReceiverField hk hsg)) := by
  obtain ⟨C,hC,delta,hdelta,hwindow⟩ := receiverCharacteristic_full_edge_window hk alpha hu hu'
  refine ⟨C,hC,delta,hdelta,?_⟩
  intro p hpu R hsg heta hratio
  have hh := hwindow p hpu R.positive hsg heta hratio
    (R.receiverCharacteristicSourceError hk hsg)
    (R.receiverCharacteristicSourceError_outer hk hsg)
    (R.receiverCharacteristicSourceError_joint hk hsg)
  have hder := R.receiverCharacteristicSourceError_derivative hk hsg
  have he (i : Fin 2) : directional stripDirectionT
      (R.receiverCharacteristicSourceError hk hsg i).val=
      directional stripDirectionT (receiverCharacteristicPullback k alpha p
        (R.receiverRestriction k (R.sourceReceiverField hk hsg)) i).val :=
    congrArg (fun D : Fin 2 → totalDegreeSpace 2 (k-1) => (D i).val) hder
  simp_rw [he] at hh
  exact hh.trans (by
    have hb := mul_le_mul_of_nonneg_left
      (receiverCharacteristic_derivative_total_energy_bound R.positive
        (R.receiverRestriction k (R.sourceReceiverField hk hsg))) (le_trans zero_le_one hC)
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hb)

end PhysicalModel
end RitzPk.Completion.Planar
