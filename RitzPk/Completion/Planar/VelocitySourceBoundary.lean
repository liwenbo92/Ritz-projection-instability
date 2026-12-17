import RitzPk.Completion.Planar.VelocityBoundaryBounds
import RitzPk.Completion.Planar.VelocityMinimizerTracking
import RitzPk.Completion.Planar.ReceiverCornerSplit

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem lineEndpointAffine_value (hk : 0 < k) (a b t : ℝ) :
    lineValue (lineEndpointAffine hk a b) t=(1-t)*a+t*b := by
  change a+(b-a)*t=(1-t)*a+t*b
  ring

/-- The complete polynomial inherited from the literal retained owner. -/
def velocityReceiverBoundaryPolynomial (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    totalDegreeSpace 1 k :=
  ⟨fun z => (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
      (receiverSourceEdgeAffine alpha p e z),
    totalDegree_comp_affine
      (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).property
      (receiverSourceEdgeAffine alpha p e)⟩

theorem velocityReceiverBoundaryPolynomial_value (hk : 0 < k) (strip : FullStripLift k)
    (hp : Positive alpha p) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) (t : ℝ) :
    lineValue (velocityReceiverBoundaryPolynomial hk strip hp x v c e) t=
      (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
        (receiverSourceEdgePoint alpha p e t) := by
  change (velocityRetainedPolynomial hk strip hp x v c (receiverBoundaryOwner e)).val
    (receiverSourceEdgeAffine alpha p e (linePoint t))=_
  rw [receiverSourceEdgeAffine_linePoint]

/-- The exact finite-width first-order affine value. Keeping the exact
material point here retains its 1/(1-epsilon) factor on the F side. -/
def velocityReceiverBoundaryAffineValue (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) (t : ℝ) : ℝ :=
  let a := retainedCollarEdgeIndex (receiverBoundaryOwner e)
  let b := receiverBoundaryBase e
  let z := receiverBoundaryMaterialPoint alpha p e t
  lineValue (literalCollarTrace hk x a) b+
    (z 0-b)*lineValue (lineDerivative (literalCollarTrace hk x a)) b+
    p.epsilon*z 1*lineValue (velocityLiteralEdge hk v c a) b

def velocityReceiverBoundaryFirstOrder (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) : totalDegreeSpace 1 k :=
  lineEndpointAffine hk (velocityReceiverBoundaryAffineValue hk p x v c e 0)
    (velocityReceiverBoundaryAffineValue hk p x v c e 1)

theorem velocityReceiverBoundaryFirstOrder_value (hk : 0 < k) (p : Parameters)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) (t : ℝ) :
    lineValue (velocityReceiverBoundaryFirstOrder hk p x v c e) t=
      velocityReceiverBoundaryAffineValue hk p x v c e t := by
  rw [velocityReceiverBoundaryFirstOrder,lineEndpointAffine_value]
  simp only [velocityReceiverBoundaryAffineValue,receiverBoundaryMaterialPoint,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sub_zero,sub_self,
    zero_mul,one_mul,add_zero,zero_add]
  ring

/-- The canonical attained strip field is exactly affine along its
entire original short side; this concerns every permitted raw velocity. -/
theorem velocityTrialDeviation_receiver_side (hk : 0 < k) (strip : FullStripLift k)
    (p : Parameters) (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ((velocityTrialDeviationLinear hk strip alpha p
      (retainedCollarEdgeIndex (receiverBoundaryOwner e)) (x,v,c)).val
        (retainedCollarCellIndex (receiverBoundaryOwner e))).val
          (stripPoint (receiverBoundaryBase e) r)=
      r*lineValue (velocityLiteralEdge hk v c
        (retainedCollarEdgeIndex (receiverBoundaryOwner e))) (receiverBoundaryBase e) := by
  rw [velocityTrialDeviationLinear_apply]
  fin_cases e
  · exact materialStripDeviation_right hk strip _ _ _ r hr
  · exact materialStripDeviation_right hk strip _ _ _ r hr
  · exact materialStripDeviation_left hk strip _ _ _ r hr
  · exact materialStripDeviation_left hk strip _ _ _ r hr

/-- All four whole-edge errors are quadratic in the final width. All
root, velocity and raw-common coefficients remain in the input norm. -/
theorem velocityReceiverBoundary_firstOrder_uniform (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ (hp : Positive alpha p), p.epsilon ≤ 1/4 →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ, ∀ e : Fin 4, ∀ t ∈ Icc (0:ℝ) 1,
        |lineValue (velocityReceiverBoundaryPolynomial hk strip hp x v c e) t-
          lineValue (velocityReceiverBoundaryFirstOrder hk p x v c e) t| ≤
            C*p.epsilon^2*Real.sqrt (velocityInputSq (x,v,c)) := by
  have hlocal (e : Fin 4) := stateLine_unit_taylor (literalCollarTraceLinear hk alpha e)
  choose C hC hroot using hlocal
  let B : ℝ := ∑ e : Fin 4, C e
  have hle (e : Fin 4) : C e ≤ B :=
    Finset.single_le_sum (fun a _ => le_trans zero_le_one (hC a)) (Finset.mem_univ e)
  have hB : 1 ≤ B := (hC 0).trans (hle 0)
  obtain ⟨D,hD,hdev⟩ := velocityTrialDeviation_horizontal_uniform hk strip alpha u eta
  refine ⟨4*B+2*D,by linarith,?_⟩
  intro p hu heta hp he x v c e t ht
  let a := retainedCollarEdgeIndex (receiverBoundaryOwner e)
  let i := retainedCollarCellIndex (receiverBoundaryOwner e)
  let b := receiverBoundaryBase e
  let z := receiverBoundaryMaterialPoint alpha p e t
  let w : VelocityTrialInput k alpha := (x,v,c)
  let q := literalCollarTrace hk x a
  let V := (velocityTrialDeviationLinear hk strip alpha p a w).val i
  have hz : z ∈ stripCell i := receiverBoundaryMaterialPoint_mem hp he e t ht
  have hzt : z 0 ∈ Icc (0:ℝ) 1 := stripCell_horizontal_unit i z hz
  have hzr : z 1 ∈ Icc (0:ℝ) 1 := stripCell_vertical_unit i z hz
  have hb : b ∈ Icc (0:ℝ) 1 := receiverBoundaryBase_mem e
  have hnear : |z 0-b| ≤ 2*p.epsilon := receiverBoundaryMaterialPoint_near hp he e t ht
  have hnear2 : |z 0-b|^2 ≤ 4*p.epsilon^2 := by
    have h := mul_self_le_mul_self (abs_nonneg (z 0-b)) hnear
    nlinarith
  have hsqrt : Real.sqrt (stateSq x) ≤ Real.sqrt (velocityInputSq w) :=
    Real.sqrt_le_sqrt (velocityInputSq_root_le w)
  have hC0 : 0 ≤ C a := le_trans zero_le_one (hC a)
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hbase : |lineValue q (z 0)-lineValue q b-
      (z 0-b)*lineValue (lineDerivative q) b| ≤
        (4*B)*p.epsilon^2*Real.sqrt (velocityInputSq w) := by
    have htaylor := hroot a x b hb (z 0) hzt
    change |lineValue q (z 0)-lineValue q b-
      (z 0-b)*lineValue (lineDerivative q) b| ≤ C a*Real.sqrt (stateSq x)*|z 0-b|^2 at htaylor
    calc
      _ ≤ C a*Real.sqrt (stateSq x)*(4*p.epsilon^2) :=
        htaylor.trans (mul_le_mul_of_nonneg_left hnear2 (mul_nonneg hC0 (Real.sqrt_nonneg _)))
      _ ≤ C a*Real.sqrt (velocityInputSq w)*(4*p.epsilon^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hC0) (by positivity)
      _ ≤ B*Real.sqrt (velocityInputSq w)*(4*p.epsilon^2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hle a) (Real.sqrt_nonneg _)) (by positivity)
      _ = _ := by ring
  have hpoint : stripPoint (z 0) (z 1)=z := by ext j; fin_cases j <;> rfl
  have hside : V.val (stripPoint b (z 1))=
      z 1*lineValue (velocityLiteralEdge hk v c a) b :=
    velocityTrialDeviation_receiver_side hk strip p x v c e (z 1) hzr
  have hd := hdev p hu heta w a i (z 1) hzr b hb (z 0) hzt
  change |V.val (stripPoint (z 0) (z 1))-V.val (stripPoint b (z 1))| ≤
    D*Real.sqrt (velocityInputSq w)*|z 0-b| at hd
  rw [hpoint,hside] at hd
  have hd' : |V.val z-z 1*lineValue (velocityLiteralEdge hk v c a) b| ≤
      (2*D)*p.epsilon*Real.sqrt (velocityInputSq w) := by
    calc
      _ ≤ D*Real.sqrt (velocityInputSq w)*(2*p.epsilon) :=
        hd.trans (mul_le_mul_of_nonneg_left hnear (mul_nonneg hD0 (Real.sqrt_nonneg _)))
      _ = _ := by ring
  rw [velocityReceiverBoundaryPolynomial_value,velocityReceiverBoundary_material,
    velocityReceiverBoundaryFirstOrder_value]
  change |lineValue q (z 0)+p.epsilon*V.val z-
    (lineValue q b+(z 0-b)*lineValue (lineDerivative q) b+
      p.epsilon*z 1*lineValue (velocityLiteralEdge hk v c a) b)| ≤ _
  rw [show lineValue q (z 0)+p.epsilon*V.val z-
      (lineValue q b+(z 0-b)*lineValue (lineDerivative q) b+
        p.epsilon*z 1*lineValue (velocityLiteralEdge hk v c a) b)=
      (lineValue q (z 0)-lineValue q b-(z 0-b)*lineValue (lineDerivative q) b)+
        p.epsilon*(V.val z-z 1*lineValue (velocityLiteralEdge hk v c a) b) by ring]
  calc
    _ ≤ |lineValue q (z 0)-lineValue q b-(z 0-b)*lineValue (lineDerivative q) b|+
      |p.epsilon*(V.val z-z 1*lineValue (velocityLiteralEdge hk v c a) b)| := abs_add_le _ _
    _ ≤ (4*B)*p.epsilon^2*Real.sqrt (velocityInputSq w)+
      p.epsilon*((2*D)*p.epsilon*Real.sqrt (velocityInputSq w)) := by
      rw [abs_mul,abs_of_pos hp.epsilon_pos]
      exact add_le_add hbase (mul_le_mul_of_nonneg_left hd' hp.epsilon_pos.le)
    _ = _ := by ring

/-- This is the full polynomial endpoint-zero remainder divided by
epsilon, not only its values at the four source corners. -/
theorem velocityReceiverBoundary_divided_remainder_uniform (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ (hp : Positive alpha p), p.epsilon ≤ 1/4 →
      ∀ x v : PlanarState k alpha, ∀ c : ℝ, ∀ e : Fin 4,
        coefficientSq (p.epsilon⁻¹ • lineEndpointRemainder hk
          (velocityReceiverBoundaryPolynomial hk strip hp x v c e)) ≤
            C*p.epsilon^2*velocityInputSq (x,v,c) := by
  obtain ⟨A,hA,hpoint⟩ := velocityReceiverBoundary_firstOrder_uniform hk strip alpha u eta
  obtain ⟨B,hB,hcoeff⟩ := lineCoefficientSq_of_uniform_value_bound k
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  refine ⟨4*B*A^2,by nlinarith [sq_nonneg (A-1)],?_⟩
  intro p hu heta hp he x v c e
  let f := velocityReceiverBoundaryPolynomial hk strip hp x v c e
  let I := velocityInputSq (x,v,c)
  let M := A*p.epsilon^2*Real.sqrt I
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hwhole (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |lineValue (lineEndpointRemainder hk f) t| ≤ 2*M := by
    apply lineEndpointRemainder_bound hk f
      (velocityReceiverBoundaryAffineValue hk p x v c e 0)
      (velocityReceiverBoundaryAffineValue hk p x v c e 1) M hM
    · intro s hs
      have h := hpoint p hu heta hp he x v c e s hs
      simpa only [velocityReceiverBoundaryFirstOrder,lineEndpointAffine_value,f,M,I] using h
    · exact ht
  have hc := hcoeff (lineEndpointRemainder hk f) (2*M) (by linarith) hwhole
  have hscale := mul_le_mul_of_nonneg_left hc (sq_nonneg p.epsilon⁻¹)
  have hI : 0 ≤ I := velocityInputSq_nonnegative _
  calc
    _ = (p.epsilon⁻¹)^2*coefficientSq (lineEndpointRemainder hk f) := by
      rw [coefficientSq_smul]
    _ ≤ (p.epsilon⁻¹)^2*(B*(2*M)^2) := hscale
    _ = (4*B*A^2)*p.epsilon^2*velocityInputSq (x,v,c) := by
      dsimp [M]
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hI]
      field_simp [hp.epsilon_pos.ne']
      ring

theorem receiverCornerRemainder_exterior_formula (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : ReceiverFields k alpha p) (e : Fin 4) :
    receiverExteriorTrace k alpha p (receiverCornerRemainder hk hsg U) e=
      lineEndpointRemainder hk (receiverExteriorTrace k alpha p U e) := by
  change receiverExteriorTrace k alpha p
    (U-receiverCornerRepresentative hk hsg (receiverCornerData U)) e=_
  rw [map_sub (receiverExteriorTrace k alpha p) U _,Pi.sub_apply,
    receiverCornerRepresentative_exterior,lineEndpointRemainder,
    receiverExteriorTrace_corner hsg U e]
  rfl

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- Whole physical interface agreement with the original retained owner. -/
theorem receiverRestriction_exterior_retained
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (U : R.geometry.Gauge R.traceGeometry k) (e : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    lineValue (receiverExteriorTrace k alpha p (R.receiverRestriction k U) e) t=
      (U.val.val (R.frameIndex (retainedFrameIndex (receiverBoundaryOwner e)))).val
        (receiverSourceEdgePoint alpha p e t) := by
  rw [receiverExteriorTrace_value]
  apply U.val.property
  · rw [R.frameCells_eq]
    exact receiverExterior_owner_contains hsg e _
      (receiverSourceEdgePoint_mem_boundaryFace alpha p e t ht)
  · rw [R.frameCells_eq]
    exact receiverSourceEdgePoint_mem_owner alpha p e t ht

theorem normalizedVelocityTrial_receiver_exterior (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    receiverExteriorTrace k alpha p
      (R.receiverRestriction k (R.normalizedVelocityTrial hk strip he hsg x v c)) e=
        velocityReceiverBoundaryPolynomial hk strip R.positive
          (shortScaleInv p.u x) (shortScaleInv p.u v) c e := by
  apply linePolynomial_eq_of_Icc
  intro t ht
  rw [R.receiverRestriction_exterior_retained hsg _ e t ht,
    velocityReceiverBoundaryPolynomial_value]
  change ((velocityTrialFrame hk strip R.positive hsg
      (shortScaleInv p.u x) (shortScaleInv p.u v) c).val
        (R.frameIndex.symm (R.frameIndex (retainedFrameIndex (receiverBoundaryOwner e))))).val _=_
  rw [R.frameIndex.symm_apply_apply,velocityTrialFrame_retained hk strip R.positive he]

theorem normalizedVelocityTrial_receiver_corner_remainder (strip : FullStripLift k)
    (he : p.epsilon ≤ 1/4) (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (x v : PlanarState k alpha) (c : ℝ) (e : Fin 4) :
    receiverExteriorTrace k alpha p
      (receiverCornerRemainder hk hsg
        (R.receiverRestriction k (R.normalizedVelocityTrial hk strip he hsg x v c))) e=
      lineEndpointRemainder hk (velocityReceiverBoundaryPolynomial hk strip R.positive
        (shortScaleInv p.u x) (shortScaleInv p.u v) c e) := by
  rw [receiverCornerRemainder_exterior_formula,
    R.normalizedVelocityTrial_receiver_exterior hk strip he hsg x v c e]

end PhysicalModel

/-- The same actual normalized trial inherits the whole divided
boundary bound. The inverse short scale is paid at fixed u beforehand. -/
theorem normalizedVelocityTrial_receiver_remainder_uniform (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ (R : PhysicalModel alpha p) (he : p.epsilon ≤ 1/4)
        (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon),
      ∀ x v : PlanarState k alpha, ∀ c : ℝ, ∀ e : Fin 4,
        coefficientSq (p.epsilon⁻¹ • receiverExteriorTrace k alpha p
          (receiverCornerRemainder hk hsg
            (R.receiverRestriction k (R.normalizedVelocityTrial hk strip he hsg x v c))) e) ≤
          C*p.epsilon^2*velocityInputSq (x,v,c) := by
  obtain ⟨A,hA,hbound⟩ := velocityReceiverBoundary_divided_remainder_uniform hk strip alpha u eta
  obtain ⟨B,hB,hscale⟩ := velocityInputSq_shortScaleInv_bound (k := k) (alpha := alpha) u
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  refine ⟨A*B,by nlinarith,?_⟩
  intro p hu heta R he hsg x v c e
  rw [R.normalizedVelocityTrial_receiver_corner_remainder hk strip he hsg x v c e]
  have h := hbound p hu heta R.positive he (shortScaleInv p.u x) (shortScaleInv p.u v) c e
  have hs : velocityInputSq (shortScaleInv p.u x,shortScaleInv p.u v,c) ≤
      B*velocityInputSq (x,v,c) := by simpa only [hu] using hscale x v c
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg hA0 (sq_nonneg p.epsilon))
    simpa only [mul_assoc,mul_comm B (p.epsilon^2),mul_left_comm] using hh)

end RitzPk.Completion.Planar
