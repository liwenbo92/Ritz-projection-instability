import RitzPk.Completion.Planar.PhysicalCapWeights
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

@[simp] theorem trial_lineL2Action_apply (q r : totalDegreeSpace 1 k) :
    lineL2Action k q r = lineL2Pair q r := rfl

def trialShortAffineLinear (hk : 0 < k) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k where
  toFun := trialShortAffine hk
  map_add' x y := by
    unfold trialShortAffine
    change lineEndpointAffine hk (lineValue x.1.val 1+lineValue y.1.val 1)
      ((lineValue x.1.val 0+lineValue y.1.val 0)-
        (lineValue x.2.1.val 0+lineValue y.2.1.val 0)) = _
    rw [show (lineValue x.1.val 0+lineValue y.1.val 0)-
        (lineValue x.2.1.val 0+lineValue y.2.1.val 0) =
        (lineValue x.1.val 0-lineValue x.2.1.val 0)+
        (lineValue y.1.val 0-lineValue y.2.1.val 0) by ring,
      lineEndpointAffine_add]
  map_smul' a x := by
    unfold trialShortAffine
    change lineEndpointAffine hk (a*lineValue x.1.val 1)
      (a*lineValue x.1.val 0-a*lineValue x.2.1.val 0) = _
    rw [← mul_sub,lineEndpointAffine_smul,RingHom.id_apply]

def trialLongMismatchLinear (hk : 0 < k) (alpha xi a : ℝ)
    (L : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  -L+(lineEulerLinear hk).comp L-a • (lineDerivativeLinear k).comp L+
    (lineConstantLinear k).comp (xi • (lineEval k 0).comp
      ((lineDerivativeLinear k).comp (stateBlockLinear k alpha 0)))

@[simp] theorem trialLongMismatchLinear_apply (hk : 0 < k) (xi a : ℝ)
    (L : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k) (x : PlanarState k alpha) :
    trialLongMismatchLinear hk alpha xi a L x = trialLongMismatch hk xi a x.1.val (L x) := rfl

def trialCommonBaseLinear (alpha : ℝ) : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (lineConstantLinear k).comp ((1-alpha) • (lineEval k alpha).comp
    ((lineDerivativeLinear k).comp (stateBlockLinear k alpha 0)))

/-- Affine eta dependence is written using fixed maps. This preserves
the exact gauged generator and its separate common physical constant. -/
def trialShortRegularLinear (hk : 0 < k) (alpha eta a : ℝ) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  (trialShortAffineLinear hk alpha).comp (physicalTrialGenerator hk alpha 0)+
    eta • (trialShortAffineLinear hk alpha).comp
      ((LinearMap.snd ℝ (PlanarState k alpha) (PlanarState k alpha)).comp
        (physicalTrialPairChange hk alpha))+
    eta • trialCommonBaseLinear alpha+
    (lineEulerLinear hk).comp (trialShortAffineLinear hk alpha)-
    a • (lineDerivativeLinear k).comp (trialShortAffineLinear hk alpha)

theorem trialShortRegularLinear_apply (hk : 0 < k) (eta a : ℝ) (x : PlanarState k alpha) :
    trialShortRegularLinear hk alpha eta a x = trialShortRegularMismatch hk eta a x := by
  have hg := congrArg (trialShortAffineLinear hk alpha) (physicalTrialGenerator_affine hk eta x)
  simp only [map_add,map_smul] at hg
  have hc : eta • trialCommonBaseLinear alpha x =
      lineConstant k (physicalTrialCommonVelocity alpha eta x.1.val) := by
    apply lineValue_injective
    funext t
    change eta*((1-alpha)*lineValue (lineDerivative x.1.val) alpha) =
      (physicalTrialCenter alpha eta-alpha)*lineValue (lineDerivative x.1.val) alpha
    unfold physicalTrialCenter
    ring
  change (trialShortAffineLinear hk alpha (physicalTrialGenerator hk alpha 0 x)+
    eta • trialShortAffineLinear hk alpha
      (physicalTrialGenerator hk alpha 1 x-physicalTrialGenerator hk alpha 0 x))+
    eta • trialCommonBaseLinear alpha x+lineEuler hk (trialShortAffine hk x)-
    a • lineDerivative (trialShortAffine hk x) = _
  rw [← hg,hc]
  rfl

def trialShortBubbleLinear (hk : 0 < k) (alpha a : ℝ) :
    PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k :=
  -(stateBlockLinear k alpha 3)+(lineEulerLinear hk).comp (stateBlockLinear k alpha 3)-
    a • (lineDerivativeLinear k).comp (stateBlockLinear k alpha 3)

@[simp] theorem trialShortBubbleLinear_apply (hk : 0 < k) (a : ℝ) (x : PlanarState k alpha) :
    trialShortBubbleLinear hk alpha a x = trialShortBubbleMismatch hk a x := rfl

def trialExtendedR (u : ℝ) : ℝ := RitzPk.PlanarGeometry.s u+u
def trialExtendedN (alpha : ℝ) (v : ℝ × ℝ) : ℝ :=
  alpha+(1-alpha)*v.2*(1-trialExtendedR v.1)
def trialExtendedLU (v : ℝ × ℝ) : ℝ := 1+(trialExtendedR v.1)^2
def trialExtendedAU (alpha : ℝ) (v : ℝ × ℝ) : ℝ :=
  v.1*((1-alpha)*v.2+trialExtendedR v.1*physicalTrialCenter alpha v.2)/trialExtendedLU v
def trialExtendedAV (alpha : ℝ) (v : ℝ × ℝ) : ℝ :=
  -3*v.1*(4-alpha-4*(1-alpha)*v.2)/(10*(1-v.1))
def trialExtendedAB (alpha : ℝ) (v : ℝ × ℝ) : ℝ := (1-alpha)*v.2
def trialExtendedHB (alpha : ℝ) (v : ℝ × ℝ) : ℝ := (1-alpha)*(1-v.2)

def trialParameterRectangle (alpha : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (1/8) ×ˢ Icc 0 (physicalCapEtaWindow alpha)

theorem trialParameterRectangle_compact : IsCompact (trialParameterRectangle alpha) :=
  isCompact_Icc.prod isCompact_Icc

theorem trialExtended_denominators (ha : 0 < alpha) (ha' : alpha < 2/3)
    (v : ℝ × ℝ) (hv : v ∈ trialParameterRectangle alpha) :
    0 < trialExtendedLU v ∧ 0 < trialExtendedN alpha v ∧
    0 < 1-v.1 ∧ 0 < physicalLongHeightFactor alpha v.2 ∧ 0 < trialExtendedHB alpha v := by
  rcases hv with ⟨hu,heta⟩
  have hd : 0 < 1-alpha := by linarith
  have hR : trialExtendedR v.1 ≤ 1 := by
    unfold trialExtendedR RitzPk.PlanarGeometry.s
    linarith [hu.2]
  have hN0 := mul_nonneg (mul_nonneg hd.le heta.1) (sub_nonneg.mpr hR)
  have hm := physicalLongHeightFactor_lower ha' v.2 heta.2
  have he : v.2 ≤ 1/2 := heta.2.trans (min_le_left _ _)
  refine ⟨by unfold trialExtendedLU; positivity,?_,by linarith [hu.2],?_,?_⟩
  · unfold trialExtendedN
    linarith
  · linarith
  · exact mul_pos hd (by linarith)

/-- A regular extension of the exact seven-term normalized expression.
It is defined at u=eta=0 without introducing a new physical model there. -/
def trialExtendedAction (hk : 0 < k) (alpha : ℝ) (v : ℝ × ℝ) :
    RealAction (PlanarState k alpha) :=
  (v.1*(1-alpha)*v.2) • pullAction (lineL2Action k)
      ((lineDerivativeLinear k).comp (stateBlockLinear k alpha 0))+
  (v.1*(v.1*trialExtendedN alpha v/trialExtendedLU v)) • pullAction (lineL2Action k)
      ((lineDerivativeLinear k).comp (stateBlockLinear k alpha 2))+
  (trialExtendedLU v/trialExtendedN alpha v) • pullAction (stripAction k)
      (trialLongMismatchLinear hk alpha (physicalTrialCenter alpha v.2)
        (trialExtendedAU alpha v) (stateBlockLinear k alpha 2))+
  (v.1*(9*v.1*physicalLongHeightFactor alpha v.2/(10*(1-v.1)))) • pullAction (lineL2Action k)
      ((lineDerivativeLinear k).comp (stateBlockLinear k alpha 2-stateBlockLinear k alpha 1))+
  (10*(1-v.1)/(9*physicalLongHeightFactor alpha v.2)) • pullAction (stripAction k)
      (trialLongMismatchLinear hk alpha (physicalTrialCenter alpha v.2)
        (trialExtendedAV alpha v) (stateBlockLinear k alpha 2-stateBlockLinear k alpha 1))+
  trialExtendedHB alpha v • pullAction (lineL2Action k)
      (Real.sqrt v.1 • (lineDerivativeLinear k).comp (trialShortAffineLinear hk alpha)+
        (lineDerivativeLinear k).comp (stateBlockLinear k alpha 3))+
  (trialExtendedHB alpha v)⁻¹ • pullAction (stripAction k)
      (Real.sqrt v.1 • trialShortRegularLinear hk alpha v.2 (trialExtendedAB alpha v)+
        trialShortBubbleLinear hk alpha (trialExtendedAB alpha v))

theorem trialExtendedAction_eq_physical (hk : 0 < k) {p : Parameters}
    (hp : Positive alpha p) (x : PlanarState k alpha) :
    trialExtendedAction hk alpha (p.u,p.eta) x x = normalizedPhysicalTrialLeadingCost hk p x := by
  rw [normalizedPhysicalTrialLeadingCost_formula hk hp]
  rw [physical_normal_weight_U hp,physical_normal_weight_V hp]
  simp only [trialExtendedAction,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    pullAction_apply,LinearMap.comp_apply,LinearMap.sub_apply,trialLongMismatchLinear_apply,
    trialShortRegularLinear_apply,trialShortBubbleLinear_apply,stripAction_apply,trial_lineL2Action_apply,
    physicalEdgeHeight_formula hp,physicalEdgeCenter_formula hp]
  rw [mul_assoc p.u (1-alpha) p.eta]
  rfl

/-- Continuity concerns scalar matrix entries in the fixed complete
state basis. No topology or norm is imposed on the original state type. -/
theorem trialExtendedAction_continuousOn (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) (x y : PlanarState k alpha) :
    ContinuousOn (fun v => trialExtendedAction hk alpha v x y) (trialParameterRectangle alpha) := by
  have hL : ContinuousOn trialExtendedLU (trialParameterRectangle alpha) := by
    unfold trialExtendedLU trialExtendedR RitzPk.PlanarGeometry.s
    fun_prop
  have hN : ContinuousOn (trialExtendedN alpha) (trialParameterRectangle alpha) := by
    unfold trialExtendedN trialExtendedR RitzPk.PlanarGeometry.s
    fun_prop
  have hM : ContinuousOn (fun v : ℝ × ℝ => physicalLongHeightFactor alpha v.2)
      (trialParameterRectangle alpha) := by
    unfold physicalLongHeightFactor
    fun_prop
  have hB : ContinuousOn (trialExtendedHB alpha) (trialParameterRectangle alpha) := by
    unfold trialExtendedHB
    fun_prop
  have hU : ContinuousOn (fun v : ℝ × ℝ => 1-v.1) (trialParameterRectangle alpha) := by fun_prop
  have hLU (v : ℝ × ℝ) (hv : v ∈ trialParameterRectangle alpha) :=
    (trialExtended_denominators ha ha' v hv).1.ne'
  have hNN (v : ℝ × ℝ) (hv : v ∈ trialParameterRectangle alpha) :=
    (trialExtended_denominators ha ha' v hv).2.1.ne'
  have hUU (v : ℝ × ℝ) (hv : v ∈ trialParameterRectangle alpha) :=
    (trialExtended_denominators ha ha' v hv).2.2.1.ne'
  have hMM (v : ℝ × ℝ) (hv : v ∈ trialParameterRectangle alpha) :=
    (trialExtended_denominators ha ha' v hv).2.2.2.1.ne'
  have hBB (v : ℝ × ℝ) (hv : v ∈ trialParameterRectangle alpha) :=
    (trialExtended_denominators ha ha' v hv).2.2.2.2.ne'
  have hAU : ContinuousOn (trialExtendedAU alpha) (trialParameterRectangle alpha) := by
    unfold trialExtendedAU
    refine ContinuousOn.div ?_ hL hLU
    unfold trialExtendedR physicalTrialCenter RitzPk.PlanarGeometry.s
    fun_prop
  have hAV : ContinuousOn (trialExtendedAV alpha) (trialParameterRectangle alpha) := by
    unfold trialExtendedAV
    refine ContinuousOn.div ?_ (continuousOn_const.mul hU) ?_
    · fun_prop
    · exact fun v hv => mul_ne_zero (by norm_num) (hUU v hv)
  have hAB : ContinuousOn (trialExtendedAB alpha) (trialParameterRectangle alpha) := by
    unfold trialExtendedAB
    fun_prop
  have hxi : ContinuousOn (fun v : ℝ × ℝ => physicalTrialCenter alpha v.2)
      (trialParameterRectangle alpha) := by unfold physicalTrialCenter; fun_prop
  have hpull (A : RealAction (totalDegreeSpace 1 k))
      (L : ℝ × ℝ → PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k)
      (hL : ∀ z, ContinuousOn (fun v => L v z) (trialParameterRectangle alpha)) :
      ContinuousOn (fun v => pullAction A (L v) x y) (trialParameterRectangle alpha) := by
    letI : FiniteDimensional ℝ (totalDegreeSpace 1 k) := totalDegreeSpace_finiteDimensional 1 k
    letI : IsModuleTopology ℝ (totalDegreeSpace 1 k) :=
      isModuleTopologyOfFiniteDimensional
    exact (IsModuleTopology.continuous_bilinear_of_finite_left A).comp_continuousOn
      ((hL x).prodMk (hL y))
  simp only [trialExtendedAction,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  repeat' apply ContinuousOn.add
  all_goals apply ContinuousOn.mul
  · fun_prop
  · exact continuousOn_const
  · exact continuousOn_fst.mul ((continuousOn_fst.mul hN).div hL hLU)
  · exact continuousOn_const
  · exact hL.div hN hNN
  · apply hpull
    intro z
    simp only [trialLongMismatchLinear,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,map_smul]
    fun_prop
  · exact continuousOn_fst.mul (((continuousOn_const.mul continuousOn_fst).mul hM).div
      (continuousOn_const.mul hU) (fun v hv => mul_ne_zero (by norm_num) (hUU v hv)))
  · exact continuousOn_const
  · exact (continuousOn_const.mul hU).div (continuousOn_const.mul hM)
      (fun v hv => mul_ne_zero (by norm_num) (hMM v hv))
  · apply hpull
    intro z
    simp only [trialLongMismatchLinear,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,map_smul]
    fun_prop
  · exact hB
  · apply hpull
    intro z
    simp only [LinearMap.add_apply,LinearMap.smul_apply]
    fun_prop
  · exact hB.inv₀ hBB
  · apply hpull
    intro z
    simp only [trialShortRegularLinear,trialShortBubbleLinear,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply]
    fun_prop

theorem action_domination_compact {X Z : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [TopologicalSpace Z] {S : Set Z}
    (hcompact : IsCompact S) (L : RealAction X) (hLs : actionSymmetric L)
    (hLp : actionPositive L) (D : Z → RealAction X)
    (hD : ∀ x y, ContinuousOn (fun v => D v x y) S) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v ∈ S, ∀ x : X, D v x x ≤ C*L x x := by
  let b := Module.finBasis ℝ X
  have hcont : ContinuousOn
      (fun v => ∑ i, ∑ j, |D v (b i) (b j)|)
      S := by
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro j hj
    exact (hD (b i) (b j)).abs
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  let delta : ℝ := |M|+1
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have he (v : Z) (hv : v ∈ S)
      (i j : Fin (Module.finrank ℝ X)) :
      |D v (b i) (b j)| ≤ delta := by
    have h1 := Finset.single_le_sum
      (fun l (_ : l ∈ Finset.univ) => abs_nonneg (D v (b i) (b l)))
      (Finset.mem_univ j)
    have h2 := Finset.single_le_sum
      (fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg
        (fun a (_ : a ∈ Finset.univ) => abs_nonneg (D v (b l) (b a))))
      (Finset.mem_univ i)
    have hm := hM v hv
    have hsum : 0 ≤ ∑ i, ∑ j, |D v (b i) (b j)| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hsum] at hm
    dsimp [delta]
    linarith [le_abs_self M]
  let C := delta*coordinateTotal b L hLp+1
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [mul_pos hdelta
      (coordinateTotal_pos b L hLp)]
  refine ⟨C,hC,?_⟩
  intro v hv x
  have hb := action_basis_bound b L hLp
    hLs (D v) delta hdelta.le (he v hv) x
  have hpos := actionPositive_psd L hLp x
  dsimp [C]
  nlinarith

/-- Uniform domination of this explicitly given action family. The
compact set is a parameter rectangle, not a set of unknown physical caps. -/
theorem trialExtendedAction_bound (hk : 0 < k) (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v ∈ trialParameterRectangle alpha, ∀ x : PlanarState k alpha,
      trialExtendedAction hk alpha v x x ≤ C*physicalTrialStorage k alpha x x := by
  exact action_domination_compact (X := PlanarState k alpha)
    (trialParameterRectangle_compact (alpha := alpha))
    (physicalTrialStorage k alpha) physicalTrialStorage_symmetric physicalTrialStorage_positive
    (trialExtendedAction hk alpha) (trialExtendedAction_continuousOn hk ha ha')

/-- The genuine uniform leading-trial estimate, with the inherited
normalization and all polynomial modes. The bound is independent of
u,eta,zeta,epsilon within the stated positive ordered window. -/
theorem normalizedPhysicalTrialLeadingCost_bound (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
      p.eta ≤ physicalCapEtaWindow alpha → ∀ x : PlanarState k alpha,
      normalizedPhysicalTrialLeadingCost hk p x ≤ C*physicalTrialStorage k alpha x x := by
  obtain ⟨C,hC,hbound⟩ := trialExtendedAction_bound hk ha ha'
  refine ⟨C,hC,?_⟩
  intro p hp heta x
  rw [← trialExtendedAction_eq_physical hk hp]
  exact hbound (p.u,p.eta) ⟨⟨hp.u_pos.le,hp.u_lt.le⟩,⟨hp.eta_pos.le,heta⟩⟩ x

theorem physicalLeadingSupersolution_exists (hk : 0 < k)
    (ha : 0 < alpha) (ha' : alpha < 2/3) :
    ∃ V : RealAction (PlanarState k alpha), actionSymmetric V ∧ actionPositive V ∧
      ∃ margin : ℝ, 0 < margin ∧ ∀ p : Parameters, ∀ hp : Positive alpha p,
        p.eta ≤ physicalCapEtaWindow alpha → ∀ x : PlanarState k alpha,
        normalizedPhysicalTrialLeadingCost hk p x+
          2*V x (physicalTrialGenerator hk alpha p.eta x) ≤ -margin*stateSq x := by
  obtain ⟨C,hC,hcost⟩ := normalizedPhysicalTrialLeadingCost_bound hk ha ha'
  obtain ⟨margin,hmargin,hfloor⟩ := physicalTrialStorage_coercive (k := k) (alpha := alpha)
  have hC0 : 0 < C+1 := by linarith
  let V : RealAction (PlanarState k alpha) := (C+1) • physicalTrialStorage k alpha
  have hVs : actionSymmetric V := actionSymmetric_smul _ physicalTrialStorage_symmetric _
  have hVp : actionPositive V := by
    intro x hx
    change 0 < (C+1)*physicalTrialStorage k alpha x x
    exact mul_pos hC0 (physicalTrialStorage_positive x hx)
  refine ⟨V,hVs,hVp,margin,hmargin,?_⟩
  intro p hp heta x
  have he : p.eta ≤ 1 := (heta.trans (min_le_left _ _)).trans (by norm_num)
  have hdec := physicalTrialStorage_dissipation hk ha.le (by linarith) p.eta hp.eta_pos.le he x
  have hscaled := mul_le_mul_of_nonneg_left hdec hC0.le
  have htrial := hcost p hp heta x
  have hnorm := hfloor x
  change normalizedPhysicalTrialLeadingCost hk p x+
    2*((C+1)*physicalTrialStorage k alpha x (physicalTrialGenerator hk alpha p.eta x)) ≤
      -margin*stateSq x
  nlinarith

end RitzPk.Completion.Planar
