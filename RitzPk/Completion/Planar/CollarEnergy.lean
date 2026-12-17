import RitzPk.Completion.Planar.CollarAffine

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical Matrix

def stripDirectionT : E 2 := stripPoint 1 0
def stripDirectionR : E 2 := stripPoint 0 1

def stripDerivativeT (f : E 2 → ℝ) : E 2 → ℝ := directional stripDirectionT f
def stripDerivativeR (f : E 2 → ℝ) : E 2 → ℝ := directional stripDirectionR f

theorem plane_fderiv_apply (f : E 2 → ℝ) (x : E 2) (a b : ℝ) :
    fderiv ℝ f x (stripPoint a b) =
      a*stripDerivativeT f x+b*stripDerivativeR f x := by
  have he : stripPoint a b=a • stripDirectionT+b • stripDirectionR := by
    ext i
    fin_cases i <;> simp [stripPoint,stripDirectionT,stripDirectionR,PiLp.add_apply,PiLp.smul_apply]
  rw [he,map_add,map_smul,map_smul]
  rfl

theorem plane_inner (x y : E 2) : inner ℝ x y=x 0*y 0+x 1*y 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Fin.sum_univ_two]
  ring

theorem plane_gradient_zero (f : E 2 → ℝ) (x : E 2) :
    gradient f x 0=stripDerivativeT f x := by
  have he : inner ℝ (gradient f x) stripDirectionT=gradient f x 0 := by
    rw [plane_inner]
    change gradient f x 0 * 1 + gradient f x 1 * 0 = _
    ring
  rw [← he,inner_gradient_left]
  rfl

theorem plane_gradient_one (f : E 2 → ℝ) (x : E 2) :
    gradient f x 1=stripDerivativeR f x := by
  have he : inner ℝ (gradient f x) stripDirectionR=gradient f x 1 := by
    rw [plane_inner]
    change gradient f x 0 * 0 + gradient f x 1 * 1 = _
    ring
  rw [← he,inner_gradient_left]
  rfl

theorem planeColumns_det (u v : E 2) : LinearMap.det (planeColumns u v)=planeCross u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hm (i j : Fin 2) : LinearMap.toMatrix b b (planeColumns u v) i j=
      if j=0 then u i else v i := by
    rw [LinearMap.toMatrix_apply]
    simp only [b,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,OrthonormalBasis.coe_toBasis]
    fin_cases j <;> simp [planeColumns,EuclideanSpace.basisFun_apply,PiLp.add_apply,PiLp.smul_apply]
  rw [← LinearMap.det_toMatrix b,Matrix.det_fin_two]
  simp [hm,planeCross]
  ring

theorem collarCellLinear_det (edge D : E 2) (epsilon : ℝ) (i : Fin 2) :
    LinearMap.det (collarCellLinear edge D epsilon i)=
      (if i=0 then epsilon else epsilon*(1-epsilon))*planeCross edge D := by
  rw [collarCellLinear,planeColumns_det,collarColumns_cross]

theorem stripCell_isCompact (i : Fin 2) : IsCompact (stripCell i) := by
  fin_cases i
  · change IsCompact (stripCell 0)
    rw [stripCell_zero_eq_recovered]
    exact RitzPk.Strip.lower_compact
  · change IsCompact (stripCell 1)
    rw [stripCell_one_eq_recovered]
    exact RitzPk.Strip.upper_compact

theorem collarCellMap_hasFDerivAt (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) (x : E 2) :
    HasFDerivAt (collarCellMap A edge D epsilon i)
      (collarCellLinear edge D epsilon i).toContinuousLinearMap x := by
  exact ((collarCellLinear edge D epsilon i).toContinuousLinearMap.hasFDerivAt).const_add (collarOrigin A edge epsilon i)

theorem collarCellInverse_hasFDerivAt (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) (x : E 2) :
    HasFDerivAt (collarCellInverse A edge D epsilon i)
      (planeCoordinates (collarColumnT edge epsilon i)
        (collarColumnR edge D epsilon i)).toContinuousLinearMap x := by
  let L := (planeCoordinates (collarColumnT edge epsilon i)
    (collarColumnR edge D epsilon i)).toContinuousLinearMap
  have he : (collarCellInverse A edge D epsilon i : E 2 → E 2)=
      fun y => L y-L (collarOrigin A edge epsilon i) := by
    funext y
    change planeCoordinates _ _ (y-collarOrigin A edge epsilon i)=_
    rw [map_sub]
    rfl
  rw [he]
  exact L.hasFDerivAt.sub_const _

/-- Physical Lebesgue change of variables, valid for either orientation. -/
theorem collarCell_integral_image (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2)
    {S : Set (E 2)} (hS : MeasurableSet S) (f : E 2 → ℝ) :
    (∫ x in collarCellMap A edge D epsilon i '' S, f x)=
      |LinearMap.det (collarCellLinear edge D epsilon i)| *
        ∫ x in S, f (collarCellMap A edge D epsilon i x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => (collarCellMap_hasFDerivAt A edge D epsilon i x).hasFDerivWithinAt)
    (collarCellMap_injective A edge D hED he he' i).injOn f
  simpa only [smul_eq_mul,integral_const_mul] using! h

def collarPullback (A edge D : E 2) (epsilon : ℝ) (i : Fin 2)
    (f : E 2 → ℝ) : E 2 → ℝ := fun y => f (collarCellInverse A edge D epsilon i y)

theorem collarPullback_fderiv_at_map (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2)
    {f : E 2 → ℝ} (hf : Differentiable ℝ f) (x : E 2) :
    fderiv ℝ (collarPullback A edge D epsilon i f) (collarCellMap A edge D epsilon i x)=
      (fderiv ℝ f x).comp
        (planeCoordinates (collarColumnT edge epsilon i)
          (collarColumnR edge D epsilon i)).toContinuousLinearMap := by
  have h := (hf (collarCellInverse A edge D epsilon i (collarCellMap A edge D epsilon i x))).hasFDerivAt.comp (collarCellMap A edge D epsilon i x)
      (collarCellInverse_hasFDerivAt A edge D epsilon i (collarCellMap A edge D epsilon i x))
  rw [collarCellInverse_map A edge D hED he he'] at h
  exact h.fderiv

/-- The cofactor formula uses the complete derivatives of f. -/
theorem collarPullback_gradient_zero (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2)
    {f : E 2 → ℝ} (hf : Differentiable ℝ f) (x : E 2) :
    gradient (collarPullback A edge D epsilon i f) (collarCellMap A edge D epsilon i x) 0=
      ((collarColumnR edge D epsilon i) 1*stripDerivativeT f x-
        (collarColumnT edge epsilon i) 1*stripDerivativeR f x)/
        planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i) := by
  rw [plane_gradient_zero]
  unfold stripDerivativeT directional
  rw [collarPullback_fderiv_at_map A edge D hED he he' i hf x]
  change fderiv ℝ f x (stripPoint
    (planeCross stripDirectionT (collarColumnR edge D epsilon i)/_)
    (planeCross (collarColumnT edge epsilon i) stripDirectionT/_)) = _
  rw [plane_fderiv_apply]
  simp only [planeCross,show stripDirectionT 0 = 1 by rfl,
    show stripDirectionT 1 = 0 by rfl,one_mul,zero_mul,sub_zero,zero_sub]
  dsimp only [stripDerivativeT,stripDerivativeR,directional]
  ring

theorem collarPullback_gradient_one (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2)
    {f : E 2 → ℝ} (hf : Differentiable ℝ f) (x : E 2) :
    gradient (collarPullback A edge D epsilon i f) (collarCellMap A edge D epsilon i x) 1=
      ((collarColumnT edge epsilon i) 0*stripDerivativeR f x-
        (collarColumnR edge D epsilon i) 0*stripDerivativeT f x)/
        planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i) := by
  rw [plane_gradient_one]
  unfold stripDerivativeR directional
  rw [collarPullback_fderiv_at_map A edge D hED he he' i hf x]
  change fderiv ℝ f x (stripPoint
    (planeCross stripDirectionR (collarColumnR edge D epsilon i)/_)
    (planeCross (collarColumnT edge epsilon i) stripDirectionR/_)) = _
  rw [plane_fderiv_apply]
  simp only [planeCross,show stripDirectionR 0 = 0 by rfl,
    show stripDirectionR 1 = 1 by rfl,one_mul,zero_mul,sub_zero,zero_sub]
  dsimp only [stripDerivativeT,stripDerivativeR,directional]
  ring

def collarCofactorDensity (edge D : E 2) (epsilon : ℝ) (i : Fin 2)
    (f : E 2 → ℝ) (x : E 2) : ℝ :=
  (((collarColumnR edge D epsilon i) 1*stripDerivativeT f x-
      (collarColumnT edge epsilon i) 1*stripDerivativeR f x)/
      planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i))^2+
  (((collarColumnT edge epsilon i) 0*stripDerivativeR f x-
      (collarColumnR edge D epsilon i) 0*stripDerivativeT f x)/
      planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i))^2

theorem collarPullback_energy_density (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2)
    {f : E 2 → ℝ} (hf : Differentiable ℝ f) (x : E 2) :
    inner ℝ (gradient (collarPullback A edge D epsilon i f)
      (collarCellMap A edge D epsilon i x))
      (gradient (collarPullback A edge D epsilon i f) (collarCellMap A edge D epsilon i x))=
        collarCofactorDensity edge D epsilon i f x := by
  rw [plane_inner,collarPullback_gradient_zero A edge D hED he he' i hf,
    collarPullback_gradient_one A edge D hED he he' i hf]
  simp only [collarCofactorDensity,pow_two]

/-- Exact complete physical energy, summed over the actual two image
cells. Closed shared faces cause no extra term in Lebesgue volume. -/
theorem physicalCollarTransport_energy {k : ℕ}
    (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (U : StripField k) :
    matchedEnergy (physicalCollarTransport A edge D hED he he' U)
      (physicalCollarTransport A edge D hED he he' U)=
      ∑ i : Fin 2, |LinearMap.det (collarCellLinear edge D epsilon i)| *
        ∫ x in stripCell i, collarCofactorDensity edge D epsilon i (U.val i).val x := by
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ x in physicalCollarCell A edge D epsilon i,
    inner ℝ (gradient (collarPullback A edge D epsilon i (U.val i).val) x)
      (gradient (collarPullback A edge D epsilon i (U.val i).val) x)) = _
  rw [physicalCollarCell,collarCell_integral_image A edge D hED he he' i
    (stripCell_isCompact i).measurableSet]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => collarPullback_energy_density A edge D hED he he' i
    ((totalDegree_contDiff (U.val i).property).differentiable (by simp)) x

theorem stripDerivativeT_base {k : ℕ} (p : totalDegreeSpace 1 k) (i : Fin 2) (x : E 2) :
    stripDerivativeT ((materialStripBase p).val i).val x =
      lineValue (lineDerivative p) (x 0) := by
  let L := horizontalLinear.toContinuousLinearMap
  have hp := ((totalDegree_contDiff p.property).differentiable (by simp) (L x)).hasFDerivAt
  change fderiv ℝ (p.val ∘ L) x stripDirectionT = _
  rw [(hp.comp x L.hasFDerivAt).fderiv]
  rfl

theorem stripDerivativeR_base {k : ℕ} (p : totalDegreeSpace 1 k) (i : Fin 2) (x : E 2) :
    stripDerivativeR ((materialStripBase p).val i).val x = 0 := by
  let L := horizontalLinear.toContinuousLinearMap
  have hp := ((totalDegree_contDiff p.property).differentiable (by simp) (L x)).hasFDerivAt
  change fderiv ℝ (p.val ∘ L) x stripDirectionR = 0
  rw [(hp.comp x L.hasFDerivAt).fderiv]
  change fderiv ℝ p.val (L x) 0 = 0
  exact map_zero _

theorem stripDerivativeT_trial {k : ℕ} (p : totalDegreeSpace 1 k)
    (V : StripField k) (epsilon : ℝ) (i : Fin 2) (x : E 2) :
    stripDerivativeT (((materialStripBase p+epsilon • V).val i).val) x =
      lineValue (lineDerivative p) (x 0)+epsilon*stripDerivativeT (V.val i).val x := by
  have hp := ((totalDegree_contDiff ((materialStripBase p).val i).property).differentiable (by simp))
  have hV := ((totalDegree_contDiff (V.val i).property).differentiable (by simp))
  change directional stripDirectionT
    (((materialStripBase p).val i).val+epsilon • (V.val i).val) x = _
  rw [directional_add _ hp (hV.const_smul epsilon),directional_smul _ epsilon hV]
  change stripDerivativeT ((materialStripBase p).val i).val x+
    epsilon*stripDerivativeT (V.val i).val x = _
  rw [stripDerivativeT_base]

theorem stripDerivativeR_trial {k : ℕ} (p : totalDegreeSpace 1 k)
    (V : StripField k) (epsilon : ℝ) (i : Fin 2) (x : E 2) :
    stripDerivativeR (((materialStripBase p+epsilon • V).val i).val) x =
      epsilon*stripDerivativeR (V.val i).val x := by
  have hp := ((totalDegree_contDiff ((materialStripBase p).val i).property).differentiable (by simp))
  have hV := ((totalDegree_contDiff (V.val i).property).differentiable (by simp))
  change directional stripDirectionR
    (((materialStripBase p).val i).val+epsilon • (V.val i).val) x = _
  rw [directional_add _ hp (hV.const_smul epsilon),directional_smul _ epsilon hV]
  change stripDerivativeR ((materialStripBase p).val i).val x+
    epsilon*stripDerivativeR (V.val i).val x = _
  rw [stripDerivativeR_base,zero_add]

end RitzPk.Completion.Planar
