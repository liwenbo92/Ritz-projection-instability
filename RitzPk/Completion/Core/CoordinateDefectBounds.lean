import RitzPk.Completion.Core.PolynomialNodalBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PolynomialNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def physicalNode (M : MappedMesh Ω) (i : Fin M.n) (a : BaryIndex d k) : E d :=
  (M.T i).forward (latticeNode (CompatibleNodal.referenceBasis M i) a)

theorem physicalNode_mem (M : MappedMesh Ω) (i : Fin M.n) (hk : 0<k)
    (a : BaryIndex d k) : physicalNode M i a ∈ (M.T i).cell := by
  apply (M.T i).mapsForward
  rw [← CompatibleNodal.referenceBasis_hull]
  exact latticeNode_mem _ hk a

def coordinatePolynomial (M : MappedMesh Ω) (i : Fin M.n) (t : Fin d) :
    totalDegreeSpace d k :=
  latticeLift (CompatibleNodal.referenceBasis M i) (fun a => physicalNode M i a t)

def coordinateField (M : MappedMesh Ω) (k : ℕ) (i : Fin M.n) (x : E d) : E d :=
  ∑ t : Fin d, (coordinatePolynomial (k := k) M i t).val ((M.T i).inverse x) •
    EuclideanSpace.basisFun (Fin d) ℝ t

theorem coordinateField_eq (M : MappedMesh Ω) (k : ℕ) (i : Fin M.n) (x : E d) :
    coordinateField M k i x = WithLp.toLp 2 (fun t : Fin d =>
      (coordinatePolynomial (k := k) M i t).val ((M.T i).inverse x)) := by
  ext t
  simp [coordinateField,EuclideanSpace.basisFun_apply,PiLp.single_apply,Pi.single_apply,mul_ite]

theorem coordinate_abs_le_norm (x : E d) (a : Fin d) : |x a| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (EuclideanSpace.basisFun (Fin d) ℝ a)
  simpa only [(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one a,mul_one,
    EuclideanSpace.inner_basisFun_real] using h

theorem physicalNode_coordinate_distance (M : MappedMesh Ω) (i : Fin M.n)
    (hk : 0<k) (a : BaryIndex d k) (t : Fin d) (v : Fin (d+1)) :
    |physicalNode M i a t-CompatibleNodal.physicalVertex M i v t| ≤
      diam (M.T i).cell := by
  have h := coordinate_abs_le_norm
    (physicalNode M i a-CompatibleNodal.physicalVertex M i v) t
  apply h.trans
  simpa only [dist_eq_norm] using!
    dist_le_diam_of_mem (M.T i).compactCell.isBounded
      (physicalNode_mem M i hk a) (CompatibleNodal.physicalVertex_mem M i v)

theorem coordinatePolynomial_fderiv_le
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (cardinalModel d k a) z‖ ≤ C)
    (M : MappedMesh Ω) (i : Fin M.n) (hk : 0<k)
    {r : ℝ} (hr : 0<r) (hball : r ≤ physicalInradius (M.T i).refCell)
    (t : Fin d) {x : E d} (hx : x ∈ (M.T i).refCell) :
    ‖fderiv ℝ (coordinatePolynomial (k := k) M i t).val x‖ ≤
      (Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)*
        diam (M.T i).cell := by
  let v : Fin (d+1) := ⟨0,Nat.zero_lt_succ d⟩
  rw [show (coordinatePolynomial (k := k) M i t).val =
    (latticeLift (CompatibleNodal.referenceBasis M i) (fun a => physicalNode M i a t)).val from rfl,
    latticeLift_fderiv_sub_constant _ hk _ (CompatibleNodal.physicalVertex M i v t)]
  exact latticeLift_derivative_le hC diam_nonneg bound M i hr hball _
    (fun a => physicalNode_coordinate_distance M i hk a t v) hx

theorem coordinateField_hasFDerivAt (M : MappedMesh Ω) (k : ℕ)
    (i : Fin M.n) {x : E d} (hx : DifferentiableAt ℝ (M.T i).inverse x) :
    HasFDerivAt (coordinateField M k i)
      (∑ t : Fin d,
        ((fderiv ℝ (coordinatePolynomial (k := k) M i t).val ((M.T i).inverse x)).comp
          (fderiv ℝ (M.T i).inverse x)).smulRight
            (EuclideanSpace.basisFun (Fin d) ℝ t)) x := by
  unfold coordinateField
  apply HasFDerivAt.fun_sum
  intro t _
  exact (((totalDegree_contDiff (coordinatePolynomial (k := k) M i t).property)
    |>.differentiable (by simp) ((M.T i).inverse x)).hasFDerivAt.comp x hx.hasFDerivAt)
      |>.smul_const (EuclideanSpace.basisFun (Fin d) ℝ t)

theorem coordinateField_fderiv_le
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ a : BaryIndex d k, ∀ z ∈ Icc (0 : Fin (d+1) → ℝ) 1,
      ‖fderiv ℝ (cardinalModel d k a) z‖ ≤ C)
    (M : MappedMesh Ω) (i : Fin M.n) (hk : 0<k)
    {r : ℝ} (hr : 0<r) (hball : r ≤ physicalInradius (M.T i).refCell)
    {x : E d} (hx : x ∈ (M.T i).cell)
    (hdiff : DifferentiableAt ℝ (M.T i).inverse x) :
    ‖fderiv ℝ (coordinateField M k i) x‖ ≤
      ((d : ℝ)*(Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r))*
        (diam (M.T i).cell*‖fderiv ℝ (M.T i).inverse x‖) := by
  rw [(coordinateField_hasFDerivAt M k i hdiff).fderiv]
  let A : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)
  have hterm (t : Fin d) :
      ‖((fderiv ℝ (coordinatePolynomial (k := k) M i t).val ((M.T i).inverse x)).comp
        (fderiv ℝ (M.T i).inverse x)).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ t)‖ ≤
        A*diam (M.T i).cell*‖fderiv ℝ (M.T i).inverse x‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply,
      (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,mul_one]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right
        (coordinatePolynomial_fderiv_le hC bound M i hk hr hball t ((M.T i).mapsInverse hx))
        (norm_nonneg _))
  calc
    _ ≤ ∑ t : Fin d, ‖((fderiv ℝ (coordinatePolynomial (k := k) M i t).val
        ((M.T i).inverse x)).comp (fderiv ℝ (M.T i).inverse x)).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ t)‖ := norm_sum_le _ _
    _ ≤ ∑ _t : Fin d, A*diam (M.T i).cell*‖fderiv ℝ (M.T i).inverse x‖ :=
      Finset.sum_le_sum (fun t _ => hterm t)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,A]
      ring

/-- The actual defect has a constant bound depending only on d,k,r,L.
The original inverse derivative, not an averaged inverse, occurs in the
premise. The bound holds on the whole physical cell almost everywhere. -/
theorem exists_uniform_coordinateDefect_bound (d k : ℕ) (hk : 0<k)
    {r L : ℝ} (hr : 0<r) (hL : 0<L) :
    ∃ A : ℝ, 0<A ∧ ∀ (Ω : TopologicalSpace.Opens (E d)) (R : FixedRealization Ω)
      (i : Fin R.mesh.n), r ≤ physicalInradius (R.mesh.T i).refCell →
      (∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
        diam (R.mesh.T i).cell*‖fderiv ℝ (R.mesh.T i).inverse x‖≤L) →
      ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
        ‖fderiv ℝ (coordinateField R.mesh k i) x-ContinuousLinearMap.id ℝ (E d)‖^2≤A := by
  obtain ⟨C,hC,hbound⟩ := exists_cardinalModel_bound d k
  let D : ℝ := (d : ℝ)*(Fintype.card (BaryIndex d k) : ℝ)*C*(((d+1 : ℕ) : ℝ)/r)
  have hD : 0≤D := by dsimp only [D]; positivity
  refine ⟨(D*L+1)^2,sq_pos_of_pos (by positivity),?_⟩
  intro Ω R i href hinv
  filter_upwards [hinv,CompatibleNodal.ae_inverse_differentiable R i,
    ae_restrict_mem (R.mesh.T i).compactCell.measurableSet] with x hx hdif hcell
  have hfirst := coordinateField_fderiv_le hC.le hbound R.mesh i hk hr href hcell hdif
  have hid : ‖ContinuousLinearMap.id ℝ (E d)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  have hnorm : ‖fderiv ℝ (coordinateField R.mesh k i) x-
      ContinuousLinearMap.id ℝ (E d)‖ ≤ D*L+1 := by
    exact (norm_sub_le _ _).trans (add_le_add
      (hfirst.trans (mul_le_mul_of_nonneg_left hx hD)) hid)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm

end RitzPk.Completion.PolynomialNodal
