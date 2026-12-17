import RitzPk.Completion.Core.InverseNeighborGauge

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open CoordinateNecessity Geometry.Host Public CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def residualNodalPolynomial (M : MappedMesh Ω) (i : Fin M.n)
    (g : E d → ℝ) (a : Fin d) (c : ℝ) : totalDegreeSpace d k :=
  latticeLift (referenceBasis M i)
    (fun n : BaryIndex d k => coordinateResidual g a (PolynomialNodal.physicalNode M i n)-c)

/-- Exact reproduction of all modes, with the same scalar gauge at
every full node.  This is not an affine or vertex-only identification. -/
theorem residualNodalPolynomial_eq (M : MappedMesh Ω) (i : Fin M.n)
    (hk : 0<k) (g : E d → ℝ) (a : Fin d) (c : ℝ) (p : totalDegreeSpace d k)
    (he : EqOn g (physicalPull (M.T i) p.val) (M.T i).cell) :
    residualNodalPolynomial (k:=k) M i g a c=
      PolynomialNodal.coordinatePolynomial (k:=k) M i a-p-⟨fun _ => c,const_mem d k c⟩ := by
  apply latticeEval_injective (referenceBasis M i) hk
  rw [residualNodalPolynomial,latticeEval_lift _ hk,map_sub,map_sub,
    PolynomialNodal.coordinatePolynomial,latticeEval_lift _ hk]
  funext n
  have hn := PolynomialNodal.physicalNode_mem M i hk n
  have hξ : latticeNode (referenceBasis M i) n∈(M.T i).refCell := by
    rw [← referenceBasis_hull M i]
    exact latticeNode_mem _ hk n
  have hvalue : g (PolynomialNodal.physicalNode M i n)=p.val (latticeNode (referenceBasis M i) n) := by
    rw [he hn]
    exact congrArg p.val ((M.T i).leftInverse hξ)
  change (coordinateResidual g a (PolynomialNodal.physicalNode M i n)-c)=
    PolynomialNodal.physicalNode M i n a-p.val (latticeNode (referenceBasis M i) n)-c
  rw [coordinateResidual,hvalue]

theorem scalarCoordinateResidual_nodal_identity
    (M : MappedMesh Ω) (i : Fin M.n) (hk : 0<k)
    (g : E d → ℝ) (a : Fin d) (c : ℝ) (p : totalDegreeSpace d k)
    (he : EqOn g (physicalPull (M.T i) p.val) (M.T i).cell) :
    EqOn (scalarCoordinateResidual M k i a)
      (fun x => coordinateResidual g a x-
        physicalPull (M.T i) (residualNodalPolynomial (k:=k) M i g a c).val x-c)
      (M.T i).cell := by
  intro x hx
  change x a-(PolynomialNodal.coordinatePolynomial (k:=k) M i a).val ((M.T i).inverse x)=
    (x a-g x)-
      (residualNodalPolynomial (k:=k) M i g a c).val ((M.T i).inverse x)-c
  rw [residualNodalPolynomial_eq M i hk g a c p he,he hx]
  change x a-(PolynomialNodal.coordinatePolynomial (k:=k) M i a).val ((M.T i).inverse x)=
    (x a-p.val ((M.T i).inverse x))-
      (((PolynomialNodal.coordinatePolynomial (k:=k) M i a).val ((M.T i).inverse x)-
        p.val ((M.T i).inverse x))-c)-c
  ring

/-- The constant is chosen before the mesh and nodal data.  Only the
given physical amplitude B and the true own-cell diameter enter. -/
theorem exists_uniform_residualNodal_derivative_cap
    (k : ℕ) {r L : ℝ} (hr : 0<r) (hL : 0<L) :
    ∃ K : ℝ,1≤K ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (i : Fin M.mesh.n),
      0<diam (M.mesh.T i).cell → r≤physicalInradius (M.mesh.T i).refCell →
      (∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      ∀ (g : E d → ℝ) (a : Fin d) (c B : ℝ),0≤B →
      (∀ n : BaryIndex d k,
        |coordinateResidual g a (PolynomialNodal.physicalNode M.mesh i n)-c|≤B) →
      ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        ‖fderiv ℝ (physicalPull (M.mesh.T i)
          (residualNodalPolynomial (k:=k) M.mesh i g a c).val) x‖≤
            K*B/diam (M.mesh.T i).cell := by
  obtain ⟨C,hC,hcard⟩ := PolynomialNodal.exists_cardinalModel_bound d k
  let K : ℝ := max 1 ((Fintype.card (BaryIndex d k):ℝ)*C*(((d+1:ℕ):ℝ)/r)*L)
  refine ⟨K,le_max_left _ _,?_⟩
  intro Ω M i hh href hInv g a c B hB hnodes
  let p := residualNodalPolynomial (k:=k) M.mesh i g a c
  filter_upwards [polynomialPull_fderiv_ae (M.mesh.T i) (M.chartBiLipschitz i)
    (ae_cell_interior M i) p,hInv,ae_restrict_mem (M.mesh.T i).compactCell.measurableSet]
    with x hx hix hxc
  have hrefcap := PolynomialNodal.latticeLift_derivative_le hC.le hB hcard
    M.mesh i hr href _ hnodes ((M.mesh.T i).mapsInverse hxc)
  have hix' : ‖fderiv ℝ (M.mesh.T i).inverse x‖≤L/diam (M.mesh.T i).cell :=
    (le_div_iff₀ hh).mpr (by simpa only [mul_comm] using hix)
  rw [hx]
  calc
    _≤‖fderiv ℝ p.val ((M.mesh.T i).inverse x)‖*‖fderiv ℝ (M.mesh.T i).inverse x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _≤((Fintype.card (BaryIndex d k):ℝ)*C*(((d+1:ℕ):ℝ)/r)*B)*
        (L/diam (M.mesh.T i).cell) := mul_le_mul hrefcap hix' (norm_nonneg _) (by positivity)
    _=(((Fintype.card (BaryIndex d k):ℝ)*C*(((d+1:ℕ):ℝ)/r)*L)*B)/
        diam (M.mesh.T i).cell := by ring
    _≤K*B/diam (M.mesh.T i).cell :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) hh.le

/-- A derived physical derivative cap and actual full reproduction
give the energy error.  The scalar cap is produced above, not assumed
by any family endpoint. -/
theorem scalar_coordinate_energy_of_nodal_cap
    (M : FixedRealization Ω) (i : Fin M.mesh.n) (hk : 0<k)
    {g : E d → ℝ} {C : ℝ≥0} (hg : LipschitzWith C g)
    (a : Fin d) (c : ℝ) (p : totalDegreeSpace d k)
    (he : EqOn g (physicalPull (M.mesh.T i) p.val) (M.mesh.T i).cell)
    {B : ℝ} (hB : 0≤B)
    (hcap : ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
      ‖fderiv ℝ (physicalPull (M.mesh.T i)
        (residualNodalPolynomial (k:=k) M.mesh i g a c).val) x‖≤B) :
    gradientCost (M.mesh.T i).cell (scalarCoordinateResidual M.mesh k i a)≤
      2*gradientCost (M.mesh.T i).cell (coordinateResidual g a)+
        ENNReal.ofReal (2*B^2)*volume (M.mesh.T i).cell := by
  let v := physicalPull (M.mesh.T i) (residualNodalPolynomial (k:=k) M.mesh i g a c).val
  have hid := derivative_ae_eq_of_eqOn_interior (ae_cell_interior M i)
    (scalarCoordinateResidual_nodal_identity M.mesh i hk g a c p he)
  have hres := coordinateResidual_lipschitz hg a
  have hpoint : ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
      ‖fderiv ℝ (scalarCoordinateResidual M.mesh k i a) x‖^2≤
        2*‖fderiv ℝ (coordinateResidual g a) x‖^2+2*B^2 := by
    filter_upwards [hid,hcap,ae_restrict_of_ae (hres.ae_differentiableAt (μ:=volume)),
      ae_inverse_differentiable M i] with x hx hc hrx hinv
    have hpd : DifferentiableAt ℝ v x :=
      ((totalDegree_contDiff (residualNodalPolynomial (k:=k) M.mesh i g a c).property).differentiable
        (by simp) ((M.mesh.T i).inverse x)).comp x hinv
    rw [hx,fderiv_sub_const c]
    change ‖fderiv ℝ (coordinateResidual g a - v) x‖^2 ≤ _
    rw [fderiv_sub hrx hpd]
    have hn := norm_sub_le (fderiv ℝ (coordinateResidual g a) x) (fderiv ℝ v x)
    have hs := pow_le_pow_left₀ (norm_nonneg _)
      (hn.trans (add_le_add le_rfl hc)) 2
    nlinarith [sq_nonneg (‖fderiv ℝ (coordinateResidual g a) x‖-B)]
  calc
    _≤∫⁻ x in (M.mesh.T i).cell,
        2*ENNReal.ofReal (‖fderiv ℝ (coordinateResidual g a) x‖^2)+ENNReal.ofReal (2*B^2) := by
      apply lintegral_mono_ae
      filter_upwards [hpoint] with x hx
      have he := ENNReal.ofReal_mono hx
      simpa only [ENNReal.ofReal_add (by positivity : 0≤2*‖fderiv ℝ (coordinateResidual g a) x‖^2)
        (by positivity : 0≤2*B^2),ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        show ENNReal.ofReal (2:ℝ)=2 by norm_num] using he
    _=_ := by
      rw [lintegral_add_right _ measurable_const,
        lintegral_const_mul'' _
        (gradientDensity_measurable (coordinateResidual g a)).aemeasurable,
        lintegral_const,Measure.restrict_apply_univ] <;> rfl

end RitzPk.Completion.InverseNeighbor
