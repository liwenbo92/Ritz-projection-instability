import RitzPk.Completion.Core.CoordinateNecessityCells
import RitzPk.Completion.Core.H01RepresentativeError
import RitzPk.Completion.Geometry.HostFreeProbeGradient

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal NNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The actual ambient H01 value/gradient graph restricted to its
original domain.  All free-probe tests retain the original weak identity. -/
def trialFreeProbe (M : MappedMesh Ω) (k : ℕ) (u : (M.pkStage k).V) :
    FreeMappedProbe M (fun _ => k) where
  value := restrictL2 (Ω : Set (E d)) (H01_value Ω u.val)
  gradient := restrictL2 (Ω : Set (E d)) (H01_gradient Ω u.val)
  polynomial := by
    intro i
    obtain ⟨c,hc⟩ := (mem_fullMappedP_iff Ω (fun _ : Fin M.n => k) M.T u.val).mp u.property i
    have hr := (restrictL2_coeFn (Ω : Set (E d)) (H01_value Ω u.val)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (show (M.T i).cell ∩ (Ω : Set (E d)) ⊆ _ from inter_subset_right)))
    have hp := hc.filter_mono (ae_mono (Measure.restrict_mono_set volume (show (M.T i).cell ∩ (Ω : Set (E d)) ⊆ _ from inter_subset_left)))
    exact ⟨c,hr.trans hp⟩
  weak := by
    intro φ v
    calc
      _ = ∫ x in (Ω : Set (E d)), H01_value Ω u.val x*fderiv ℝ (φ : E d → ℝ) x v := by
        apply integral_congr_ae
        filter_upwards [restrictL2_coeFn (Ω : Set (E d)) (H01_value Ω u.val)] with x hx
        rw [hx]
      _ = -(∫ x in (Ω : Set (E d)), inner ℝ (H01_gradient Ω u.val x) v*φ x) :=
        H01_integral_gradient_test Ω u.val φ v
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [restrictL2_coeFn (Ω : Set (E d)) (H01_gradient Ω u.val)] with x hx
        rw [hx]

theorem trial_gradient_eq_cell_lipschitz
    (M : FixedRealization Ω) (k : ℕ) (u : (M.mesh.pkStage k).V)
    (i : Fin M.mesh.n) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (M.mesh.T i).cell)
    (hvalue : H01_value Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell] f) :
    H01_gradient Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell] gradient f := by
  let v := trialFreeProbe M.mesh k u
  obtain ⟨g,hg,he⟩ := hf.extend_real
  let U := interior (M.mesh.T i).cell
  have hUΩ : U ⊆ (Ω : Set (E d)) := M.mesh.interiorsFit i
  have hvalueU : v.value =ᵐ[volume.restrict U] g := by
    filter_upwards [
      (restrictL2_coeFn (Ω : Set (E d)) (H01_value Ω (show H01 Ω from u.val))).filter_mono
        (ae_mono (Measure.restrict_mono_set volume hUΩ)),
      hvalue.filter_mono (ae_mono (Measure.restrict_mono_set volume interior_subset)),
      ae_restrict_mem isOpen_interior.measurableSet] with x hv hp hx
    exact hv.trans (hp.trans (he (interior_subset hx)))
  have hgrad := Geometry.Host.freeProbe_gradient_eq_lipschitz_on v
    isOpen_interior hUΩ hg hvalueU
  have hgrad0 := (ae_restrict_iff' isOpen_interior.measurableSet).mp hgrad
  have hrestrict := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (restrictL2_coeFn (Ω : Set (E d)) (H01_gradient Ω (show H01 Ω from u.val)))
  have hder := derivative_ae_eq_of_eqOn_interior (CompatibleNodal.ae_cell_interior M i) he
  filter_upwards [ae_restrict_of_ae hgrad0,ae_restrict_of_ae hrestrict,
    CompatibleNodal.ae_cell_interior M i,hder] with x hgx hrx hx hd
  have h1 := hgx hx
  have h2 := hrx (hUΩ hx)
  change v.gradient x=H01_gradient Ω (show H01 Ω from u.val) x at h2
  rw [h2] at h1
  exact h1.trans (congrArg (InnerProductSpace.toDual ℝ (E d)).symm hd.symm)

/-- Both actual representatives, selected from full mapped Pk
membership.  The polynomial is in the ORIGINAL reference space. -/
theorem exists_trial_polynomial_value_gradient
    (M : FixedRealization Ω) (k : ℕ) (u : (M.mesh.pkStage k).V)
    (i : Fin M.mesh.n) :
    ∃ p : totalDegreeSpace d k,
      (H01_value Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell]
        physicalPull (M.mesh.T i) p.val) ∧
      (H01_gradient Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell]
        gradient (physicalPull (M.mesh.T i) p.val)) := by
  obtain ⟨c,hc⟩ := (mem_fullMappedP_iff Ω (fun _ : Fin M.mesh.n => k)
    M.mesh.T (show H01 Ω from u.val)).mp u.property i
  let p : totalDegreeSpace d k := ⟨evalPolynomial c,⟨c,rfl⟩⟩
  have hconv : Convex ℝ (M.mesh.T i).refCell := by
    rw [M.mesh.refSimplex i]
    exact convex_convexHull ℝ _
  obtain ⟨L,hL⟩ := polynomial_lipschitzOn_compact_convex (M.mesh.T i).refCell
    (Geometry.Host.chart_ref_compact (M.mesh.T i)) hconv p
  have hLip := physicalPull_lipschitzOn (M.mesh.T i)
    (CompatibleNodal.inverse_lipschitzOn M i) hL
  refine ⟨p,hc,?_⟩
  exact trial_gradient_eq_cell_lipschitz M k u i hLip hc

def H01GradientErrorDensity (φ : TestFunction Ω ℝ ⊤) (u : H01 Ω) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖H01_gradient Ω (H01_test Ω φ-u) x‖^2)

theorem H01GradientErrorDensity_measurable (φ : TestFunction Ω ℝ ⊤) (u : H01 Ω) :
    AEMeasurable (H01GradientErrorDensity φ u) volume :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    (((Lp.aestronglyMeasurable (H01_gradient Ω (H01_test Ω φ-u))).aemeasurable.norm).pow_const (2:ℕ))

theorem H01GradientErrorIntegral_le_norm (φ : TestFunction Ω ℝ ⊤) (u : H01 Ω) :
    (∫⁻ x, H01GradientErrorDensity φ u x) ≤ ENNReal.ofReal (‖H01_test Ω φ-u‖^2) := by
  unfold H01GradientErrorDensity
  rw [← L2_representative_square]
  apply ENNReal.ofReal_mono
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  change ‖H01_gradient Ω (H01_test Ω φ-u)‖ ≤
    max ‖H01_value Ω (H01_test Ω φ-u)‖ ‖H01_gradient Ω (H01_test Ω φ-u)‖
  exact le_max_right _ _

/-- The complete coordinate residual has exactly the ambient H01
gradient-error density on any entire cell where the fixed smooth test
equals that coordinate.  This is an equality of actual AE derivatives. -/
theorem polynomialCoordinateResidual_density_eq
    (M : FixedRealization Ω) (k : ℕ) (i : Fin M.mesh.n)
    (t : Fin d) (φ : TestFunction Ω ℝ ⊤) (u : (M.mesh.pkStage k).V)
    (p : totalDegreeSpace d k)
    (hp : H01_gradient Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell]
      gradient (physicalPull (M.mesh.T i) p.val))
    (hφ : EqOn (φ : E d → ℝ) (fun x => x t) (M.mesh.T i).cell) :
    (fun x => ENNReal.ofReal
      (‖fderiv ℝ (polynomialCoordinateResidual (M.mesh.T i) t p) x‖^2))
      =ᵐ[volume.restrict (M.mesh.T i).cell] H01GradientErrorDensity φ (show H01 Ω from u.val) := by
  have hφder := derivative_ae_eq_of_eqOn_interior
    (CompatibleNodal.ae_cell_interior M i) hφ
  have hsub := Lp.coeFn_sub (H01_gradient Ω (H01_test Ω φ)) (H01_gradient Ω (show H01 Ω from u.val))
  filter_upwards [hp,hφder,CompatibleNodal.ae_inverse_differentiable M i,
    ae_restrict_of_ae (testPairLinear_gradient_ae Ω φ),ae_restrict_of_ae hsub]
    with x hpu hφx hInv htest hsubtract
  have hpDiff : DifferentiableAt ℝ (physicalPull (M.mesh.T i) p.val) x :=
    ((totalDegree_contDiff p.property).differentiable (by simp) ((M.mesh.T i).inverse x)).comp x hInv
  have hres : gradient (polynomialCoordinateResidual (M.mesh.T i) t p) x =
      gradient (fun y : E d => y t) x-gradient (physicalPull (M.mesh.T i) p.val) x := by
    unfold gradient polynomialCoordinateResidual
    erw [fderiv_sub (coordinateRow t).differentiableAt hpDiff,map_sub] <;> rfl
  have hgradφ : gradient (φ : E d → ℝ) x = gradient (fun y : E d => y t) x :=
    congrArg (InnerProductSpace.toDual ℝ (E d)).symm hφx
  have he : H01_gradient Ω (H01_test Ω φ-(show H01 Ω from u.val)) x =
      gradient (polynomialCoordinateResidual (M.mesh.T i) t p) x := by
    change H01_gradient Ω (H01_test Ω φ) x = gradient (φ : E d → ℝ) x at htest
    simp only [map_sub,hsubtract,Pi.sub_apply,htest,hpu,hgradφ]
    exact hres.symm
  rw [H01GradientErrorDensity,he]
  simp only [gradient,LinearIsometryEquiv.norm_map]

end RitzPk.Completion.CoordinateNecessity
