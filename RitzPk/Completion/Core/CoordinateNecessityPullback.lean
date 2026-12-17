import RitzPk.Completion.Core.CoordinateNecessityMollification
import RitzPk.Completion.Core.CoordinateNecessityMeasure
import RitzPk.Completion.Geometry.HostDerivativeGate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

def physicalPull (T : MappedCell d) (f : E d → ℝ) : E d → ℝ :=
  f ∘ T.inverse

def gradientCost (S : Set (E d)) (f : E d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in S, ENNReal.ofReal (‖fderiv ℝ f x‖^2)

theorem gradientDensity_measurable (f : E d → ℝ) :
    Measurable (fun x => ENNReal.ofReal (‖fderiv ℝ f x‖^2)) :=
  ENNReal.measurable_ofReal.comp ((measurable_fderiv ℝ f).norm.pow_const 2)

theorem gradientCost_eq_ofReal_integral {S : Set (E d)} {f : E d → ℝ}
    (hf : IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) S volume) :
    gradientCost S f = ENNReal.ofReal (∫ x in S, ‖fderiv ℝ f x‖^2) := by
  exact (ofReal_integral_eq_lintegral_ofReal hf
    (Eventually.of_forall (fun _ => sq_nonneg _))).symm

theorem derivative_ae_eq_of_eqOn_interior
    {S : Set (E d)}
    (hInt : ∀ᵐ x ∂volume.restrict S, x ∈ interior S)
    {f g : E d → ℝ} (he : EqOn f g S) :
    fderiv ℝ f =ᵐ[volume.restrict S] fderiv ℝ g := by
  filter_upwards [hInt] with x hx
  have hnear : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx)
      (fun y hy => he (interior_subset hy))
  exact hnear.fderiv_eq

theorem gradientCost_eq_of_eqOn_interior
    {S : Set (E d)}
    (hInt : ∀ᵐ x ∂volume.restrict S, x ∈ interior S)
    {f g : E d → ℝ} (he : EqOn f g S) :
    gradientCost S f = gradientCost S g := by
  apply lintegral_congr_ae
  filter_upwards [derivative_ae_eq_of_eqOn_interior hInt he] with x hx
  rw [hx]

theorem lipschitzOn_derivative_sq_integrableOn_of_ae_interior
    {S : Set (E d)} (hS : IsCompact S)
    (hInt : ∀ᵐ x ∂volume.restrict S, x ∈ interior S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖^2) S volume := by
  obtain ⟨g,hg,he⟩ := hf.extend_real
  apply (lipschitz_derivative_sq_integrableOn_compact hg hS).congr
  filter_upwards [derivative_ae_eq_of_eqOn_interior hInt he] with x hx
  rw [hx]

theorem physicalPull_lipschitzOn (T : MappedCell d) {G A : ℝ≥0}
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith A f T.refCell) :
    LipschitzOnWith (A*G) (physicalPull T f) T.cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  calc
    _ ≤ (A : ℝ)*dist (T.inverse x) (T.inverse y) :=
      hf.dist_le_mul _ (T.mapsInverse hx) _ (T.mapsInverse hy)
    _ ≤ (A : ℝ)*((G : ℝ)*dist x y) :=
      mul_le_mul_of_nonneg_left (hG.dist_le_mul x hx y hy) A.coe_nonneg
    _ = _ := by rw [NNReal.coe_mul,mul_assoc]

theorem reference_interior_ae (T : MappedCell d) (hconv : Convex ℝ T.refCell) :
    ∀ᵐ y ∂volume.restrict T.refCell, y ∈ interior T.refCell := by
  have he : volume.restrict T.refCell = volume.restrict (interior T.refCell) :=
    Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume)).symm
  rw [he]
  exact ae_restrict_mem isOpen_interior.measurableSet

/-- Complete scalar derivative comparison, with distinct forward and
inverse constants and their actual chain-rule maps.  The interior
property is later supplied by the original fixed realization. -/
theorem physicalPull_derivative_comparison_ae
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G A : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith A f T.refCell) :
    ∀ᵐ x ∂volume.restrict T.cell,
      ‖fderiv ℝ (physicalPull T f) x‖ ≤
        (G : ℝ)*‖fderiv ℝ f (T.inverse x)‖ ∧
      ‖fderiv ℝ f (T.inverse x)‖ ≤
        (F : ℝ)*‖fderiv ℝ (physicalPull T f) x‖ := by
  have hRef : ∀ᵐ y ∂volume.restrict T.refCell,
      y ∈ interior T.refCell ∧ DifferentiableAt ℝ T.forward y ∧
        DifferentiableAt ℝ f y := by
    filter_upwards [reference_interior_ae T hconv,
      hF.ae_differentiableWithinAt (μ := volume)
        (Geometry.Host.chart_ref_compact T).measurableSet,
      local_lipschitz_ae_differentiableAt hconv hf] with y hy hFy hfy
    exact ⟨hy,hFy.differentiableAt (mem_interior_iff_mem_nhds.mp hy),hfy⟩
  have hPush := Geometry.Host.chart_ae_inverse T hF hRef
  filter_upwards [hPush,hInt,
    hG.ae_differentiableWithinAt (μ := volume) T.compactCell.measurableSet,
    ae_restrict_mem T.compactCell.measurableSet] with x hx hxi hGx hxc
  let y := T.inverse x
  have hGat : DifferentiableAt ℝ T.inverse x :=
    hGx.differentiableAt (mem_interior_iff_mem_nhds.mp hxi)
  have hU : HasFDerivAt (physicalPull T f)
      ((fderiv ℝ f y).comp (fderiv ℝ T.inverse x)) x :=
    hx.2.2.hasFDerivAt.comp x hGat.hasFDerivAt
  have hGF : (fderiv ℝ T.inverse x).comp (fderiv ℝ T.forward y) =
      ContinuousLinearMap.id ℝ (E d) := by
    have hGat' : DifferentiableAt ℝ T.inverse (T.forward y) := by
      simpa only [y,T.rightInverse hxc] using hGat
    have hcomp := hGat'.hasFDerivAt.comp y hx.2.1.hasFDerivAt
    have hid := (hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq
      (Geometry.Host.inverse_comp_forward_eventually T hx.1)
    simpa only [y,T.rightInverse hxc] using hcomp.unique hid
  have hreverse : (fderiv ℝ (physicalPull T f) x).comp
      (fderiv ℝ T.forward y) = fderiv ℝ f y := by
    rw [hU.fderiv]
    ext v
    have hid := congrArg (fun K : E d →L[ℝ] E d => K v) hGF
    change fderiv ℝ f y ((fderiv ℝ T.inverse x) ((fderiv ℝ T.forward y) v)) = _
    rw [show (fderiv ℝ T.inverse x) ((fderiv ℝ T.forward y) v) = v by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using hid]
  have hnF : ‖fderiv ℝ T.forward y‖ ≤ (F : ℝ) :=
    hx.2.1.hasFDerivAt.le_of_lipschitzOn
      (mem_interior_iff_mem_nhds.mp hx.1) hF
  have hnG : ‖fderiv ℝ T.inverse x‖ ≤ (G : ℝ) :=
    hGat.hasFDerivAt.le_of_lipschitzOn
      (mem_interior_iff_mem_nhds.mp hxi) hG
  constructor
  · rw [hU.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnG (norm_nonneg _))
  · rw [← hreverse]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hnF (norm_nonneg _))

theorem ofReal_sq_le_scaled_sq {a b : ℝ} {K : ℝ≥0}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ (K : ℝ)*b) :
    ENNReal.ofReal (a^2) ≤ (K : ℝ≥0∞)^2*ENNReal.ofReal (b^2) := by
  have hs := (sq_le_sq₀ ha (mul_nonneg K.coe_nonneg hb)).mpr h
  have he : ENNReal.ofReal (((K : ℝ)*b)^2) =
      (K : ℝ≥0∞)^2*ENNReal.ofReal (b^2) := by
    rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow K.coe_nonneg]
    simp only [ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_mono hs).trans_eq he

theorem physicalPull_gradientCost_le
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G A : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith A f T.refCell) :
    gradientCost T.cell (physicalPull T f) ≤
      (G : ℝ≥0∞)^2*(F : ℝ≥0∞)^d*gradientCost T.refCell f := by
  have hD := physicalPull_derivative_comparison_ae T hconv hInt hF hG hf
  have hpoint : ∀ᵐ x ∂volume.restrict T.cell,
      ENNReal.ofReal (‖fderiv ℝ (physicalPull T f) x‖^2) ≤
        (G : ℝ≥0∞)^2*ENNReal.ofReal (‖fderiv ℝ f (T.inverse x)‖^2) := by
    filter_upwards [hD] with x hx
    exact ofReal_sq_le_scaled_sq (norm_nonneg _) (norm_nonneg _) hx.1
  calc
    _ ≤ ∫⁻ x in T.cell,
        (G : ℝ≥0∞)^2*ENNReal.ofReal (‖fderiv ℝ f (T.inverse x)‖^2) :=
      lintegral_mono_ae hpoint
    _ = (G : ℝ≥0∞)^2*(∫⁻ x in T.cell,
        ENNReal.ofReal (‖fderiv ℝ f (T.inverse x)‖^2)) :=
      lintegral_const_mul'' _
        ((gradientDensity_measurable f).comp T.inverseMeasurable).aemeasurable
    _ ≤ (G : ℝ≥0∞)^2*((F : ℝ≥0∞)^d*gradientCost T.refCell f) :=
      mul_le_mul_left' (chart_lintegral_inverse_le T hF (gradientDensity_measurable f)) _
    _ = _ := by rw [mul_assoc]

/-- Reference energy of the same scalar residual, controlled by its
actual physical pullback.  This is the competitor direction. -/
theorem reference_gradientCost_le_physicalPull
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G A : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith A f T.refCell) :
    gradientCost T.refCell f ≤
      (G : ℝ≥0∞)^d*(F : ℝ≥0∞)^2*gradientCost T.cell (physicalPull T f) := by
  have hD := physicalPull_derivative_comparison_ae T hconv hInt hF hG hf
  have hpoint : ∀ᵐ x ∂volume.restrict T.cell,
      ENNReal.ofReal (‖fderiv ℝ f (T.inverse x)‖^2) ≤
        (F : ℝ≥0∞)^2*ENNReal.ofReal (‖fderiv ℝ (physicalPull T f) x‖^2) := by
    filter_upwards [hD] with x hx
    exact ofReal_sq_le_scaled_sq (norm_nonneg _) (norm_nonneg _) hx.2
  calc
    _ ≤ (G : ℝ≥0∞)^d*(∫⁻ x in T.cell,
        ENNReal.ofReal (‖fderiv ℝ f (T.inverse x)‖^2)) :=
      reference_lintegral_le_chart_inverse T hG (gradientDensity_measurable f)
    _ ≤ (G : ℝ≥0∞)^d*(∫⁻ x in T.cell,
        (F : ℝ≥0∞)^2*ENNReal.ofReal (‖fderiv ℝ (physicalPull T f) x‖^2)) :=
      mul_le_mul_left' (lintegral_mono_ae hpoint) _
    _ = _ := by
      rw [lintegral_const_mul'' _ (gradientDensity_measurable _).aemeasurable,mul_assoc]
      rfl

/-- The real-integral form is derived only after proving genuine
integrability of both actual gradients.  Infinite costs have not been
silently converted to zero by `toReal`. -/
theorem physicalPull_gradientIntegral_le
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G A : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith A f T.refCell) :
    (∫ x in T.cell, ‖fderiv ℝ (physicalPull T f) x‖^2) ≤
      (G : ℝ)^2*(F : ℝ)^d*(∫ y in T.refCell, ‖fderiv ℝ f y‖^2) := by
  have hIp := lipschitzOn_derivative_sq_integrableOn_of_ae_interior
    T.compactCell hInt (physicalPull_lipschitzOn T hG hf)
  have hIr := local_lipschitz_derivative_sq_integrableOn
    (Geometry.Host.chart_ref_compact T) hconv hf
  have he := physicalPull_gradientCost_le T hconv hInt hF hG hf
  rw [gradientCost_eq_ofReal_integral hIp,gradientCost_eq_ofReal_integral hIr] at he
  have hfinite : (G : ℝ≥0∞)^2*(F : ℝ≥0∞)^d*
      ENNReal.ofReal (∫ y in T.refCell, ‖fderiv ℝ f y‖^2) ≠ ⊤ := by finiteness
  have hre := ENNReal.toReal_mono hfinite he
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] using hre

theorem reference_gradientIntegral_le_physicalPull
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G A : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith A f T.refCell) :
    (∫ y in T.refCell, ‖fderiv ℝ f y‖^2) ≤
      (G : ℝ)^d*(F : ℝ)^2*(∫ x in T.cell, ‖fderiv ℝ (physicalPull T f) x‖^2) := by
  have hIp := lipschitzOn_derivative_sq_integrableOn_of_ae_interior
    T.compactCell hInt (physicalPull_lipschitzOn T hG hf)
  have hIr := local_lipschitz_derivative_sq_integrableOn
    (Geometry.Host.chart_ref_compact T) hconv hf
  have he := reference_gradientCost_le_physicalPull T hconv hInt hF hG hf
  rw [gradientCost_eq_ofReal_integral hIp,gradientCost_eq_ofReal_integral hIr] at he
  have hfinite : (G : ℝ≥0∞)^d*(F : ℝ≥0∞)^2*
      ENNReal.ofReal (∫ x in T.cell, ‖fderiv ℝ (physicalPull T f) x‖^2) ≠ ⊤ := by finiteness
  have hre := ENNReal.toReal_mono hfinite he
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] using hre

end RitzPk.Completion.CoordinateNecessity
