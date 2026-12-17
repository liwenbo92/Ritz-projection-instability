import RitzPk.Completion.Core.CoordinateNecessityNormalization

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CoordinateNecessity
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open scoped BigOperators NNReal ENNReal

variable {d k : ℕ}

theorem referenceInterpolant_smul
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (k : ℕ) (f : E d → ℝ) (a : ℝ) :
    referenceInterpolant b k (fun x => a*f x) = a • referenceInterpolant b k f := by
  exact (latticeLift b).map_smul a (fun n : BaryIndex d k => f (latticeNode b n))

theorem referenceResidualEnergy_smul
    {S : Set (E d)} (hconv : Convex ℝ S)
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzOnWith L f S)
    (p : totalDegreeSpace d k) (a : ℝ) :
    referenceResidualEnergy S (fun x => a*f x) (a • p) =
      a^2*referenceResidualEnergy S f p := by
  have hfun : (fun y => a*f y-(a • p).val y) =
      (fun y => a*(f y-p.val y)) := by
    funext y
    change a*f y-a*p.val y=a*(f y-p.val y)
    ring
  unfold referenceResidualEnergy
  rw [hfun]
  calc
    _ = ∫ x in S, a^2*‖fderiv ℝ (fun y => f y-p.val y) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [local_lipschitz_ae_differentiableAt hconv hf] with x hx
      have hr := hx.sub ((totalDegree_contDiff p.property).differentiable (by simp) x)
      erw [(hr.hasFDerivAt.const_mul a).fderiv,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] <;> rfl
    _ = _ := integral_const_mul _ _

/-- Homogeneous reference estimate.  The constant is selected for the
fixed normalized cap C before the arbitrary positive cell scale h. -/
theorem exists_scaled_reference_error_control
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    {C : ℝ} (hC : 0 < C) (τ : ℝ) (hτ : 0 < τ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h : ℝ, 0 < h →
      ∀ f : E d → ℝ,
      LipschitzOnWith (Real.toNNReal (C*h)) f (affineBasisHull b) →
      ∀ p : totalDegreeSpace d k,
        referenceResidualEnergy (affineBasisHull b) f (referenceInterpolant b k f) ≤
          τ*h^2+A*referenceResidualEnergy (affineBasisHull b) f p := by
  obtain ⟨A,hA,hbound⟩ := exists_reference_interpolation_error_control b hk
    (Real.toNNReal C) τ hτ
  refine ⟨A,hA,?_⟩
  intro h hh f hf p
  have hn : LipschitzOnWith (Real.toNNReal C) (fun x => h⁻¹*f x)
      (affineBasisHull b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.coe_toNNReal _ hC.le,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hh)]
    have hb := hf.dist_le_mul x hx y hy
    rw [Real.coe_toNNReal _ (mul_nonneg hC.le hh.le),Real.dist_eq] at hb
    calc
      _ ≤ h⁻¹*(C*h*dist x y) := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hh).le
      _ = C*dist x y := by field_simp [hh.ne'] <;> ring
  have he := hbound (fun x => h⁻¹*f x) hn (h⁻¹ • p)
  have hcv : Convex ℝ (affineBasisHull b) := convex_convexHull ℝ _
  rw [referenceInterpolant_smul b k f h⁻¹,
    referenceResidualEnergy_smul hcv hf (referenceInterpolant b k f) h⁻¹,
    referenceResidualEnergy_smul hcv hf p h⁻¹] at he
  calc
    _ = h^2*((h⁻¹)^2*referenceResidualEnergy (affineBasisHull b)
        f (referenceInterpolant b k f)) := by field_simp [hh.ne'] <;> ring
    _ ≤ h^2*(τ+A*((h⁻¹)^2*referenceResidualEnergy (affineBasisHull b) f p)) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg h)
    _ = _ := by field_simp [hh.ne'] <;> ring

def physicalResidualEnergy (T : MappedCell d) (f : E d → ℝ)
    (p : totalDegreeSpace d k) : ℝ :=
  ∫ x in T.cell, ‖fderiv ℝ (physicalPull T (fun y => f y-p.val y)) x‖^2

theorem physicalResidualEnergy_nonneg (T : MappedCell d) (f : E d → ℝ)
    (p : totalDegreeSpace d k) : 0 ≤ physicalResidualEnergy T f p :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem physicalResidualEnergy_integrable
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {G L : ℝ≥0} (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith L f T.refCell)
    (p : totalDegreeSpace d k) :
    IntegrableOn (fun x => ‖fderiv ℝ (physicalPull T (fun y => f y-p.val y)) x‖^2)
      T.cell volume := by
  obtain ⟨P,hP⟩ := polynomial_lipschitzOn_compact_convex T.refCell
    (Geometry.Host.chart_ref_compact T) hconv p
  exact lipschitzOn_derivative_sq_integrableOn_of_ae_interior T.compactCell hInt
    (physicalPull_lipschitzOn T hG (hf.sub hP))

theorem physicalResidualEnergy_le_reference
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G L : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith L f T.refCell)
    (p : totalDegreeSpace d k) :
    physicalResidualEnergy T f p ≤
      (G : ℝ)^2*(F : ℝ)^d*referenceResidualEnergy T.refCell f p := by
  obtain ⟨P,hP⟩ := polynomial_lipschitzOn_compact_convex T.refCell
    (Geometry.Host.chart_ref_compact T) hconv p
  exact physicalPull_gradientIntegral_le T hconv hInt hF hG (hf.sub hP)

theorem referenceResidualEnergy_le_physical
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {F G L : ℝ≥0}
    (hF : LipschitzOnWith F T.forward T.refCell)
    (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith L f T.refCell)
    (p : totalDegreeSpace d k) :
    referenceResidualEnergy T.refCell f p ≤
      (G : ℝ)^d*(F : ℝ)^2*physicalResidualEnergy T f p := by
  obtain ⟨P,hP⟩ := polynomial_lipschitzOn_compact_convex T.refCell
    (Geometry.Host.chart_ref_compact T) hconv p
  exact reference_gradientIntegral_le_physicalPull T hconv hInt hF hG (hf.sub hP)

theorem reference_volume_le_inverse_scale (T : MappedCell d) {G : ℝ≥0}
    (hG : LipschitzOnWith G T.inverse T.cell) :
    (volume T.refCell).toReal ≤ (G : ℝ)^d*(volume T.cell).toReal := by
  have he := reference_lintegral_le_chart_inverse T hG
    (show Measurable (fun _ : E d => (1 : ℝ≥0∞)) from measurable_const)
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul] at he
  have ht : (G : ℝ≥0∞)^d*volume T.cell ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.coe_ne_top) T.compactCell.isBounded.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono ht he
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] using hreal

/-- The entire fixed-reference estimate, normalized by the volume of
the SAME physical cell.  C precedes ε; the resulting A precedes T,h,
the geometric scalar input and every full polynomial competitor. -/
theorem exists_mapped_reference_error_control
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (hk : 0 < k)
    {C : ℝ} (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ T : MappedCell d,
      T.refCell = affineBasisHull q →
      (∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell) →
      ∀ h : ℝ, 0 < h →
      LipschitzOnWith (Real.toNNReal (C*h)) T.forward T.refCell →
      LipschitzOnWith (Real.toNNReal (C/h)) T.inverse T.cell →
      ∀ f : E d → ℝ,
      LipschitzOnWith (Real.toNNReal (C*h)) f T.refCell →
      ∀ p : totalDegreeSpace d k,
        physicalResidualEnergy T f (referenceInterpolant q k f) ≤
          ε*(volume T.cell).toReal+A*physicalResidualEnergy T f p := by
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let m : ℝ := (volume (affineBasisHull q)).toReal
  have hm : 0 < m := by
    apply ENNReal.toReal_pos
    · exact ne_of_gt ((isOpen_interior.measure_pos volume
        (affineBasisHull_interior_nonempty q)).trans_le (measure_mono interior_subset))
    · exact (affineBasisHull_isCompact q).isBounded.measure_lt_top.ne
  let D : ℝ := C^(d+2)
  have hD : 0 < D := pow_pos hCp _
  let τ : ℝ := ε*m/(D*C^d)
  have hτ : 0 < τ := div_pos (mul_pos hε hm) (mul_pos hD (pow_pos hCp _))
  obtain ⟨J,hJ,hJbound⟩ := exists_scaled_reference_error_control q hk hCp τ hτ
  let A : ℝ := max 1 (J*C^(2*(d+2)))
  have hA : J*C^(2*(d+2)) ≤ A := le_max_right _ _
  refine ⟨A,le_max_left _ _,?_⟩
  intro T href hInt h hh hF hG f hf p
  have hconv : Convex ℝ T.refCell := by rw [href]; exact convex_convexHull ℝ _
  have hforward := physicalResidualEnergy_le_reference T hconv hInt hF hG hf
    (referenceInterpolant q k f)
  have hreverse := referenceResidualEnergy_le_physical T hconv hInt hF hG hf p
  have hscaled := hJbound h hh f (by rwa [← href]) p
  rw [Real.coe_toNNReal _ (div_nonneg hCp.le hh.le),
    Real.coe_toNNReal _ (mul_nonneg hCp.le hh.le),href] at hforward hreverse
  have hvol := reference_volume_le_inverse_scale T hG
  rw [Real.coe_toNNReal _ (div_nonneg hCp.le hh.le),href] at hvol
  have hvolscale : m*h^d ≤ C^d*(volume T.cell).toReal := by
    calc
      _ ≤ ((C/h)^d*(volume T.cell).toReal)*h^d :=
        mul_le_mul_of_nonneg_right hvol (pow_nonneg hh.le d)
      _ = _ := by rw [div_pow]; field_simp [hh.ne'] <;> ring
  have hfirst : D*τ*h^d ≤ ε*(volume T.cell).toReal := by
    apply (mul_le_mul_iff_right₀ hm).mp
    calc
      m*(D*τ*h^d) = (D*τ)*(m*h^d) := by ring
      _ ≤ (D*τ)*(C^d*(volume T.cell).toReal) :=
        mul_le_mul_of_nonneg_left hvolscale (mul_pos hD hτ).le
      _ = m*(ε*(volume T.cell).toReal) := by
        dsimp only [τ]
        field_simp [hD.ne',hCp.ne']
  have hfirstEq : (C/h)^2*(C*h)^d*(τ*h^2) = D*τ*h^d := by
    dsimp only [D]
    rw [mul_pow,div_pow,pow_add]
    field_simp [hh.ne']
  have hprod : ((C/h)^2*(C*h)^d)*((C/h)^d*(C*h)^2) = C^(2*(d+2)) := by
    calc
      _ = ((C/h)*(C*h))^(d+2) := by simp only [mul_pow,pow_add]; ring
      _ = (C^2)^(d+2) := by congr 1; field_simp [hh.ne'] <;> ring
      _ = _ := (pow_mul C 2 (d+2)).symm
  have hcoeff : 0 ≤ (C/h)^2*(C*h)^d := by positivity
  have hJ0 : 0 ≤ J := zero_le_one.trans hJ
  calc
    _ ≤ (C/h)^2*(C*h)^d*
        referenceResidualEnergy (affineBasisHull q) f (referenceInterpolant q k f) := hforward
    _ ≤ (C/h)^2*(C*h)^d*(τ*h^2+J*referenceResidualEnergy (affineBasisHull q) f p) :=
      mul_le_mul_of_nonneg_left hscaled hcoeff
    _ ≤ (C/h)^2*(C*h)^d*(τ*h^2+J*((C/h)^d*(C*h)^2*physicalResidualEnergy T f p)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hreverse hJ0)) hcoeff
    _ = D*τ*h^d+(J*C^(2*(d+2)))*physicalResidualEnergy T f p := by
      rw [mul_add,hfirstEq]
      congr 1
      calc
        _ = J*(((C/h)^2*(C*h)^d)*((C/h)^d*(C*h)^2))*
            physicalResidualEnergy T f p := by ring
        _ = _ := by rw [hprod]
    _ ≤ ε*(volume T.cell).toReal+A*physicalResidualEnergy T f p :=
      add_le_add hfirst (mul_le_mul_of_nonneg_right hA (physicalResidualEnergy_nonneg T f p))

/-- The actual lower-integral form used in the finite cell sum.  Its
proof supplies integrability before passing from the real bound. -/
theorem mapped_reference_error_control_ennreal
    (T : MappedCell d) (hconv : Convex ℝ T.refCell)
    (hInt : ∀ᵐ x ∂volume.restrict T.cell, x ∈ interior T.cell)
    {G L : ℝ≥0} (hG : LipschitzOnWith G T.inverse T.cell)
    {f : E d → ℝ} (hf : LipschitzOnWith L f T.refCell)
    (p q : totalDegreeSpace d k) {ε A : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hbound : physicalResidualEnergy T f q ≤
      ε*(volume T.cell).toReal+A*physicalResidualEnergy T f p) :
    gradientCost T.cell (physicalPull T (fun y => f y-q.val y)) ≤
      ENNReal.ofReal ε*volume T.cell+
        ENNReal.ofReal A*gradientCost T.cell (physicalPull T (fun y => f y-p.val y)) := by
  have hp := physicalResidualEnergy_integrable T hconv hInt hG hf p
  have hq := physicalResidualEnergy_integrable T hconv hInt hG hf q
  rw [gradientCost_eq_ofReal_integral hp,gradientCost_eq_ofReal_integral hq]
  have he := ENNReal.ofReal_mono hbound
  rw [ENNReal.ofReal_add (mul_nonneg hε ENNReal.toReal_nonneg)
      (mul_nonneg hA (physicalResidualEnergy_nonneg T f p)),
    ENNReal.ofReal_mul hε,ENNReal.ofReal_mul hA,
    ENNReal.ofReal_toReal T.compactCell.isBounded.measure_lt_top.ne] at he
  exact he

end RitzPk.Completion.CoordinateNecessity
