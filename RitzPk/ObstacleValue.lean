import RitzPk.ObstacleEnergy
import RitzPk.Certificates.ReactionBound

/-! Essential supremum and L² conversions on the actual full trial space. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}
open scoped Distributions ENNReal
variable {D : TopologicalSpace.Opens (E d)} {κ : ℝ}

theorem value (hd : 0 < d) (k : ℕ) (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens (E d)),
      (D : Set (E d)).Nonempty → ∀ M : BoundaryFittedMesh D, M.ShapeBound κ →
      0 < M.minDiameter → ∀ v : H01 D, v ∈ simplicialFullPk D k M.complex →
      ∀ᵐ x ∂volume.restrict (D : Set (E d)),
        M.minDiameter^d * |H01_value D v x|^2 ≤ C * ‖H01_value D v‖^2 := by
  obtain ⟨C,hC,h⟩ := scaled_jet (d:=d) k (1/(2*κ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro D hne M hs hμ v hv
  letI := (simplicialTopCells_finite M.complex M.finite_faces).fintype
  let K := simplicialTopCellHull M.complex
  let w := H01_value D v
  have hw : ‖w‖^2 = ∫ x, (w x)^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hb (s : simplicialTopCells M.complex) : ∀ᵐ x ∂volume.restrict (K s),
      M.minDiameter^d * |w x|^2 ≤ C * ‖w‖^2 := by
    have hK := simplicialTopCellHull_isCompact M.complex s
    obtain ⟨c,hc⟩ := (mem_simplicialFullPk_iff D k M.complex v).mp hv
      s.val s.property.1 s.property.2
    have hl : (∫ y in K s, (evalPolynomial c y)^2) ≤ ‖w‖^2 := by
      rw [hw,show (∫ y in K s, (evalPolynomial c y)^2) = ∫ y in K s, (w y)^2 by
        apply integral_congr_ae
        filter_upwards [hc] with y hy
        exact congrArg (fun a : ℝ => a^2) hy.symm]
      exact setIntegral_le_integral (Lp.memLp w).integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)
    obtain ⟨z,hz⟩ := inner_ball hd M hne hk hs hμ s
    have hr : M.minDiameter ≤ diam (K s) := (M.minDiameter_isLeast hne).2 (mem_range_self s)
    filter_upwards [hc,ae_restrict_mem hK.measurableSet] with x hx hxK
    rw [show w x = _ from hx,sq_abs]
    refine le_trans ?_ ((h (K s) hK z _ (hμ.trans_le hr) hz le_rfl c x hxK).trans
      (mul_le_mul_of_nonneg_left hl hC.le))
    exact mul_le_mul (pow_le_pow_left₀ hμ.le hr _) (le_add_of_nonneg_right (sq_nonneg _))
      (sq_nonneg _) (pow_nonneg (hμ.le.trans hr) _)
  have hall : ∀ᵐ x ∂(volume : Measure (E d)), ∀ s, x ∈ K s →
      M.minDiameter^d * |w x|^2 ≤ C * ‖w‖^2 :=
    ae_all_iff.mpr fun s => (ae_restrict_iff' (simplicialTopCellHull_measurableSet _ s)).mp (hb s)
  apply (ae_restrict_iff' D.isOpen.measurableSet).mpr
  filter_upwards [hall] with x hx hxD
  obtain ⟨s,hs⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hxD)
  exact hx s hs

theorem source_bound (D : TopologicalSpace.Opens (E d)) (w : TestFunction D ℝ ⊤)
    (hfin : physicalEssentialSup D (H01_test D w) ≠ ⊤) (x : E d) :
    |w x| ≤ (physicalEssentialSup D (H01_test D w)).toReal := by
  rw [←Real.norm_eq_abs]
  apply continuous_norm_le_on_closure_of_ae_le_on_open (w : E d → ℝ) w.continuous
    isOpen_univ _ _ (subset_closure (mem_univ x))
  have ha := enorm_ae_le_eLpNormEssSup (H01_value D (H01_test D w))
    (volume.restrict (D : Set (E d)))
  rw [←eLpNorm_exponent_top] at ha
  filter_upwards [(ae_restrict_iff' D.isOpen.measurableSet).mp ha,
    (H01_zero_outside D (H01_test D w).property).1,testPairLinear_value_ae D w] with y hy hz he _
  change H01_value D (H01_test D w) y = w y at he
  rw [←he]
  by_cases hm : y ∈ (D : Set (E d))
  · simpa only [toReal_enorm] using (ENNReal.toReal_le_toReal enorm_ne_top hfin).mpr (hy hm)
  rw [show H01_value D (H01_test D w) y = 0 from hz hm,norm_zero]
  exact ENNReal.toReal_nonneg

end RitzPk.Obstacle.Inverse
