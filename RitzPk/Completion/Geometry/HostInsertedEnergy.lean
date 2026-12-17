import RitzPk.Completion.Geometry.HostInsertedPairing
import RitzPk.Completion.Geometry.HostCanonicalMetricSignal

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

/-- Uniform actual source energy, including its exact squared physical
scale. The constant is selected before every chart and canonical input.
The source's supplied Lipschitz constant is used only to construct its
actual H01 field; it does not enter the uniform bound. -/
theorem exists_inserted_canonical_source_energy (hd : 2≤d)
    (Q : TopologicalSpace.Opens (E d)) (hQ : Bornology.IsBounded (Q : Set (E d)))
    (L Cw : ℝ) (hL : 1≤L) (hCw : 0≤Cw) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : ℕ) (h s s₀ Cm Cz Cr κ : ℝ)
      (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
      (T : MappedCell d) (hT : ClosedCellBiLipschitz T L)
      (hConvex : Convex ℝ T.refCell)
      (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
      (a : E d) (A : E d ≃L[ℝ] E d),
      ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
      ∀ (σ : ℝ) (hσ : 0<σ)
      (hpatch : lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior T.refCell)
      (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d)))
      (CwLip : ℝ≥0) (hw : LipschitzWith CwLip (I.w : E d → ℝ)),
      let W := insertedChartH01 T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport
        (I.w.tsupport_subset.trans subset_closure) Ω hΩ
      ‖H01_gradient Ω W‖^2≤σ^(d-2)*(C/h)^2 ∧
        (σ≤1 → ‖H01_gradient Ω W‖≤C/h) := by
  obtain ⟨J,hJ,hmetric⟩ := lowReferenceMetric_uniform_bound (d:=d) L hL
  let V : ℝ := (volume (Q : Set (E d))).toReal
  let K : ℝ := Real.sqrt ((J+1)*V)
  let C : ℝ := K*Cw+1
  have hV : 0≤V := ENNReal.toReal_nonneg
  have hJ1 : 0<J+1 := by linarith
  have hK : 0≤K := Real.sqrt_nonneg _
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro k h s s₀ Cm Cz Cr κ I T hT hConvex hF a A hA hAi σ hσ hpatch Ω hΩ CwLip hw
  let W := insertedChartH01 T hT hF a A σ hσ hpatch hw I.w.hasCompactSupport
    (I.w.tsupport_subset.trans subset_closure) Ω hΩ
  let B := lowMetricField T a A σ hσ
  let M : ℝ := Cw/h
  have hM : 0≤M := div_nonneg hCw I.hPos.le
  have hsource : ∀ᵐ ξ ∂volume.restrict (Q : Set (E d)), ‖gradient I.w ξ‖≤M := by
    filter_upwards [canonical_source_gradient_ae_le I,
      ae_restrict_of_ae (testGradientL2_ae Q I.w)] with ξ hξ hgrad
    change ‖testGradientL2 Q I.w ξ‖≤M at hξ
    simpa only [hgrad] using hξ
  have hpoint : ∀ᵐ ξ ∂volume.restrict (Q : Set (E d)),
      inner ℝ (B ξ (gradient I.w ξ)) (gradient I.w ξ)≤(J+1)*M^2 := by
    filter_upwards [hsource,ae_restrict_mem Q.isOpen.measurableSet] with ξ hg hξ
    have hy : lowAffineInsertion a A σ hσ ξ∈interior T.refCell :=
      hpatch ⟨ξ,subset_closure hξ,rfl⟩
    have herror : ‖B ξ-ContinuousLinearMap.id ℝ (E d)‖≤J :=
      hmetric T hT A hA hAi _ hy (hF hy)
    have hB : ‖B ξ‖≤J+1 := by
      calc
        _=‖(B ξ-ContinuousLinearMap.id ℝ (E d))+ContinuousLinearMap.id ℝ (E d)‖ := by
          rw [sub_add_cancel]
        _≤‖B ξ-ContinuousLinearMap.id ℝ (E d)‖+‖ContinuousLinearMap.id ℝ (E d)‖ :=
          norm_add_le _ _
        _≤J+1 := add_le_add herror ContinuousLinearMap.norm_id_le
    have hBg : ‖B ξ (gradient I.w ξ)‖≤(J+1)*M :=
      ((B ξ).le_opNorm _).trans (mul_le_mul hB hg (norm_nonneg _) hJ1.le)
    have hi := (le_abs_self (inner ℝ (B ξ (gradient I.w ξ)) (gradient I.w ξ))).trans
      (abs_real_inner_le_norm _ _)
    have hm := mul_le_mul hBg hg (norm_nonneg _) (mul_nonneg hJ1.le hM)
    simpa only [pow_two,mul_assoc] using hi.trans hm
  obtain ⟨hi,hpair⟩ := insertedChartH01_dirichlet hd T hL hT hConvex hF a A hA hAi σ hσ
    Q hQ.isCompact_closure hpatch hw hw I.w.hasCompactSupport I.w.hasCompactSupport
    I.w.tsupport_subset (I.w.tsupport_subset.trans subset_closure) Ω hΩ
  have hiConst : IntegrableOn (fun _ : E d => (J+1)*M^2) (Q : Set (E d)) volume :=
    integrableOn_const hQ.measure_lt_top.ne
  have hIntegral : (∫ ξ in (Q : Set (E d)),
      inner ℝ (B ξ (gradient I.w ξ)) (gradient I.w ξ))≤V*((J+1)*M^2) := by
    simpa only [setIntegral_const,smul_eq_mul] using! integral_mono_ae hi hiConst hpoint
  have hraw : ‖H01_gradient Ω W‖^2≤σ^(d-2)*(K*M)^2 := by
    calc
      _=σ^(d-2)*∫ ξ in (Q : Set (E d)),
          inner ℝ (B ξ (gradient I.w ξ)) (gradient I.w ξ) := by
        simpa only [H01_dirichlet_self_eq_norm_gradient_sq] using hpair
      _≤σ^(d-2)*(V*((J+1)*M^2)) :=
        mul_le_mul_of_nonneg_left hIntegral (pow_nonneg hσ.le _)
      _=_ := by
        dsimp only [K]
        rw [mul_pow,Real.sq_sqrt (mul_nonneg hJ1.le hV)]
        ring
  have hratio : K*M≤C/h := by
    calc
      _=(K*Cw)/h := by dsimp only [M]; ring
      _≤C/h := div_le_div_of_nonneg_right (by dsimp only [C]; linarith) I.hPos.le
  have hratioNonneg : 0≤C/h := div_nonneg hC.le I.hPos.le
  have henergy : ‖H01_gradient Ω W‖^2≤σ^(d-2)*(C/h)^2 :=
    hraw.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (mul_nonneg hK hM) hratioNonneg).mpr hratio) (pow_nonneg hσ.le _))
  refine ⟨henergy,?_⟩
  intro hσ1
  apply (sq_le_sq₀ (norm_nonneg _) hratioNonneg).mp
  exact henergy.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_one₀ hσ.le hσ1) (sq_nonneg (C/h)))

end RitzPk.Completion.Geometry.Host
