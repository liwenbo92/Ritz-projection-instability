import RitzPk.Completion.Geometry.HostDifferenceBounds
import RitzPk.Completion.Geometry.HostDerivativeGate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Distributions Topology BigOperators

variable {d : ℕ}

def standardCoordinateVector (i : Fin d) : E d :=
  WithLp.toLp 2 (fun j => if j=i then 1 else 0)

theorem standardCoordinateVector_eq_basis (i : Fin d) :
    standardCoordinateVector i=EuclideanSpace.basisFun (Fin d) ℝ i := by
  ext j
  simp [standardCoordinateVector,EuclideanSpace.basisFun_apply,eq_comm]

def inverseOscillationSlice (T : MappedCell d) (center : E d) (R : ℝ) (t : E d) : ℝ :=
  ∫ x in ball center (2*R), ∑ i : Fin d,
    ‖(fderiv ℝ T.inverse (x+t)-fderiv ℝ T.inverse x) (standardCoordinateVector i)‖^2

/-- With T=H.chart this is literally the original oscillation formula,
after unfolding the two standard-coordinate definitions. -/
def rawInverseOscillation (T : MappedCell d) (center : E d) (R r : ℝ) : ℝ :=
  (volume (ball (0 : E d) r)).toReal⁻¹ *
    ∫ t in ball (0 : E d) r, inverseOscillationSlice T center R t

theorem coordinate_gradient_apply {G : E d → E d} {x : E d}
    (hG : DifferentiableAt ℝ G x) (i j : Fin d) :
    gradient (fun y => G y i) x j=
      (fderiv ℝ G x (EuclideanSpace.basisFun (Fin d) ℝ j)) i := by
  let π : E d →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  have hc : HasFDerivAt (fun y => G y i) (π.comp (fderiv ℝ G x)) x :=
    π.hasFDerivAt.comp x hG.hasFDerivAt
  calc
    _ = inner ℝ (gradient (fun y => G y i) x)
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by
      simp only [EuclideanSpace.inner_basisFun_real]
    _ = _ := by rw [inner_gradient_left,hc.fderiv]; rfl

/-- The Frobenius square is the complete row sum, not a selected
directional component or an operator-norm substitute. -/
theorem inverseJacobian_columns_eq_coordinate_gradients
    {G : E d → E d} {x y : E d}
    (hx : DifferentiableAt ℝ G x) (hy : DifferentiableAt ℝ G y) :
    (∑ j : Fin d, ‖(fderiv ℝ G y-fderiv ℝ G x) (standardCoordinateVector j)‖^2)=
      ∑ i : Fin d, ‖gradient (fun z => G z i) y-gradient (fun z => G z i) x‖^2 := by
  simp only [standardCoordinateVector_eq_basis,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,PiLp.sub_apply,ContinuousLinearMap.sub_apply,
    coordinate_gradient_apply hx,coordinate_gradient_apply hy]
  exact Finset.sum_comm

theorem inverse_coordinate_extension_gradient (T : MappedCell d) (i : Fin d)
    {g : E d → ℝ} (he : EqOn (fun x => T.inverse x i) g T.cell)
    {x : E d} (hx : x∈interior T.cell) :
    gradient g x=gradient (fun y => T.inverse y i) x := by
  have hnear : (fun y => T.inverse y i)=ᶠ[𝓝 x] g := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact he hy
  simp only [gradient,hnear.fderiv_eq]

/-- The extension disappears from the actual cutoff source whenever
all values used by the cutoff lie in the original closed physical cell. -/
theorem cutoffDifference_inverse_eq (T : MappedCell d) (i : Fin d)
    {g χ : E d → ℝ} (he : EqOn (fun x => T.inverse x i) g T.cell)
    (t : E d) (hin : ∀ x∈tsupport χ, x∈T.cell ∧ x+t∈T.cell) :
    cutoffDifference χ g t=
      (fun x => (χ x)^2*(T.inverse (x+t) i-T.inverse x i)) := by
  funext x
  by_cases hx : χ x=0
  · simp only [cutoffDifference,hx,zero_pow (by decide : 2≠0),zero_mul]
  · obtain ⟨hcell,hshift⟩ := hin x (subset_tsupport χ hx)
    simp only [cutoffDifference,forwardDifference,← he hcell,← he hshift]

theorem localizedDifference_inverse_eq (T : MappedCell d) (i : Fin d)
    {g χ : E d → ℝ} (he : EqOn (fun x => T.inverse x i) g T.cell)
    (t : E d) (hin : ∀ x∈tsupport χ, x∈T.cell ∧ x+t∈T.cell) :
    localizedDifference χ g t=
      backwardDifference (fun x => (χ x)^2*(T.inverse (x+t) i-T.inverse x i)) t := by
  rw [localizedDifference,cutoffDifference_inverse_eq T i he t hin]

theorem inverseOscillation_cutoff_ae (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (g : Fin d → E d → ℝ)
    (he : ∀ i, EqOn (fun x => T.inverse x i) (g i) T.cell)
    (χ : E d → ℝ) (center : E d) (R : ℝ) {r : ℝ} (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    (hplateau : ∀ x∈ball center (2*R), χ x=1)
    {t : E d} (ht : t∈ball (0 : E d) r) :
    (fun x => ∑ j : Fin d,
      ‖(fderiv ℝ T.inverse (x+t)-fderiv ℝ T.inverse x) (standardCoordinateVector j)‖^2)
      =ᵐ[volume.restrict (ball center (2*R))]
      (fun x => ∑ i : Fin d, ‖cutoffGradientDifference χ (g i) t x‖^2) := by
  have hdiff : ∀ᵐ x ∂volume, x∈interior T.cell → DifferentiableAt ℝ T.inverse x := by
    filter_upwards [(ae_restrict_iff' T.compactCell.measurableSet).mp
      (closedCell_ae_inverse_differentiable T hL)] with x hx hxint
    exact hx (interior_subset hxint) hxint
  have hshift := (measurePreserving_add_right (volume : Measure (E d)) t).quasiMeasurePreserving.ae hdiff
  filter_upwards [ae_restrict_of_ae hdiff,ae_restrict_of_ae hshift,
    ae_restrict_mem isOpen_ball.measurableSet] with x hx hxt hxball
  have hxint : x∈interior T.cell :=
    hinside (ball_subset_ball (by linarith : 2*R≤2*R+r) hxball)
  have htNorm : ‖t‖<r := by simpa only [mem_ball,dist_zero_right] using ht
  have hxtint : x+t∈interior T.cell := by
    apply hinside
    rw [mem_ball] at hxball ⊢
    have htri := dist_triangle (x+t) x center
    have heq : dist (x+t) x=‖t‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    rw [heq] at htri
    linarith
  rw [inverseJacobian_columns_eq_coordinate_gradients (hx hxint) (hxt hxtint)]
  apply Finset.sum_congr rfl
  intro i _
  rw [cutoffGradientDifference,hplateau x hxball,one_smul,
    inverse_coordinate_extension_gradient T i (he i) hxint,
    inverse_coordinate_extension_gradient T i (he i) hxtint]

theorem inverseOscillationSlice_le_cutoff_sizes (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L)
    (g : Fin d → E d → ℝ)
    (hg : ∀ i, LipschitzWith ⟨L,hL.1.le⟩ (g i))
    (he : ∀ i, EqOn (fun x => T.inverse x i) (g i) T.cell)
    {χ : E d → ℝ} {K : ℝ≥0} (hχ : LipschitzWith K χ)
    (hs : HasCompactSupport χ) (hcap : ∀ x, |χ x|≤1)
    (center : E d) (R : ℝ) {r : ℝ} (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    (hplateau : ∀ x∈ball center (2*R), χ x=1)
    {t : E d} (ht : t∈ball (0 : E d) r) :
    inverseOscillationSlice T center R t≤
      ∑ i : Fin d, (physicalL2Size (cutoffGradientDifference χ (g i) t))^2 := by
  have hi (i : Fin d) : Integrable
      (fun x => ‖cutoffGradientDifference χ (g i) t x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (cutoffGradientDifference_memLp hχ hs (hg i) hcap t).1).mp
      (cutoffGradientDifference_memLp hχ hs (hg i) hcap t)
  unfold inverseOscillationSlice
  rw [integral_congr_ae (inverseOscillation_cutoff_ae T hL g he χ center R hr
    hinside hplateau ht),integral_finset_sum _ (fun i _ => (hi i).integrableOn)]
  apply Finset.sum_le_sum
  intro i _
  rw [physicalL2Size_sq]
  exact setIntegral_le_integral (hi i) (Eventually.of_forall (fun _ => sq_nonneg _))

/-- An actual coordinate and actual translation witness the high
oscillation. The chosen scalar extension retains the whole-cell value
identity and the original inverse Lipschitz constant. -/
theorem exists_inverseOscillation_coordinate_translation
    (hd : 0<d) (T : MappedCell d) {L : ℝ} (hL : ClosedCellBiLipschitz T L)
    {χ : E d → ℝ} {K : ℝ≥0} (hχ : LipschitzWith K χ)
    (hs : HasCompactSupport χ) (hcap : ∀ x, |χ x|≤1)
    (center : E d) (R : ℝ) {r η : ℝ} (hr : 0<r)
    (hinside : ball center (2*R+r)⊆interior T.cell)
    (hplateau : ∀ x∈ball center (2*R), χ x=1)
    (hosc : η^2<rawInverseOscillation T center R r) :
    ∃ t∈ball (0 : E d) r, ∃ i : Fin d, ∃ g : E d → ℝ,
      LipschitzWith ⟨L,hL.1.le⟩ g ∧ EqOn (fun x => T.inverse x i) g T.cell ∧
      η^2<(d : ℝ)*(physicalL2Size (cutoffGradientDifference χ g t))^2 := by
  classical
  choose g hg he using fun i : Fin d => exists_inverse_coordinate_extension T hL i
  have hdR : 0<(d : ℝ) := by exact_mod_cast hd
  have hpos : 0<volume (ball (0 : E d) r) :=
    isOpen_ball.measure_pos volume ⟨0,mem_ball_self hr⟩
  have hfin : volume (ball (0 : E d) r)≠⊤ := isBounded_ball.measure_lt_top.ne
  have hV : 0<(volume (ball (0 : E d) r)).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  have hsel : ∃ t∈ball (0 : E d) r, ∃ i : Fin d,
      η^2<(d : ℝ)*(physicalL2Size (cutoffGradientDifference χ (g i) t))^2 := by
    by_contra! hn
    have hb (t : E d) (ht : t∈ball (0 : E d) r) :
        inverseOscillationSlice T center R t≤η^2 := by
      calc
        _ ≤ ∑ i : Fin d, (physicalL2Size (cutoffGradientDifference χ (g i) t))^2 :=
          inverseOscillationSlice_le_cutoff_sizes T hL g hg he hχ hs hcap
            center R hr hinside hplateau ht
        _ ≤ ∑ _i : Fin d, η^2/(d : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          apply (le_div_iff₀ hdR).mpr
          simpa only [mul_comm] using hn t ht i
        _ = η^2 := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          field_simp [hdR.ne'] <;> ring
    by_cases hi : IntegrableOn (inverseOscillationSlice T center R)
        (ball (0 : E d) r) volume
    · have hc : IntegrableOn (fun _ : E d => η^2) (ball (0 : E d) r) volume :=
        integrableOn_const hfin
      have hbound := integral_mono_ae hi hc
        (Eventually.mono (ae_restrict_mem isOpen_ball.measurableSet) hb)
      have hbound' : (∫ t in ball (0 : E d) r, inverseOscillationSlice T center R t)≤
          (volume (ball (0 : E d) r)).toReal*η^2 := by
        simpa only [setIntegral_const,smul_eq_mul] using! hbound
      have hmean := mul_le_mul_of_nonneg_left hbound' (inv_nonneg.mpr hV.le)
      have hcancel : (volume (ball (0 : E d) r)).toReal⁻¹*
          ((volume (ball (0 : E d) r)).toReal*η^2)=η^2 := by
        field_simp [hV.ne'] <;> ring
      rw [hcancel] at hmean
      exact (not_lt_of_ge hmean) hosc
    · have he0 : rawInverseOscillation T center R r=0 := by
        rw [rawInverseOscillation,integral_undef hi,mul_zero]
      rw [he0] at hosc
      exact (not_lt_of_ge (sq_nonneg η)) hosc
  obtain ⟨t,ht,i,hi⟩ := hsel
  exact ⟨t,ht,i,g i,hg i,he i,hi⟩

end RitzPk.Completion.Geometry.Host
