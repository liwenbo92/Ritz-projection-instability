import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
Volume and literal Euclidean affine energy of the upper suspension cone.
The product measure on the height/base coordinates is transported to the
Euclidean L2 product before using the gradient norm.
-/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis
open Set MeasureTheory
open scoped Pointwise Interval RealInnerProductSpace

abbrev ConeBase (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev ConeEuclidean (m : ℕ) := WithLp 2 (ℝ × ConeBase m)

def upperConeProd {m : ℕ} (T : Set (ConeBase m)) (L : ℝ) : Set (ℝ × ConeBase m) :=
  {p | p.1 ∈ Icc 0 L ∧ p.2 ∈ (1 - p.1 / L) • T}

theorem upperConeProd_eq_image {m : ℕ} (T : Set (ConeBase m)) (L : ℝ) :
    upperConeProd T L =
      (fun p : ℝ × ConeBase m => (p.1, (1 - p.1 / L) • p.2)) '' (Icc 0 L ×ˢ T) := by
  ext p
  rcases p with ⟨z, x⟩
  constructor
  · rintro ⟨hz, y, hy, hxy⟩
    change (1 - z / L) • y = x at hxy
    exact ⟨(z, y), ⟨hz, hy⟩, Prod.ext rfl hxy⟩
  · rintro ⟨⟨z', y⟩, ⟨hz', hy⟩, h⟩
    cases h
    exact ⟨hz', y, hy, rfl⟩

theorem isCompact_upperConeProd {m : ℕ} {T : Set (ConeBase m)} (hT : IsCompact T) (L : ℝ) :
    IsCompact (upperConeProd T L) := by
  rw [upperConeProd_eq_image]
  apply (isCompact_Icc.prod hT).image
  fun_prop

theorem integral_coneProfile (m : ℕ) {L : ℝ} (hL : 0 < L) :
    (∫ z in 0..L, (1 - z / L) ^ m) = L / (m + 1) := by
  have h := intervalIntegral.inv_mul_integral_comp_sub_div
    (a := (0 : ℝ)) (b := L) (f := fun x => x ^ m) L 1
  simp only [div_self hL.ne', sub_self, zero_div, sub_zero, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero] at h
  calc
    (∫ z in 0..L, (1 - z / L) ^ m) = L * (L⁻¹ * ∫ z in 0..L, (1 - z / L) ^ m) := by
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    _ = L / (m + 1) := by rw [h]; ring

theorem volume_real_upperConeProd {m : ℕ} {T : Set (ConeBase m)}
    (hT : IsCompact T) {L : ℝ} (hL : 0 < L) :
    volume.real (upperConeProd T L) = (L / (m + 1)) * volume.real T := by
  let U := upperConeProd T L
  have hU := isCompact_upperConeProd hT L
  have hm : MeasurableSet U := hU.measurableSet
  have hint : IntegrableOn (fun _ : ℝ × ConeBase m => (1 : ℝ)) U volume :=
    continuous_const.continuousOn.integrableOn_compact hU
  have hslice (z : ℝ) :
      (∫ x : ConeBase m, U.indicator (fun _ => (1 : ℝ)) (z, x)) =
        (Icc (0 : ℝ) L).indicator (fun z => (1 - z / L) ^ m * volume.real T) z := by
    by_cases hz : z ∈ Icc (0 : ℝ) L
    · rw [indicator_of_mem hz]
      have hf : (fun x : ConeBase m => U.indicator (fun _ => (1 : ℝ)) (z, x)) =
          ((1 - z / L) • T).indicator (fun _ => 1) := by
        funext x
        have he : (z, x) ∈ U ↔ x ∈ (1 - z / L) • T :=
          ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
        by_cases hx : x ∈ (1 - z / L) • T
        · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
        · rw [indicator_of_notMem (fun h => hx (he.mp h)), indicator_of_notMem hx]
      rw [hf, integral_indicator (hT.smul _).measurableSet, integral_const]
      have hc : 0 ≤ 1 - z / L := sub_nonneg.mpr ((div_le_one hL).mpr hz.2)
      simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
        Measure.addHaar_smul_of_nonneg volume hc, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc _)]
    · have hf : (fun x : ConeBase m => U.indicator (fun _ => (1 : ℝ)) (z, x)) = 0 := by
        funext x
        exact indicator_of_notMem (show (z, x) ∉ U from fun h => hz h.1) _
      rw [hf, indicator_of_notMem hz]
      simp
  calc
    volume.real (upperConeProd T L) = ∫ _ in U, (1 : ℝ) := by simp [U]
    _ = ∫ z in Icc (0 : ℝ) L, (1 - z / L) ^ m * volume.real T := by
      rw [← integral_indicator hm]
      change (∫ p : ℝ × ConeBase m, U.indicator (fun _ => (1 : ℝ)) p
        ∂((volume : Measure ℝ).prod (volume : Measure (ConeBase m)))) = _
      rw [integral_prod _ (hint.integrable_indicator hm)]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Icc]
    _ = (L / (m + 1)) * volume.real T := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_mul_const, integral_coneProfile m hL]

def upperConeEuclidean {m : ℕ} (T : Set (ConeBase m)) (L : ℝ) : Set (ConeEuclidean m) :=
  WithLp.ofLp ⁻¹' upperConeProd T L

theorem volume_real_upperConeEuclidean {m : ℕ} {T : Set (ConeBase m)}
    (hT : IsCompact T) {L : ℝ} (hL : 0 < L) :
    volume.real (upperConeEuclidean T L) = (L / (m + 1)) * volume.real T := by
  have h := (WithLp.volume_preserving_ofLp ℝ (ConeBase m)).map_eq
  have hm := (isCompact_upperConeProd hT L).measurableSet
  have he : volume (upperConeEuclidean T L) = volume (upperConeProd T L) := by
    unfold upperConeEuclidean
    rw [← Measure.map_apply (WithLp.volume_preserving_ofLp ℝ (ConeBase m)).measurable hm, h]
  rw [show volume.real (upperConeEuclidean T L) = volume.real (upperConeProd T L)
    from congrArg ENNReal.toReal he]
  exact volume_real_upperConeProd hT hL

def upperConeGradient {m : ℕ} (g : ConeBase m) (b α L : ℝ) : ConeEuclidean m :=
  WithLp.toLp 2 ((α - b) / L, g)

def upperConeValue {m : ℕ} (g : ConeBase m) (b α L : ℝ) (p : ConeEuclidean m) : ℝ :=
  innerSL ℝ (upperConeGradient g b α L) p + b

theorem hasFDerivAt_upperConeValue {m : ℕ} (g : ConeBase m) (b α L : ℝ) (p : ConeEuclidean m) :
    HasFDerivAt (upperConeValue g b α L) (innerSL ℝ (upperConeGradient g b α L)) p :=
  ((innerSL ℝ (upperConeGradient g b α L)).hasFDerivAt (x := p)).add_const b

theorem upperConeValue_base {m : ℕ} (g x : ConeBase m) (b α L : ℝ) :
    upperConeValue g b α L (WithLp.toLp 2 (0, x)) = inner ℝ g x + b := by
  simp [upperConeValue, upperConeGradient, innerSL_apply_apply]

theorem upperConeValue_apex {m : ℕ} (g : ConeBase m) (b α : ℝ) {L : ℝ} (hL : 0 < L) :
    upperConeValue g b α L (WithLp.toLp 2 (L, (0 : ConeBase m))) = α := by
  simp only [upperConeValue, upperConeGradient, innerSL_apply_apply, WithLp.prod_inner_apply,
    inner_zero_right, add_zero, RCLike.inner_apply, RCLike.conj_to_real]
  rw [mul_comm L, div_mul_cancel₀ _ hL.ne', sub_add_cancel]

theorem upperConeGradient_norm_sq {m : ℕ} (g : ConeBase m) (b α L : ℝ) :
    ‖upperConeGradient g b α L‖ ^ 2 = ‖g‖ ^ 2 + ((α - b) / L) ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [upperConeGradient, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  ring

theorem upperCone_energy {m : ℕ} {T : Set (ConeBase m)} (hT : IsCompact T)
    {L : ℝ} (hL : 0 < L) (g : ConeBase m) (b α : ℝ) :
    (∫ _ in upperConeEuclidean T L, ‖upperConeGradient g b α L‖ ^ 2) =
      (L * volume.real T / (m + 1)) * ‖g‖ ^ 2 +
        (volume.real T / ((m + 1) * L)) * (α - b) ^ 2 := by
  rw [integral_const, smul_eq_mul]
  simp only [Measure.real, Measure.restrict_apply_univ]
  change volume.real (upperConeEuclidean T L) * ‖upperConeGradient g b α L‖ ^ 2 = _
  rw [volume_real_upperConeEuclidean hT hL,
    upperConeGradient_norm_sq]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold Measure.real
  field_simp [hL.ne', hm]

end RitzMain.Analysis
