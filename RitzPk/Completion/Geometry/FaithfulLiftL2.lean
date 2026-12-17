import RitzPk.Completion.Core.CoordinateNecessityMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Ambient composition on the genuine L² classes

For e carrying the original open set to the computed one, transport is
composition with e.symm. The forward Lipschitz bound alone pays for
exceptional sets and volume distortion. No Jacobian identity is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.FaithfulLift
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {d : ℕ} (e : E d ≃ₜ E d) {K : ℝ≥0}

theorem ae_symm (hf : LipschitzWith K e) {P : E d → Prop}
    (hP : ∀ᵐ x ∂volume, P x) : ∀ᵐ x ∂volume, P (e.symm x) := by
  have hN : volume {x : E d | ¬ P x} = 0 := ae_iff.mp hP
  have hi := Host.lipschitzOn_image_null hf.lipschitzOnWith hN
  apply ae_iff.mpr
  apply measure_mono_null _ hi
  intro x hx
  exact ⟨e.symm x,hx,e.apply_symm_apply x⟩

theorem symm_volume_le (hf : LipschitzWith K e) :
    Measure.map e.symm volume ≤ (K : ℝ≥0∞)^d • (volume : Measure (E d)) := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply e.symm.continuous.measurable hA,Measure.smul_apply]
  have hset : e.symm ⁻¹' A = e '' A := by
    ext x
    constructor
    · exact fun hx => ⟨e.symm x,hx,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,e.symm_apply_apply] using hy
  rw [hset]
  exact CoordinateNecessity.lipschitzOn_volume_image_le hf.lipschitzOnWith

def factor (d : ℕ) (K : ℝ≥0) : ℝ≥0∞ := ((K : ℝ≥0∞)^d) ^ (1/(2:ℝ≥0∞)).toReal

theorem factor_finite (d : ℕ) (K : ℝ≥0) : factor d K ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (by rw [← ENNReal.coe_pow]; exact ENNReal.coe_ne_top)

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem eLpNorm_symm_le (hf : LipschitzWith K e)
    (f : Lp V 2 (volume : Measure (E d))) :
    eLpNorm (fun x => f (e.symm x)) 2 volume ≤ factor d K * eLpNorm f 2 volume := by
  calc
    _ = eLpNorm f 2 (Measure.map e.symm volume) :=
      (eLpNorm_map_measure (Lp.stronglyMeasurable f).aestronglyMeasurable
        e.symm.continuous.measurable.aemeasurable).symm
    _ ≤ eLpNorm f 2 ((K : ℝ≥0∞)^d • volume) :=
      eLpNorm_mono_measure _ (symm_volume_le e hf)
    _ ≤ _ := eLpNorm_smul_measure_le ((K : ℝ≥0∞)^d) _ 2 volume

theorem memLp_symm (hf : LipschitzWith K e) (f : Lp V 2 (volume : Measure (E d))) :
    MemLp (fun x => f (e.symm x)) 2 volume :=
  ⟨((Lp.stronglyMeasurable f).comp_measurable e.symm.continuous.measurable).aestronglyMeasurable,
    lt_of_le_of_lt (eLpNorm_symm_le e hf f)
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (factor_finite d K) (Lp.memLp f).eLpNorm_ne_top))⟩

def pushL2 (hf : LipschitzWith K e) (f : Lp V 2 (volume : Measure (E d))) :
    Lp V 2 (volume : Measure (E d)) :=
  (memLp_symm e hf f).toLp (fun x => f (e.symm x))

theorem pushL2_ae (hf : LipschitzWith K e) (f : Lp V 2 (volume : Measure (E d))) :
    pushL2 e hf f =ᵐ[volume] fun x => f (e.symm x) :=
  MemLp.coeFn_toLp (memLp_symm e hf f)

theorem pushL2_bound (hf : LipschitzWith K e) (f : Lp V 2 (volume : Measure (E d))) :
    ‖pushL2 e hf f‖ ≤ (factor d K).toReal * ‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (pushL2_ae e hf f)]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (factor_finite d K)
    (Lp.memLp f).eLpNorm_ne_top) (eLpNorm_symm_le e hf f)
  rw [ENNReal.toReal_mul] at h
  exact h

theorem pushL2_sub (hf : LipschitzWith K e) (f g : Lp V 2 (volume : Measure (E d))) :
    pushL2 e hf (f-g) = pushL2 e hf f - pushL2 e hf g := by
  apply Lp.ext
  filter_upwards [pushL2_ae e hf (f-g),ae_symm e hf (Lp.coeFn_sub f g),
    Lp.coeFn_sub (pushL2 e hf f) (pushL2 e hf g),pushL2_ae e hf f,pushL2_ae e hf g]
    with x hdiff hin hout h1 h2
  rw [hdiff,hin,hout,Pi.sub_apply,Pi.sub_apply,h1,h2]

end
end RitzPk.Completion.Geometry.FaithfulLift
