import RitzPk.CornerV5Green
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {K : Set V}

theorem affine_inverse (hK : IsCompact K) (hc : Convex ℝ K)
    (p : P) {z : V} (hz : z ∈ K) :
    volume.real K * (p z)^2 ≤ 64 * ∫ y in K, (p y)^2 := by
  have hp := p.continuous_of_finiteDimensional
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn ⟨z,hz⟩ hp.abs.continuousOn
  let A := AffineMap.homothety x (1/4:ℝ)
  let S := A '' K
  have hS : IsCompact S := hK.image A.continuous_of_finiteDimensional
  have hsub : S ⊆ K := by
    rintro _ ⟨y,hy,rfl⟩
    rw [show A y = AffineMap.lineMap x y (1/4:ℝ) from rfl,
      AffineMap.lineMap_apply_module]
    exact hc hx hy (by norm_num) (by norm_num) (by ring)
  have hl (y : V) (hy : y ∈ S) : (p z)^2/4 ≤ (p y)^2 := by
    obtain ⟨w,hw,rfl⟩ := hy
    have h1 : |p w| ≤ |p x| := hmax hw
    have h2 : |p z| ≤ |p x| := hmax hz
    rw [show A w = AffineMap.lineMap x w (1/4:ℝ) from rfl,
      p.apply_lineMap,AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul]
    have h3 : (p w)^2 ≤ (p x)^2 := sq_le_sq.mpr h1
    have h4 : (p z)^2 ≤ (p x)^2 := sq_le_sq.mpr h2
    nlinarith [sq_nonneg (p w + p x)]
  have hi : IntegrableOn (fun y => p y ^ 2) K volume :=
    (hp.pow 2).continuousOn.integrableOn_compact hK
  have hlo := setIntegral_mono_on (μ:=volume)
    (integrableOn_const hS.measure_lt_top.ne) (hi.mono_set hsub) hS.measurableSet hl
  have hup := setIntegral_mono_set (s:=S) hi (ae_of_all _ (fun y => sq_nonneg (p y)))
    (ae_of_all _ (fun _ h => hsub h))
  have hv : volume.real S = (1/16)*volume.real K := by
    unfold S A
    rw [Measure.real_def,Measure.real_def,Measure.addHaar_image_homothety,ENNReal.toReal_mul]
    norm_num [E]
  rw [setIntegral_const,smul_eq_mul,hv] at hlo
  linarith

end RitzPk.PlanarV5
