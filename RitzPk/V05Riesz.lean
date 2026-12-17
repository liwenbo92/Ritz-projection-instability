import RitzPk.V05AffineInverse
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

theorem prod_integrable (hK : IsCompact K) (p q : P) :
    IntegrableOn (fun x => p x * q x) K volume :=
  (p.continuous_of_finiteDimensional.mul q.continuous_of_finiteDimensional).continuousOn.integrableOn_compact hK

theorem aff_add (p q : P) (x : V) : (p+q) x = p x + q x := rfl
theorem aff_smul (a : ℝ) (p : P) (x : V) : (a • p) x = a * p x := rfl

def gram (hK : IsCompact K) : P →ₗ[ℝ] Module.Dual ℝ P where
  toFun p := {
    toFun := fun q => ∫ x in K, p x * q x
    map_add' := fun q r => by
      simp only [aff_add,mul_add]
      exact integral_add (prod_integrable hK p q) (prod_integrable hK p r)
    map_smul' := fun a q => by
      simp only [aff_smul,smul_eq_mul,RingHom.id_apply,mul_left_comm (p _) a]
      rw [integral_const_mul] }
  map_add' p q := by
    ext r
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,aff_add,add_mul]
    exact integral_add (prod_integrable hK p r) (prod_integrable hK q r)
  map_smul' a p := by
    ext r
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,aff_smul,
      smul_eq_mul,RingHom.id_apply,mul_assoc,integral_const_mul]

theorem area_pos (hK : IsCompact K) (hi : (interior K).Nonempty) : 0 < volume.real K :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
    (measure_mono interior_subset)).ne' hK.measure_lt_top.ne

theorem gram_injective (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    Function.Injective (gram hK) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p hp
  have he : (∫ x in K, p x * p x) = 0 := DFunLike.congr_fun hp p
  simp_rw [← sq] at he
  apply AffineMap.ext_on (hc.interior_nonempty_iff_affineSpan_eq_top.mp hi)
  intro x hx
  have h := affine_inverse hK hc p hx
  rw [he,mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h (area_pos hK hi)) (sq_nonneg _))

theorem affine_riesz (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (z : V) :
    ∃ δ : P, ∀ p : P, (∫ x in K, δ x * p x) = p z := by
  let ev : Module.Dual ℝ P := {
    toFun := fun p => p z
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=gram hK) (by simp)).mp (gram_injective hK hc hi)
  obtain ⟨δ,hδ⟩ := hs ev
  exact ⟨δ,fun p => DFunLike.congr_fun hδ p⟩

end RitzPk.PlanarV5
