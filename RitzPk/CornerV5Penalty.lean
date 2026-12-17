import Mathlib.MeasureTheory.Integral.Bochner.Set
import RitzPk.CornerV5Volume
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))

open Weights

open MeasureTheory

def normal (m : ℕ) := chart m (0,1)

theorem normal_ne (m : ℕ) : normal m ≠ 0 := by
  intro h
  have he : ((0 : Fin (m+1) → ℝ),(1:ℝ)) = 0 :=
    chart_inj m (h.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd he : (1:ℝ) = 0)

theorem jump_identity (ε : ℝ) (l : V →L[ℝ] ℝ) (c x y : ℝ)
    (ha : l (top m) + c = x) (hb : l (bot m) + c = y)
    (hw : ∀ i : I, l (mid ε i) + c = 0) :
    ((m:ℝ)+1)*(2*x+y) = -(3*ε*l (normal m)) := by
  let u : Weights m := ⟨2*((m:ℝ)+1), (m:ℝ)+1,fun _ => 0⟩
  let v : Weights m := u.slide 1
  have h : point ε v = point ε u + (3*ε) • normal m := by
    unfold point normal v
    rw [proj_slide,← map_smul,← map_add]
    congr 1
    ext <;> simp [slide]
    ring
  have ht := congrArg l h
  rw [point_eq,point_eq,map_add,map_add,map_add,map_add,map_add,map_sum,map_sum] at ht
  have hv : v = ⟨0,0,fun _ => 3⟩ := by simp [v,u,slide]
  rw [hv] at ht
  have hw' (i : I) : l (mid ε i) = -c := by linarith [hw i]
  simp [u,map_smul,hw'] at ht
  rw [← ha,← hb]
  linarith

def penaltyConstant (m : ℕ) := volume.real (thin m 1) *
  ((((m:ℝ)+1)/(3*‖normal m‖))^2)

theorem penalty_pos (m : ℕ) : 0 < penaltyConstant m := by
  have h := volume_pos m
  have hn := norm_pos_iff.mpr (normal_ne m)
  unfold penaltyConstant
  positivity

theorem thin_penalty {ε : ℝ} (hε : 0 < ε) (l : V →L[ℝ] ℝ) (c x y : ℝ)
    (ha : l (top m) + c = x) (hb : l (bot m) + c = y)
    (hw : ∀ i : I, l (mid ε i) + c = 0) :
    penaltyConstant m / ε * (2*x+y)^2 ≤ ∫ _x in thin m ε, ‖l‖^2 := by
  have hn := norm_pos_iff.mpr (normal_ne m)
  have hj := jump_identity ε l c x y ha hb hw
  have hh : ‖((m:ℝ)+1)*(2*x+y)‖ ≤ 3*ε*(‖l‖*‖normal m‖) := by
    rw [hj,norm_neg,norm_mul,Real.norm_of_nonneg (show 0 ≤ 3*ε by positivity)]
    exact mul_le_mul_of_nonneg_left (l.le_opNorm _) (by positivity)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [Real.norm_eq_abs,sq_abs] at hs
  have hv := mul_le_mul_of_nonneg_left hs (volume_pos m).le
  rw [setIntegral_const,smul_eq_mul,thin_volume m hε]
  unfold penaltyConstant
  field_simp
  linarith

end RitzPk.CornerV5
