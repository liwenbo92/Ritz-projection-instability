import RitzPk.CornerV5Endpoints
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}
local notation "I" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+2))

namespace Weights

variable {u v : Weights m}

theorem same (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj)
    (he : u.w 0 = v.w 0) : u = v := by
  obtain ⟨s,rfl,_⟩ := unique_relation (hu.1.trans hv.1.symm) hp
  simp only [slide] at he
  rw [show s = 0 by linarith]
  simp [slide]

theorem same_side (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj)
    (he : u.axis ∧ v.axis ∨ u.base ∧ v.base) : u = v := by
  apply same hu hv hp
  obtain ⟨h₁,h₂⟩ := extremal hu hv hp
  obtain ⟨h₃,h₄⟩ := extremal hv hu hp.symm
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · exact le_antisymm (h₁ a) (h₃ b)
  exact le_antisymm (h₄ b) (h₂ a)

theorem fill (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj)
    (ha : u.axis) (hb : v.base) {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    (∃ w : Weights m, w.valid ∧ w.proj = u.proj ∧ ε*w.w 0 = z) ↔
      ε*u.w 0 ≤ z ∧ z ≤ ε*v.w 0 := by
  constructor
  · rintro ⟨w,hw,he,rfl⟩
    exact ⟨mul_le_mul_of_nonneg_left ((extremal hu hw he.symm).1 ha) hε.le,
      mul_le_mul_of_nonneg_left ((extremal hv hw (hp.symm.trans he.symm)).2 hb) hε.le⟩
  rintro ⟨hl,hr⟩
  obtain ⟨t,rfl,_⟩ := unique_relation (hu.1.trans hv.1.symm) hp
  let s := (z/ε-u.w 0)/3
  have hs : ε*(u.w 0+3*s) = z := by unfold s;field_simp;ring
  have h₁ := le_of_mul_le_mul_left (hl.trans hs.symm.le) hε
  have h₂ := le_of_mul_le_mul_left (hs.le.trans hr) hε
  simp only [slide] at h₂
  have h := mul_le_mul_of_nonneg_left (show s ≤ t by linarith)
    (show 0 ≤ (m:ℝ)+1 by positivity)
  obtain ⟨_,h₃,h₄,_⟩ := hv
  refine ⟨u.slide s,⟨(total_slide _ _).trans hu.1,?_,?_,?_⟩,proj_slide _ _,hs⟩
  · simp only [slide] at *
    linarith
  · simp only [slide] at *
    linarith
  · intro j
    simp only [slide]
    linarith [hu.2.2.2 j]

theorem gap (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj)
    (ha : u.axis) (hb : v.base) :
    u.w 0 < v.w 0 ↔ ∃ w : Weights m, w.valid ∧ w.proj = u.proj ∧ w.positive := by
  constructor
  · intro h
    obtain ⟨w,hw,he,hw'⟩ := (fill hu hv hp ha hb one_pos ((u.w 0+v.w 0)/2)).mpr
      ⟨by linarith,by linarith⟩
    exact ⟨w,hw,he,(strict_between hu hv hp ha hb w hw he).mpr ⟨by linarith,by linarith⟩⟩
  rintro ⟨w,hw,he,h⟩
  exact lt_trans ((strict_between hu hv hp ha hb w hw he).mp h).1
    ((strict_between hu hv hp ha hb w hw he).mp h).2

end Weights

end RitzPk.CornerV5
