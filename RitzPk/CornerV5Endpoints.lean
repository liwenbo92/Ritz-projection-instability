import RitzPk.CornerV5Circuit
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

theorem extremal (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj) :
    (u.axis → u.w 0 ≤ v.w 0) ∧ (u.base → v.w 0 ≤ u.w 0) := by
  obtain ⟨t,rfl,_⟩ := unique_relation (hu.1.trans hv.1.symm) hp
  obtain ⟨_,ha,hb,hw⟩ := hv
  simp only [slide] at *
  constructor
  · rintro ⟨i,hi⟩
    linarith [hw i]
  · intro h
    suffices t ≤ 0 by linarith
    by_contra! ht
    have hpos := mul_pos (show 0 < (m:ℝ)+1 by positivity) ht
    rcases h with h|h <;> linarith

theorem axis_end (hu : u.valid) :
    ∃ v : Weights m, v.valid ∧ v.proj = u.proj ∧ v.axis := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ u.w univ_nonempty
  have hw := hu.2.2.2 i
  refine ⟨u.slide (-u.w i/3),⟨(total_slide _ _).trans hu.1,?_,?_,?_⟩,
    proj_slide _ _,i,?_⟩
  · simp only [slide]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith)).trans hu.2.1)
  · simp only [slide]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith)).trans hu.2.2.1)
  · intro j
    simp only [slide]
    linarith [hi j (mem_univ _)]
  · simp only [slide]
    ring

theorem base_end (hu : u.valid) :
    ∃ v : Weights m, v.valid ∧ v.proj = u.proj ∧ v.base := by
  let t := min (u.a/2) u.b / ((m:ℝ)+1)
  have ha := hu.2.1
  have hb := hu.2.2.1
  have ht : 0 ≤ t := by unfold t;positivity
  have he : ((m:ℝ)+1)*t = min (u.a/2) u.b := by unfold t; field_simp
  refine ⟨u.slide t,⟨(total_slide _ _).trans hu.1,?_,?_,?_⟩,proj_slide _ _,?_⟩
  · simp only [slide]
    linarith [min_le_left (u.a/2) u.b]
  · simp only [slide]
    linarith [min_le_right (u.a/2) u.b]
  · exact fun j => add_nonneg (hu.2.2.2 j) (by positivity)
  · simp only [base,slide]
    rcases min_choice (u.a/2) u.b with h|h
    · left;linarith
    · right;linarith

theorem strict_between (hu : u.valid) (hv : v.valid) (hp : u.proj = v.proj)
    (ha : u.axis) (hb : v.base) (w : Weights m) (hw : w.valid) (he : w.proj = u.proj) :
    w.positive ↔ u.w 0 < w.w 0 ∧ w.w 0 < v.w 0 := by
  obtain ⟨s,rfl,_⟩ := unique_relation (hu.1.trans hw.1.symm) he.symm
  obtain ⟨t,rfl,_⟩ := unique_relation (hu.1.trans hv.1.symm) hp
  simp only [positive,slide,base] at *
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨i,hi⟩ := ha
    have h : s < t := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m:ℝ)+1 by positivity)
      rcases hb with h|h <;> linarith
    constructor <;> linarith [h₃ i]
  · rintro ⟨hs,ht⟩
    have h := mul_lt_mul_of_pos_left (show s < t by linarith)
      (show 0 < (m:ℝ)+1 by positivity)
    obtain ⟨_,h₁,h₂,_⟩ := hv
    exact ⟨by linarith,by linarith,fun i => by linarith [hu.2.2.2 i]⟩

end Weights

end RitzPk.CornerV5
