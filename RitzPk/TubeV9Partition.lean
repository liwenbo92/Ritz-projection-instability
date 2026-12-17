import RitzPk.TubeV9Half
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A) [NeZero d]

omit [NeZero d] in
theorem halfTime : |-(B.T/2)| ≤ B.T := by
  rw [abs_neg,abs_of_pos (half_pos B.time_pos)]; linarith [B.time_pos]

theorem cut_inside : closure (innerDomain B : Set (E d)) ⊆ (B.proxy : Set (E d)) := by
  change closure (cut B '' (B.proxy : Set (E d))) ⊆ _
  rw [← Homeomorph.image_closure]
  rintro _ ⟨p,hp,rfl⟩
  rw [B.proxy_closure] at hp
  rw [B.mem_proxy,cut_apply]
  by_contra! he
  have hm := A.ray_dist p (-(B.T/2))
  rw [abs_neg,abs_of_pos (half_pos B.time_pos)] at hm
  obtain ⟨hl,hu⟩ := B.offset p
  have h := B.lip (A.ray p (-(B.T/2))) p
  have hnear : |A.f p| ≤ A.r := by
    have hc := mul_pos A.c_pos B.time_pos
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hp,he,hm,h,hc,B.allowance,B.travel,B.short,A.r_pos]
  have hstep := B.rise_g (s := -(B.T/2)) (t := 0) hnear
    ((halfTime B).trans (by linarith [B.time_pos]))
    (show |(0:ℝ)| ≤ 2*B.T by rw [abs_zero]; linarith [B.time_pos])
    (neg_nonpos.mpr (half_pos B.time_pos).le)
  rw [A.ray_zero] at hstep
  linarith only [hp,he,hstep,mul_pos A.c_pos B.time_pos]

def shell := {x | ∃ p, B.g p = 0 ∧ ∃ s, -(B.T/2) ≤ s ∧ s < 0 ∧ x = A.ray p s}

theorem partition :
    (B.proxy : Set (E d)) = (innerDomain B : Set (E d)) ∪ shell B ∧
      Disjoint (innerDomain B : Set (E d)) (shell B) := by
  have ht := B.time_pos
  constructor
  · apply Subset.antisymm
    · intro x hx
      by_cases h : x ∈ (innerDomain B : Set (E d))
      · exact Or.inl h
      have hu : 0 ≤ B.g ((cut B).symm x) := by
        by_contra! hn
        exact h ⟨_,(B.mem_proxy _).mpr hn,(cut B).apply_symm_apply x⟩
      have hv := B.outward ((B.ambient B.T B.abs_right).symm x)
        (by rw [B.ray_inverse]; exact ((A.inside x).mp (B.proxy_subset hx)).le)
      obtain ⟨p,s,⟨l,u⟩,hp,rfl⟩ := B.cross (halfTime B) B.abs_right (by linarith) x hu hv.le
      have hs : |s| ≤ B.T := abs_le.mpr ⟨by linarith,u⟩
      exact Or.inr ⟨p,hp,s,l,(B.ray_in_proxy hp hs).mp hx,rfl⟩
    · rintro x (hx|⟨p,hp,s,l,u,rfl⟩)
      · exact cut_inside B (subset_closure hx)
      · exact (B.ray_in_proxy hp (abs_le.mpr ⟨by linarith,by linarith⟩)).mpr u
  · rw [Set.disjoint_left]
    rintro x hx ⟨p,hp,s,l,u,rfl⟩
    have hs : |s| ≤ B.T := abs_le.mpr ⟨by linarith,by linarith⟩
    have a : 0 ≤ B.g ((cut B).symm (A.ray p s)) :=
      (mul_nonneg (half_pos A.c_pos).le (sub_nonneg.mpr l)).trans
        ((endpoint B hp hs (halfTime B)).1 l)
    obtain ⟨y,hy,he⟩ := hx
    rw [← he,Homeomorph.symm_apply_apply] at a
    exact a.not_gt ((B.mem_proxy y).mp hy)

theorem fixed_cut (Y : Base Ω) (H : Height Y K) :
    EqOn H.home id (closure (innerDomain Y.B : Set (E d))) := by
  intro x hx
  change H.lift x = x
  by_cases h : x ∈ band Y.B
  · obtain ⟨p,hp,s,hs,rfl⟩ := h
    change _ ∈ closure (cut Y.B '' (Y.B.proxy : Set (E d))) at hx
    rw [← Homeomorph.image_closure] at hx
    obtain ⟨y,hy,he⟩ := hx
    have a : s ≤ -(Y.B.T/2) := by
      by_contra! hh
      have hu : 0 < Y.B.g ((cut Y.B).symm (Y.A.ray p s)) :=
        (mul_pos (half_pos Y.A.c_pos) (sub_pos.mpr hh)).trans_le
          ((endpoint Y.B hp hs (halfTime Y.B)).1 hh.le)
      rw [← he,Homeomorph.symm_apply_apply] at hu
      exact hu.not_ge ((Y.B.proxy_closure y).mp hy)
    rw [H.on_ray hp hs,Height.v,outside _ (by linarith [neg_le_abs s,Y.B.time_pos])]
  exact H.off h
end RitzPk.FitV9.Tube
end
