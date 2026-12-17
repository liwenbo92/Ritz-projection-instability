import RitzPk.Completion.Public.FlowHeightC2
import RitzPk.Completion.Public.NormalizedStrip

/-! A uniformly controlled change of time on the entire true strip.
Both endpoints remain fixed. No time derivative is used. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry FixedFlowHeight Set Metric
open scoped NNReal Classical Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {h : E d → ℝ → ℝ} {K : ℝ}

local notation "Γ" => frontier (P.proxy : Set (E d))
local notation "I" => Icc (0:ℝ) 1

structure Reparam (P : FixedFlowHeight Ω) (h : E d → ℝ → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  zero : ∀ p ∈ frontier (P.proxy : Set (E d)), h p 0 = 0
  one : ∀ p ∈ frontier (P.proxy : Set (E d)), h p 1 = P.height p
  vertical : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
    t-s ≤ K*(h p t-h p s) ∧ h p t-h p s ≤ K*(t-s)
  horizontal : ∀ t ∈ I, ∀ p ∈ frontier (P.proxy : Set (E d)),
    ∀ q ∈ frontier (P.proxy : Set (E d)), dist (h p t) (h q t) ≤ K * dist p q

namespace Reparam
section
variable (H : Reparam P h K)
include H

theorem mono (p) (hp : p ∈ Γ) : MonotoneOn (h p) I := by
  intro s hs t ht hst
  have hv := (H.vertical p hp s hs t ht hst).1
  by_contra! hn
  exact (mul_neg_of_pos_of_neg H.pos (sub_neg.mpr hn)).not_ge
    ((sub_nonneg.mpr hst).trans hv)

theorem range_time (p) (hp : p ∈ Γ) (t) (ht : t ∈ I) :
    h p t ∈ Icc 0 (P.height p) := by
  have hm := H.mono p hp
  exact ⟨(H.zero p hp).symm.trans_le (hm (left_mem_Icc.mpr zero_le_one) ht ht.1),
    (hm ht (right_mem_Icc.mpr zero_le_one) ht.2).trans_eq (H.one p hp)⟩

theorem vertical_dist (p) (hp : p ∈ Γ) (s) (hs : s ∈ I) (t) (ht : t ∈ I) :
    dist s t ≤ K * dist (h p s) (h p t) ∧ dist (h p s) (h p t) ≤ K * dist s t := by
  have aux (a) (ha : a ∈ I) (b) (hb : b ∈ I) (hab : a ≤ b) :
      dist b a ≤ K * dist (h p b) (h p a) ∧ dist (h p b) (h p a) ≤ K * dist b a := by
    simp only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr (H.mono p hp ha hb hab))]
    exact H.vertical p hp a ha b hb hab
  rcases le_total t s with hts|hst
  · exact aux t ht s hs hts
  · rw [dist_comm s t,dist_comm (h p s)]
    exact aux s hs t ht hst

theorem onto (p) (hp : p ∈ Γ) : Icc 0 (P.height p) ⊆ h p '' I := by
  have hl : LipschitzOnWith ⟨K,H.pos.le⟩ (h p) I :=
    LipschitzOnWith.of_dist_le_mul (fun s hs t ht => (H.vertical_dist p hp s hs t ht).2)
  have hi := intermediate_value_Icc (show (0:ℝ) ≤ 1 from zero_le_one) hl.continuousOn
  rw [H.zero p hp,H.one p hp] at hi
  exact hi

end

def cost (P : FixedFlowHeight Ω) (K : ℝ) :=
  (max 1 (max (K+K) (K*(1+K))) * P.metricConstant) * P.normalizedConstant P.heightLip + 2

theorem one_le_cost (P : FixedFlowHeight Ω) (K : ℝ) : 1 ≤ cost P K := by
  have h₁ := P.metricConstant_pos
  have h₂ := P.normalizedConstant_pos P.heightLip
  have h₃ : 0 < max 1 (max (K+K) (K*(1+K))) := zero_lt_one.trans_le (le_max_left _ _)
  unfold cost
  linarith only [mul_pos (mul_pos h₃ h₁) h₂]

/-- Pointwise extension by identity off the closed positive strip. -/
def changeTime (H : Reparam P h K) (y : E d) : E d :=
  if hy : ∃ x ∈ P.normalizedCylinder, P.normalizedFlow P.height x = y then
    P.flow (hy.choose.1,h hy.choose.1 hy.choose.2)
  else y

variable (H : Reparam P h K)

theorem evaluation (x : E d × ℝ) (hx : x ∈ P.normalizedCylinder) :
    H.changeTime (P.normalizedFlow P.height x) = P.flow (x.1,h x.1 x.2) := by
  have hy : ∃ a ∈ P.normalizedCylinder, P.normalizedFlow P.height a = P.normalizedFlow P.height x := ⟨x,hx,rfl⟩
  rw [changeTime,dif_pos hy]
  rw [P.actual_short.normalized_injective hy.choose_spec.1 hx hy.choose_spec.2]

theorem outside (x) (hx : x ∉ P.closedStrip P.height) : H.changeTime x = x := by
  rw [← P.actual_short.normalized_image] at hx
  change ¬∃ a ∈ P.normalizedCylinder, P.normalizedFlow P.height a = x at hx
  rw [changeTime,dif_neg hx]

theorem strip : H.changeTime '' P.closedStrip P.height = P.closedStrip P.height := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [← P.actual_short.normalized_image] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    rw [H.evaluation _ ha]
    exact ⟨(a.1,h a.1 a.2),⟨ha.1,H.range_time _ ha.1 _ ha.2⟩,rfl⟩
  · rintro _ ⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩
    obtain ⟨s,hs,rfl⟩ := H.onto p hp ht
    refine ⟨_,?_,H.evaluation (p,s) ⟨hp,hs⟩⟩
    rw [← P.actual_short.normalized_image]
    exact mem_image_of_mem _ (show (p,s) ∈ P.normalizedCylinder from ⟨hp,hs⟩)

theorem strip_dist (u) (hu : u ∈ P.closedStrip P.height)
    (v) (hv : v ∈ P.closedStrip P.height) :
    dist (H.changeTime u) (H.changeTime v) ≤ (cost P K - 2) * dist u v ∧
    dist u v ≤ (cost P K - 2) * dist (H.changeTime u) (H.changeTime v) := by
  rw [← P.actual_short.normalized_image] at hu hv
  obtain ⟨x,hx,rfl⟩ := hu
  obtain ⟨y,hy,rfl⟩ := hv
  rw [H.evaluation _ hx,H.evaluation _ hy]
  let F (z : E d × ℝ) := (z.1,h z.1 z.2)
  let C := max 1 (max (K+K) (K*(1+K)))
  have hC : 1 ≤ C := le_max_left _ _
  have hpos := zero_lt_one.trans_le hC
  have hc (a : ℝ) (ha : 0 ≤ a) : a ≤ C*a :=
    (one_mul a).symm.le.trans (mul_le_mul_of_nonneg_right hC ha)
  have ht (z) (hz : z ∈ P.normalizedCylinder) :
      F z ∈ Γ ×ˢ Icc (-P.a) P.R :=
    P.strip_subset_tube ⟨hz.1,(H.range_time _ hz.1 _ hz.2).1,
      (H.range_time _ hz.1 _ hz.2).2.trans (P.heightRange _ hz.1).2⟩
  obtain ⟨ha,hb⟩ := H.vertical_dist _ hx.1 _ hx.2 _ hy.2
  have hh := H.horizontal _ hy.2 _ hx.1 _ hy.1
  have hd : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hv : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have he : dist x.1 y.1 ≤ dist (F x) (F y) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hf : dist (h x.1 x.2) (h y.1 y.2) ≤ dist (F x) (F y) :=
    by rw [Prod.dist_eq]; exact le_max_right _ _
  have up : dist (F x) (F y) ≤ C * dist x y := by
    rw [Prod.dist_eq]
    refine max_le (hd.trans (hc _ dist_nonneg)) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show K+K ≤ C from (le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
    rw [add_mul]
    exact (dist_triangle _ (h x.1 y.2) _).trans (add_le_add
      (hb.trans (mul_le_mul_of_nonneg_left hv H.pos.le))
      (hh.trans (mul_le_mul_of_nonneg_left hd H.pos.le)))
  have down : dist x y ≤ C * dist (F x) (F y) := by
    rw [Prod.dist_eq]
    refine max_le (he.trans (hc _ dist_nonneg)) ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show K*(1+K) ≤ C from (le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)
    rw [mul_assoc,add_mul,one_mul]
    apply ha.trans
    apply mul_le_mul_of_nonneg_left _ H.pos.le
    exact (dist_triangle _ (h y.1 y.2) _).trans
      (add_le_add hf ((dist_comm _ _).le.trans (hh.trans (mul_le_mul_of_nonneg_left he H.pos.le))))
  obtain ⟨h₁,h₂⟩ := P.metric _ (ht _ hx) _ (ht _ hy)
  rw [div_le_iff₀ P.metricConstant_pos,mul_comm _ P.metricConstant] at h₁
  obtain ⟨h₃,h₄⟩ := P.actual_short.normalized_metric _ hx _ hy
  have hM := P.metricConstant_pos.le
  have hN := (P.normalizedConstant_pos P.heightLip).le
  unfold cost
  rw [add_sub_cancel_right]
  constructor
  · refine (h₂.trans (mul_le_mul_of_nonneg_left
      (up.trans (mul_le_mul_of_nonneg_left h₃ hpos.le)) hM)).trans_eq ?_
    unfold C
    ring
  · refine (h₄.trans (mul_le_mul_of_nonneg_left
      (down.trans (mul_le_mul_of_nonneg_left h₁ hpos.le)) hN)).trans_eq ?_
    unfold C
    ring

end Reparam
end RitzPk.Completion.Public.Annular
