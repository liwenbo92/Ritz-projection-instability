import RitzPk.Completion.Public.LipschitzR65Reparam

/-! Extend across both seams by identity. For a cross pair the ball
of radius equal to the pair distance meets a fixed seam. Use the same
argument at the image pair for the inverse estimate. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular.Reparam
open RitzMain.Analysis.Sobolev RitzMain.Geometry FixedFlowHeight Set Metric
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {h : E d → ℝ → ℝ} {K : ℝ}

theorem cost_pos (P : FixedFlowHeight Ω) (K : ℝ) : 0 < cost P K :=
  zero_lt_one.trans_le (one_le_cost P K)

private theorem decomp (P : FixedFlowHeight Ω) :
    closure (Ω : Set (E d)) = closure (P.proxy : Set (E d)) ∪ P.closedStrip P.height := by
  rw [show (Ω : Set (E d)) = P.subgraph P.height from P.domain_eq]
  exact P.actual_short.closure_eq

local notation "S" => P.closedStrip P.height
variable (H : Reparam P h K)

private theorem bottom (p) (hp : p ∈ frontier (P.proxy : Set (E d))) : H.changeTime p = p := by
  have he := H.evaluation (p,0) ⟨hp,le_rfl,zero_le_one⟩
  change H.changeTime (P.normalizedFlow P.height (p,0)) = P.flow (p,h p 0) at he
  rwa [P.normalized_zero _ _ hp,H.zero p hp,P.initial _ hp] at he

private theorem top (x) (hx : x ∈ frontier (Ω : Set (E d))) : H.changeTime x = x := by
  rw [P.boundary_eq] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  have he := H.evaluation (p,1) ⟨hp,zero_le_one,le_rfl⟩
  change H.changeTime (P.normalizedFlow P.height (p,1)) = P.flow (p,h p 1) at he
  rw [P.normalized_one,H.one p hp] at he
  exact he

private theorem nearby (x) (hx : x ∈ S) (y) (hy : y ∉ S) :
    ∃ z ∈ S, H.changeTime z = z ∧ dist x z ≤ dist x y := by
  let B := closedBall x (dist x y)
  have hxB : x ∈ B := mem_closedBall_self dist_nonneg
  have hyB : y ∈ B := mem_closedBall.mpr (dist_comm y x).le
  have hc : Convex ℝ B := convex_closedBall _ _
  by_cases h : y ∈ closure (Ω : Set (E d))
  · rw [decomp P] at h
    have hp : y ∈ closure (P.proxy : Set (E d)) := Or.resolve_right h hy
    have hi : ¬ Disjoint B (frontier (P.proxy : Set (E d))) := by
      intro hn
      rcases convex_subset_or_disjoint_closure_of_disjoint_frontier hc P.proxy.isOpen hn with h₁|h₂
      · have he := P.actual_short.normalized_seam.subset (show x ∈ S ∩ closure
          (P.proxy : Set (E d)) from ⟨hx,subset_closure (h₁ hxB)⟩)
        exact disjoint_left.mp hn hxB he
      · exact disjoint_left.mp h₂ hyB hp
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff_nonempty_inter.mp hi
    exact ⟨z,(P.actual_short.normalized_seam.symm.subset hz').1,H.bottom _ hz',
      (dist_comm _ _).le.trans (mem_closedBall.mp hz)⟩
  · have hi : ¬ Disjoint B (frontier (Ω : Set (E d))) := by
      intro hn
      rcases convex_subset_or_disjoint_closure_of_disjoint_frontier hc Ω.isOpen hn with h₁|h₂
      · exact h (subset_closure (h₁ hyB))
      · exact disjoint_left.mp h₂ hxB ((decomp P).symm.subset (Or.inr hx))
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff_nonempty_inter.mp hi
    refine ⟨z,?_,H.top _ hz',(dist_comm _ _).le.trans (mem_closedBall.mp hz)⟩
    rw [P.boundary_eq] at hz'
    obtain ⟨p,hp,rfl⟩ := hz'
    exact ⟨(p,P.height p),⟨hp,(P.actual_short.pos p hp).le,le_rfl⟩,rfl⟩

private theorem cost_strip (P : FixedFlowHeight Ω) (K : ℝ) : 0 ≤ cost P K - 2 := by
  unfold cost
  rw [add_sub_cancel_right]
  exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _))
    P.metricConstant_pos.le) (P.normalizedConstant_pos P.heightLip).le

private theorem cross (x) (hx : x ∈ S) (y) (hy : y ∉ S) :
    dist (H.changeTime x) (H.changeTime y) ≤ cost P K * dist x y ∧
    dist x y ≤ cost P K * dist (H.changeTime x) (H.changeTime y) := by
  rw [H.outside y hy]
  have hcx : H.changeTime x ∈ S := H.strip.subset (mem_image_of_mem _ hx)
  constructor
  · obtain ⟨z,hz,he,h⟩ := H.nearby x hx y hy
    have hl := (H.strip_dist x hx z hz).1
    rw [he] at hl
    have hs := hl.trans (mul_le_mul_of_nonneg_left h (cost_strip P K))
    linarith only [hs,h,dist_triangle (H.changeTime x) z y,dist_triangle z x y,dist_comm z x]
  · obtain ⟨z,hz,he,h⟩ := H.nearby _ hcx y hy
    have hl := (H.strip_dist x hx z hz).2
    rw [he] at hl
    have hs := hl.trans (mul_le_mul_of_nonneg_left h (cost_strip P K))
    linarith only [hs,h,dist_triangle x z y,dist_triangle z (H.changeTime x) y,
      dist_comm z (H.changeTime x)]

theorem bounds (x y : E d) :
    dist (H.changeTime x) (H.changeTime y) ≤ cost P K * dist x y ∧
    dist x y ≤ cost P K * dist (H.changeTime x) (H.changeTime y) := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · obtain ⟨hl,hr⟩ := H.strip_dist x hx y hy
      have hle := sub_le_self (cost P K) (by norm_num : (0:ℝ) ≤ 2)
      exact ⟨hl.trans (mul_le_mul_of_nonneg_right hle dist_nonneg),
        hr.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩
    · exact H.cross x hx y hy
  · by_cases hy : y ∈ S
    · rw [dist_comm x y,dist_comm (H.changeTime x)]
      exact H.cross y hy x hx
    · rw [H.outside x hx,H.outside y hy]
      have hl : dist x y ≤ cost P K * dist x y :=
        (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (one_le_cost P K) dist_nonneg)
      exact ⟨hl,hl⟩

theorem bijective : Function.Bijective H.changeTime := by
  constructor
  · intro x y he
    have h := (H.bounds x y).2
    rw [he,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  · intro y
    by_cases hy : y ∈ S
    · obtain ⟨x,_,he⟩ := H.strip.symm.subset hy
      exact ⟨x,he⟩
    · exact ⟨y,H.outside y hy⟩

theorem lip : LipschitzWith ⟨cost P K,(cost_pos P K).le⟩ H.changeTime :=
  LipschitzWith.of_dist_le_mul (fun x y => (H.bounds x y).1)

def home (H : Reparam P h K) : E d ≃ₜ E d := by
  let e := Equiv.ofBijective H.changeTime H.bijective
  have hl : LipschitzWith ⟨cost P K,(cost_pos P K).le⟩ e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hc := (H.bounds (e.symm x) (e.symm y)).2
    change _ ≤ cost P K * dist (e (e.symm x)) (e (e.symm y)) at hc
    rwa [e.apply_symm_apply,e.apply_symm_apply] at hc
  exact ⟨e,H.lip.continuous,hl.continuous⟩

theorem home_bounds (x y : E d) :
    dist (H.home x) (H.home y) ≤ cost P K * dist x y ∧
    dist x y ≤ cost P K * dist (H.home x) (H.home y) := H.bounds x y

theorem inverse_lip : LipschitzWith ⟨cost P K,(cost_pos P K).le⟩ H.home.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (H.home_bounds (H.home.symm x) (H.home.symm y)).2
  rwa [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at h

theorem eval (p) (hp : p ∈ frontier (P.proxy : Set (E d))) (t) (ht : t ∈ Icc (0:ℝ) 1) :
    H.home (P.normalizedFlow P.height (p,t)) = P.flow (p,h p t) :=
  H.evaluation (p,t) ⟨hp,ht⟩

theorem fixed (x) (hx : x ∈ closure (P.proxy : Set (E d))) : H.home x = x := by
  by_cases h : x ∈ S
  · exact H.bottom _ (P.actual_short.normalized_seam.subset ⟨h,hx⟩)
  · exact H.outside _ h

theorem boundary (x) (hx : x ∈ frontier (Ω : Set (E d))) : H.home x = x := H.top x hx

theorem closed_image : H.home '' closure (Ω : Set (E d)) = closure (Ω : Set (E d)) := by
  rw [decomp P,Set.image_union]
  have he : H.home '' closure (P.proxy : Set (E d)) = closure (P.proxy : Set (E d)) := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rwa [H.fixed _ hx]
    · exact fun x hx => ⟨x,hx,H.fixed x hx⟩
  rw [he]
  exact congrArg (closure (P.proxy : Set (E d)) ∪ ·) H.strip

theorem image : H.home '' (Ω : Set (E d)) = (Ω : Set (E d)) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have hb : H.home x ∈ frontier (Ω : Set (E d)) := by
      rw [Ω.isOpen.frontier_eq]
      exact ⟨H.closed_image.subset (mem_image_of_mem _ (subset_closure hx)),hn⟩
    have he : H.home x = x := H.home.injective (H.boundary _ hb)
    rw [he] at hn
    exact hn hx
  · intro y hy
    obtain ⟨x,hx,he⟩ := H.closed_image.symm.subset (subset_closure hy)
    refine ⟨x,?_,he⟩
    by_contra hn
    have hb : x ∈ frontier (Ω : Set (E d)) := by
      rw [Ω.isOpen.frontier_eq]
      exact ⟨hx,hn⟩
    have he' : y = x := he.symm.trans (H.boundary _ hb)
    rw [he'] at hy
    exact hn hy

end RitzPk.Completion.Public.Annular.Reparam
