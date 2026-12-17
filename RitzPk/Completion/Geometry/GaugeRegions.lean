import RitzPk.Completion.Geometry.GaugeProxy
import RitzPk.Completion.Geometry.GaugeInversion

/-!
# The exact occupied sides and the fixed inner core

For any point not already in the closed core, the inverse path starts
strictly outside the proxy. At the right endpoint it is strictly inside
if the original point is on or inside the true boundary. Thus continuity
gives a ray through the point. This avoids surjectivity assumptions about
a tube, normal projection, connectedness and separation of components.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology NNReal Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

theorem abs_left : |-B.T| ≤ B.T := by rw [abs_neg,abs_of_pos B.time_pos]
theorem abs_right : |B.T| ≤ B.T := (abs_of_pos B.time_pos).le

/-- Any ray at the negative end starting from the closed proxy lies
strictly inside. Only points potentially crossing the level need the
increment estimate. -/
theorem inward (p : E d) (hp : B.g p ≤ 0) : B.g (A.ray p (-B.T)) < 0 := by
  by_contra! he
  have hm := A.ray_dist p (-B.T)
  rw [abs_neg,abs_of_pos B.time_pos] at hm
  obtain ⟨hl,hu⟩ := B.offset p
  have h := B.lip (A.ray p (-B.T)) p
  have hnear : |A.f p| ≤ A.r := by
    have hc := mul_pos A.c_pos B.time_pos
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hp,he,hm,h,hc,B.allowance,B.travel,B.short,A.r_pos]
  have hstep := B.rise_g (s := -B.T) (t := 0) hnear
    (B.abs_left.trans (by linarith only [B.time_pos]))
    (show |(0:ℝ)| ≤ 2*B.T by rw [abs_zero]; linarith [B.time_pos])
    (neg_nonpos.mpr B.time_pos.le)
  rw [A.ray_zero,sub_neg_eq_add,zero_add] at hstep
  linarith only [hp,he,hstep,mul_pos A.c_pos B.time_pos]

theorem outward (p : E d) (hp : A.f (A.ray p B.T) ≤ 0) : B.g p < 0 := by
  by_contra! he
  have hm := A.ray_dist p B.T
  rw [abs_of_pos B.time_pos,dist_comm] at hm
  have hd := A.lip_diff p (A.ray p B.T)
  have hu := (B.offset p).2
  have hnear : |A.f p| ≤ A.r := by
    rw [abs_le]
    constructor <;> linarith only [hu,he,hd,hm,hp,B.short,B.travel,B.allowance,A.r_pos]
  have hstep := B.rise_f (s := 0) (t := B.T) hnear
    (show |(0:ℝ)| ≤ 2*B.T by rw [abs_zero]; linarith [B.time_pos])
    (B.abs_right.trans (by linarith only [B.time_pos])) B.time_pos.le
  rw [A.ray_zero,sub_zero] at hstep
  linarith only [he,hp,hu,hstep,mul_pos A.c_pos B.time_pos]

theorem ray_in_proxy {p : E d} (hp : B.g p = 0)
    {t : ℝ} (ht : |t| ≤ B.T) : A.ray p t ∈ (B.proxy : Set (E d)) ↔ t < 0 := by
  have ht' := ht.trans (show B.T ≤ 2*B.T by linarith [B.time_pos])
  have hz : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith [B.time_pos]
  rw [B.mem_proxy]
  constructor
  · intro h
    by_contra! hn
    have hi := B.rise_g (B.near_zero hp) hz ht' hn
    rw [A.ray_zero,hp,sub_zero,sub_zero] at hi
    exact (mul_nonneg A.c_pos.le hn).not_gt (hi.trans_lt h)
  · intro h
    have hi := B.rise_g (B.near_zero hp) ht' hz h.le
    rw [A.ray_zero,hp] at hi
    exact sub_pos.mp ((mul_pos A.c_pos (sub_pos.mpr h)).trans_le hi)

variable [NeZero d]

def core : TopologicalSpace.Opens (E d) :=
  ⟨B.ambient (-B.T) B.abs_left '' (B.proxy : Set (E d)),
    (B.ambient (-B.T) B.abs_left).isOpenMap _ B.proxy.isOpen⟩

theorem closed_core : closure (B.core : Set (E d)) =
    B.ambient (-B.T) B.abs_left '' closure (B.proxy : Set (E d)) :=
  ((B.ambient (-B.T) B.abs_left).image_closure _).symm

theorem core_compact (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    IsCompact (closure (B.core : Set (E d))) := by
  rw [B.closed_core]
  exact (hΩ.subset B.proxy_subset).isCompact_closure.image
    (B.ambient (-B.T) B.abs_left).continuous

theorem core_nonempty (hp : (B.proxy : Set (E d)).Nonempty) : (B.core : Set (E d)).Nonempty :=
  hp.image (B.ambient (-B.T) B.abs_left)

theorem core_inside : closure (B.core : Set (E d)) ⊆ (B.proxy : Set (E d)) := by
  rw [B.closed_core]
  rintro _ ⟨p,hp,rfl⟩
  rw [B.ambient_apply,B.mem_proxy]
  exact B.inward p ((B.proxy_closure p).mp hp)

/-- One crossing argument covers the true frontier as well as the
interior. The left endpoint belongs to the closed core. -/
theorem covers {x : E d} (hx : A.f x ≤ 0) (hc : x ∉ closure (B.core : Set (E d))) :
    ∃ p : E d, ∃ t : ℝ, -B.T < t ∧ t ≤ B.T ∧ B.g p = 0 ∧ x = A.ray p t := by
  have hl : 0 ≤ B.g ((B.ambient (-B.T) B.abs_left).symm x) := by
    by_contra! h
    apply hc
    rw [B.closed_core]
    exact ⟨_,(B.proxy_closure _).mpr h.le,Homeomorph.apply_symm_apply _ x⟩
  have hr : B.g ((B.ambient B.T B.abs_right).symm x) ≤ 0 := by
    exact (B.outward _ (by rw [B.ray_inverse]; exact hx)).le
  obtain ⟨p,t,ht,hp,he⟩ := B.cross B.abs_left B.abs_right
    (neg_le_self B.time_pos.le) x hl hr
  refine ⟨p,t,lt_of_le_of_ne ht.1 ?_,ht.2,hp,he⟩
  intro het
  apply hc
  rw [B.closed_core]
  exact ⟨p,(B.proxy_closure p).mpr hp.le,by rw [B.ambient_apply,het,← he]⟩

def below (u : E d → ℝ) : Set (E d) :=
  closure (B.core : Set (E d)) ∪
    (fun w : E d × ℝ => A.ray w.1 w.2) ''
      {w | w.1 ∈ frontier (B.proxy : Set (E d)) ∧ -B.T < w.2 ∧ w.2 < u w.1}

/-- One proof for the level zero proxy and for the variable final height. -/
theorem below_eq (D : Set (E d)) (u : E d → ℝ)
    (hc : closure (B.core : Set (E d)) ⊆ D) (hd : D ⊆ (Ω : Set (E d)))
    (hu : ∀ p, B.g p = 0 → u p ≤ B.T)
    (hr : ∀ p, B.g p = 0 → ∀ t, |t| ≤ B.T → (A.ray p t ∈ D ↔ t < u p)) :
    D = B.below u := by
  apply Subset.antisymm
  · intro x hx
    by_cases h : x ∈ closure (B.core : Set (E d))
    · exact Or.inl h
    obtain ⟨p,t,hs,ht,hp,he⟩ := B.covers ((A.inside x).mp (hd hx)).le h
    have hxt : A.ray p t ∈ D := he ▸ hx
    exact Or.inr ⟨(p,t),⟨(B.proxy_edge p).mpr hp,hs,
      (hr p hp t (abs_le.mpr ⟨hs.le,ht⟩)).mp hxt⟩,he.symm⟩
  · rintro _ (hx | ⟨⟨p,t⟩,⟨hp,hl,ht⟩,rfl⟩)
    · exact hc hx
    have hp' := (B.proxy_edge p).mp hp
    exact (hr p hp' t (abs_le.mpr ⟨hl.le,ht.le.trans (hu p hp')⟩)).mpr ht

theorem proxy_eq : (B.proxy : Set (E d)) = B.below (fun _ => 0) :=
  B.below_eq _ _ B.core_inside B.proxy_subset (fun _ _ => B.time_pos.le)
    (fun _ hp _ ht => B.ray_in_proxy hp ht)

theorem target_edge (u : E d → ℝ)
    (hu : ∀ p, B.g p = 0 → |u p| ≤ B.T)
    (hr : ∀ p, B.g p = 0 → ∀ t, |t| ≤ B.T → (A.f (A.ray p t) = 0 ↔ t = u p)) :
    frontier (Ω : Set (E d)) =
      (fun p => A.ray p (u p)) '' frontier (B.proxy : Set (E d)) := by
  apply Subset.antisymm
  · intro x hx
    have he := (A.edge x).mp hx
    have hn : x ∉ closure (B.core : Set (E d)) := by
      intro h
      exact ((A.inside x).mp (B.proxy_subset (B.core_inside h))).ne he
    obtain ⟨p,t,hl,ht,hp,heq⟩ := B.covers he.le hn
    have et := (hr p hp t (abs_le.mpr ⟨hl.le,ht⟩)).mp (by rw [← heq]; exact he)
    exact ⟨p,(B.proxy_edge p).mpr hp,by dsimp only; rw [← et,← heq]⟩
  · rintro x ⟨p,hp,rfl⟩
    have h := (B.proxy_edge p).mp hp
    exact (A.edge _).mpr ((hr p h _ (hu p h)).mpr rfl)

end RitzPk.Completion.Geometry.P18.GaugeLevel
