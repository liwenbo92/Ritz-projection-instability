import RitzPk.Completion.Geometry.GaugeLevel
import RitzMain.Realization.LevelRayEstimates

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

/-- The spatial estimate is global in the two starting points. -/
theorem ray_space {t : ℝ} (ht : |t| ≤ B.T) (p q : E d) :
    dist (A.ray p t) (A.ray q t) ≤ 2 * dist p q := by
  have h : |t| * (A.L : ℝ) ≤ 1/16 :=
    (mul_le_mul_of_nonneg_right ht A.L_pos.le).trans B.tiny
  have hk : 1 + |t| * (A.L : ℝ) ≤ 2 := by linarith only [h]
  exact (levelRay_dist_le A.V A.vector_lip p q t).trans
    (mul_le_mul_of_nonneg_right hk dist_nonneg)

/-- A zero on a ray determines the strict subgraph throughout the
full time window, including both ends. -/
theorem ray_sign_near {p : E d} (hp : |A.f p| ≤ A.r) {u : ℝ}
    (hu : |u| ≤ B.T) (he : A.f (A.ray p u) = 0)
    (t : ℝ) (ht : |t| ≤ B.T) :
    (A.f (A.ray p t) < 0 ↔ t < u) ∧ (A.f (A.ray p t) = 0 ↔ t = u) := by
  have hT : B.T ≤ 2*B.T := by linarith [B.time_pos]
  have hmono {a b : ℝ} (ha : |a| ≤ B.T) (hb : |b| ≤ B.T) (hab : a < b) :
      A.f (A.ray p a) < A.f (A.ray p b) :=
    sub_pos.mp ((mul_pos A.c_pos (sub_pos.mpr hab)).trans_le
      (B.rise_f hp (ha.trans hT) (hb.trans hT) hab.le))
  rcases lt_trichotomy t u with h | h | h
  · have hn : A.f (A.ray p t) < 0 := (hmono ht hu h).trans_eq he
    exact ⟨iff_of_true hn h,iff_of_false hn.ne h.ne⟩
  · subst t
    simp [he]
  · have hn : 0 < A.f (A.ray p t) := he.symm.trans_lt (hmono hu ht h)
    exact ⟨iff_of_false hn.le.not_gt h.le.not_gt,iff_of_false hn.ne' h.ne'⟩

theorem ray_sign_of_zero {p : E d} (hp : B.g p = 0) {u : ℝ}
    (hu : |u| ≤ B.T) (he : A.f (A.ray p u) = 0)
    (t : ℝ) (ht : |t| ≤ B.T) :
    (A.f (A.ray p t) < 0 ↔ t < u) ∧ (A.f (A.ray p t) = 0 ↔ t = u) := by
  exact B.ray_sign_near (B.near_zero hp) hu he t ht

/-- A single selection on the zero level. The function is total, but
its geometric assertions concern only the actual starting level. -/
theorem height_exists :
    ∃ (b : E d → ℝ) (l : ℝ) (K : ℝ≥0), 0 < l ∧ l ≤ B.T/2 ∧
      LipschitzOnWith K b {p | B.g p = 0} ∧
      ∀ p : E d, B.g p = 0 → (l ≤ b p ∧ b p ≤ B.T/2) ∧
        ∀ t : ℝ, |t| ≤ B.T →
          (A.f (A.ray p t) < 0 ↔ t < b p) ∧ (A.f (A.ray p t) = 0 ↔ t = b p) := by
  let S := {p : E d | B.g p = 0}
  let F (p : E d) (t : ℝ) := A.f (A.ray p t)
  let a := B.T/2
  let μ : ℝ≥0 := ⟨A.c,A.c_pos.le⟩
  have ha : 0 < a := half_pos B.time_pos
  have ht : a ≤ B.T := half_le_self B.time_pos.le
  have hlarge : a ≤ 2*B.T := by linarith only [ha,ht]
  have hmono (p : E d) (hp : p ∈ S) (s : ℝ) (hs : s ∈ Icc (-a) a)
      (t : ℝ) (ht' : t ∈ Icc (-a) a) (hst : s ≤ t) :
      A.c*(t-s) ≤ F p t - F p s :=
    B.rise_f (B.near_zero (show B.g p = 0 from hp)) ((abs_le.mpr hs).trans hlarge)
      ((abs_le.mpr ht').trans hlarge) hst
  have hbracket (p : E d) (hp : p ∈ S) : F p (-a) ≤ 0 ∧ 0 ≤ F p a := by
    have h0 : (0 : ℝ) ∈ Icc (-a) a := ⟨neg_nonpos.mpr ha.le,ha.le⟩
    have hle : -a ≤ a := h0.1.trans h0.2
    have hl := hmono p hp (-a) (left_mem_Icc.mpr hle) 0 h0 h0.1
    have hr := hmono p hp 0 h0 a (right_mem_Icc.mpr hle) h0.2
    have hz : F p 0 = A.f p := by unfold F; rw [A.ray_zero]
    have hga : B.g p = 0 := hp
    have hscale : A.c*a = A.c*B.T/2 := by unfold a; ring
    rw [zero_sub,neg_neg,hscale] at hl
    rw [sub_zero,hscale] at hr
    obtain ⟨h₁,h₂⟩ := B.offset p
    have hct := mul_pos A.c_pos B.time_pos
    constructor <;> linarith only [hl,hr,hz,hga,h₁,h₂,hct]
  have hpar (p : E d) (_ : p ∈ S) (q : E d) (_ : q ∈ S)
      (t : ℝ) (ht' : t ∈ Icc (-a) a) :
      |F p t - F q t| ≤ ((4 : ℝ≥0) : ℝ) * dist p q := by
    have hs := B.ray_space ((abs_le.mpr ht').trans ht) p q
    have h := A.lip.dist_le_mul (A.ray p t) (A.ray q t)
    rw [Real.dist_eq,NNReal.coe_ofNat] at h
    unfold F
    rw [NNReal.coe_ofNat]
    linarith only [h,hs]
  obtain ⟨b,hb,hroot⟩ := exists_lipschitzOnWith_monotone_roots (S := S) F ha.le
    (μ := μ) (K := 4) (show 0 < μ from A.c_pos)
    (fun p _ => (A.lip.continuous.comp (A.ray_continuous p)).continuousOn)
    (fun p hp => (hbracket p hp).1) (fun p hp => (hbracket p hp).2) hmono hpar
  let l := A.c*B.T/(64*(A.L : ℝ))
  have hden : 0 < 64*(A.L : ℝ) := mul_pos (by norm_num) A.L_pos
  have hl : 0 < l := div_pos (mul_pos A.c_pos B.time_pos) hden
  have hl' : l ≤ B.T/2 := by
    apply (div_le_iff₀ hden).mpr
    rw [show B.T/2 * (64 * (A.L : ℝ)) = 32 * (B.T * (A.L : ℝ)) by ring]
    linarith only [B.allowance,B.travel,B.time_pos]
  refine ⟨b,l,4/μ,hl,hl',hb,?_⟩
  intro p hp
  obtain ⟨hbp,he⟩ := hroot p hp
  change A.f (A.ray p (b p)) = 0 at he
  have htest := B.ray_sign_of_zero hp ((abs_le.mpr hbp).trans ht) he
  refine ⟨⟨?_,hbp.2⟩,htest⟩
  have hgap := (B.offset p).1
  rw [hp,zero_sub] at hgap
  have hbpos : 0 < b p := by
    apply (htest 0 (by rw [abs_zero]; exact B.time_pos.le)).1.mp
    rw [A.ray_zero]
    linarith only [hgap,mul_pos A.c_pos B.time_pos]
  have hd := A.ray_dist p (b p)
  rw [abs_of_pos hbpos] at hd
  have hcost := A.lip.dist_le_mul (A.ray p (b p)) p
  rw [he,Real.dist_eq,zero_sub,NNReal.coe_ofNat] at hcost
  apply (div_le_iff₀ hden).mpr
  rw [show b p * (64 * (A.L : ℝ)) = 64 * (b p * (A.L : ℝ)) by ring]
  linarith only [hgap,hd,(abs_le.mp hcost).2]

end RitzPk.Completion.Geometry.P18.GaugeLevel
