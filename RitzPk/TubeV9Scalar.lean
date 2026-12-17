import RitzPk.Completion.Public.FlowConstruction
import RitzPk.Completion.Geometry.GaugeInversion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

structure Cutoffs (R : ℝ) where
  χ : ℝ → ℝ
  ζ : ℝ → ℝ
  L : ℝ≥0
  M : ℝ≥0
  smooth : ContDiff ℝ ∞ χ
  inner : ContDiff ℝ ∞ ζ
  chi : ∀ t, |t| ≤ R/8 → χ t = 1
  zeta : ζ R = 1
  support : tsupport χ ⊆ ball 0 (R/2)
  strip : tsupport ζ ⊆ ball R (R/4)
  lip : LipschitzWith L χ
  lip' : LipschitzWith M ζ
  range : ∀ t, |χ t| ≤ 1
  range' : ∀ t, |ζ t| ≤ 1

theorem windows : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R →
    ∃ W : Cutoffs R, (W.L : ℝ) * R ≤ C := by
  let f : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport
    (show ContDiff ℝ 1 (f : ℝ → ℝ) from f.contDiff) one_ne_zero
  refine ⟨K+1,by positivity,?_⟩
  intro R hR
  let g : ContDiffBump R := ⟨R/16,R/8,by positivity,by linarith⟩
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport g.hasCompactSupport
    (show ContDiff ℝ 1 (g : ℝ → ℝ) from g.contDiff) one_ne_zero
  let L : ℝ≥0 := ⟨(K : ℝ)/R,by positivity⟩
  let χ := fun t : ℝ => f (t/R)
  have hh : LipschitzWith L χ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    refine (hK.dist_le_mul _ _).trans ?_
    change _ ≤ ((K : ℝ)/R)*dist x y
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hR,Real.dist_eq]
    exact le_of_eq (by ring)
  have hs : tsupport χ ⊆ ball 0 (R/2) := by
    refine (closure_minimal (t := closedBall 0 (R/4)) ?_ isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
    intro x hx
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    by_contra! hn
    apply hx
    apply f.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hR,le_div_iff₀ hR]
    change 1/4*R ≤ _
    linarith
  refine ⟨⟨χ,g,L,M,f.contDiff.comp (contDiff_id.div_const R),g.contDiff,?_,
    g.one_of_mem_closedBall (mem_closedBall_self g.rIn_pos.le),hs,?_,hh,hM,
    fun t => (abs_of_nonneg f.nonneg).le.trans f.le_one,
    fun t => (abs_of_nonneg g.nonneg).le.trans g.le_one⟩,?_⟩
  · intro t ht
    apply f.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_div,abs_of_pos hR,div_le_iff₀ hR]
    change _ ≤ 1/8*R
    linarith
  · rw [g.tsupport_eq]
    exact closedBall_subset_ball (by change R/8 < R/4; linarith)
  · change (K:ℝ)/R*R ≤ (K:ℝ)+1
    rw [div_mul_cancel₀ _ hR.ne']; linarith

variable {R z : ℝ} (W : Cutoffs R)
def vertical (z t : ℝ) := t + W.χ t * z

theorem derivative (hz : (W.L : ℝ)*|z| ≤ 1/2) (t : ℝ) :
    1/2 ≤ deriv (vertical W z) t ∧ deriv (vertical W z) t ≤ 3/2 := by
  have h := ((hasDerivAt_id' t).add
    (((W.smooth.differentiable (by simp)) t).hasDerivAt.mul_const z)).deriv
  change deriv (vertical W z) t = _ at h
  have ht : |deriv W.χ t| ≤ W.L := norm_deriv_le_of_lipschitz W.lip
  have he := (mul_le_mul_of_nonneg_right ht (abs_nonneg z)).trans hz
  rw [← abs_mul] at he
  rw [h]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem slope (hz : (W.L : ℝ)*|z| ≤ 1/2) {s t : ℝ} (h : s ≤ t) :
    (t-s)/2 ≤ vertical W z t - vertical W z s ∧
    vertical W z t - vertical W z s ≤ 3*(t-s)/2 := by
  have hh := W.lip.dist_le_mul t s
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)] at hh
  have hv := mul_le_mul_of_nonneg_right hh (abs_nonneg z)
  rw [← abs_mul,sub_mul] at hv
  have h1 := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr h)
  rw [mul_right_comm] at h1
  unfold vertical
  constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem outside {t : ℝ} (h : R/2 ≤ |t|) : vertical W z t = t := by
  have he : W.χ t = 0 := by
    by_contra he
    have ht := W.support (subset_tsupport _ he)
    rw [mem_ball,Real.dist_eq,sub_zero] at ht
    exact h.not_gt ht
  simp [vertical,he]

theorem invariant (hR : 0 < R) (hz : (W.L : ℝ)*|z| ≤ 1/2) (t : ℝ) :
    W.ζ (vertical W z t) = W.ζ t := by
  by_cases ht : R/2 ≤ |t|
  · rw [outside W ht]
  have hh := (le_abs_self t).trans (le_of_not_ge ht)
  have hle := (slope W hz hh).1
  rw [outside W (t := R/2) (le_abs_self _)] at hle
  have h0 (s : ℝ) (hs : s ≤ R/2) : W.ζ s = 0 := by
    by_contra hn
    have hv := W.strip (subset_tsupport _ hn)
    rw [mem_ball,Real.dist_eq] at hv
    linarith [(abs_lt.mp hv).1]
  rw [h0 t hh,h0 _ (by linarith)]

end RitzPk.FitV9.Tube
end
