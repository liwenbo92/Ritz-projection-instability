import RitzPk.Completion.Geometry.GaugeLevel
import RitzMain.Realization.LevelRayEstimates

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

def band : Set (E d) := {x | |B.g x| ≤ A.c*B.T/64}

theorem band_inside : B.band ⊆ (Ω : Set (E d)) := by
  intro x hx
  have h : |B.g x| ≤ A.c*B.T/64 := hx
  apply (A.inside x).mpr
  linarith only [(abs_le.mp h).2,(B.offset x).1,mul_pos A.c_pos B.time_pos]

theorem band_near {x : E d} (hx : x ∈ B.band) : |A.f x| ≤ A.r := by
  have h : |B.g x| ≤ A.c*B.T/64 := hx
  obtain ⟨hu,hv⟩ := B.offset x
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,hu,hv,
    B.allowance,B.travel,B.short,A.r_pos,mul_pos A.c_pos B.time_pos]

def increment (x : E d) (t : ℝ) : ℝ := B.g (A.ray x t) - B.g x

@[simp] theorem increment_zero (x : E d) : B.increment x 0 = 0 := by
  rw [increment,A.ray_zero,sub_self]

theorem increment_slope {x : E d} (hx : x ∈ B.band)
    {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) (hle : s ≤ t) :
    A.c*(t-s) ≤ B.increment x t - B.increment x s := by
  have h : B.T ≤ 2*B.T := by linarith [B.time_pos]
  rw [increment,increment,sub_sub_sub_cancel_right]
  exact B.rise_g (B.band_near hx) (hs.trans h) (ht.trans h) hle

theorem increment_lower {x : E d} (hx : x ∈ B.band)
    {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) :
    A.c*|s-t| ≤ |B.increment x s - B.increment x t| := by
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (B.increment_slope hx ht hs h).trans (le_abs_self _)
  · rw [abs_sub_comm s t,abs_sub_comm (B.increment x s),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (B.increment_slope hx hs ht h).trans (le_abs_self _)

theorem increment_budget (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ B.band, ∀ y ∈ B.band, ∀ t : ℝ, |t| ≤ B.T →
      |B.increment x t - B.increment y t| ≤ |t| * M * dist x y := by
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_ball (0 : E d)).mp hΩ
  let r := |R| + A.r + 1
  have hr : 0 < r := by unfold r; linarith [A.r_pos,abs_nonneg R]
  let φ : ContDiffBump (0 : E d) := ⟨r,r+1,hr,by linarith⟩
  let ρ : E d → ℝ := fun x => φ x • B.g x
  have hρ : ContDiff ℝ 2 ρ := φ.contDiff.smul (B.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hs : HasCompactSupport ρ := φ.hasCompactSupport.smul_right (f' := B.g)
  have hD : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs.fderiv ℝ) hD one_ne_zero
  obtain ⟨J,hJ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hρ (by norm_num)
  have same (x : E d) (hx : x ∈ B.band) (y : E d) (hy : dist y x ≤ A.r/2) :
      ρ y = B.g y := by
    have hxy := mem_ball.mp (hR (B.band_inside hx))
    have hb : y ∈ closedBall (0 : E d) φ.rIn := by
      rw [mem_closedBall]
      change dist y 0 ≤ |R| + A.r + 1
      linarith only [dist_triangle y x 0,hy,hxy,le_abs_self R,A.r_pos]
    unfold ρ
    rw [φ.one_of_mem_closedBall hb,one_smul]
  let C := (K:ℝ)*(A.L:ℝ)+(J:ℝ)*(A.L:ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by linarith,?_⟩
  intro x hx y hy t ht
  have h := abs_levelRay_difference_sub_le (hρ.differentiable (by norm_num))
    hK hJ A.V A.vector_lip A.size x y t
  have ht' : |t| ≤ 2*B.T := by linarith only [ht,B.time_pos]
  have hz (z : E d) : dist z z ≤ A.r/2 := by rw [dist_self]; exact (half_pos A.r_pos).le
  change |(ρ (A.ray x t) - ρ x) - (ρ (A.ray y t) - ρ y)| ≤ |t| * C * dist x y at h
  rw [same x hx _ (B.move ht' x),same y hy _ (B.move ht' y),
      same x hx x (hz x),same y hy y (hz y)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : C ≤ C+1) (abs_nonneg _)) dist_nonneg)

end RitzPk.Completion.Geometry.P18.GaugeLevel
