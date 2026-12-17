import RitzPk.Completion.Geometry.GaugeLevel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

theorem cutoff_product_bound {a b r s ε L D δ : ℝ}
    (ha : |a| ≤ 1) (hab : |a-b| ≤ L * (2*D)) (hs : |s| ≤ ε)
    (hrs : |r-s| ≤ ε*D) (hD : 0 ≤ D) (hbudget : ε*(1+2*L) ≤ δ) :
    |a*r - b*s| ≤ δ*D := by
  calc
    |a*r - b*s| = |a*(r-s) + (a-b)*s| := by rw [show a*r - b*s = a*(r-s) + (a-b)*s by ring]
    _ ≤ |a*(r-s)| + |(a-b)*s| := abs_add_le _ _
    _ = |a| *|r-s| + |a-b| *|s| := by rw [abs_mul,abs_mul]
    _ ≤ 1*(ε*D) + (L*(2*D))*ε := add_le_add
      (mul_le_mul ha hrs (abs_nonneg _) zero_le_one)
      (mul_le_mul hab hs (abs_nonneg _) ((abs_nonneg _).trans hab))
    _ = ε*(1+2*L)*D := by ring
    _ ≤ δ*D := mul_le_mul_of_nonneg_right hbudget hD

/-- Outside the closed plateau both perturbations preserve the strict
sign. A zero of the original level is handled on the plateau itself. -/
private theorem cutoff_sign {a b u R : ℝ} (hb : |b-a| ≤ R) (hu : |u| ≤ R)
    (he : |a| ≤ R → u = b-a) : a+u < 0 ↔ b < 0 := by
  by_cases h : |a| ≤ R
  · rw [he h,show a + (b-a) = b by ring]
  have hl := lt_of_not_ge h
  obtain ⟨hm,hp⟩ := abs_le.mp hb
  obtain ⟨hm',hp'⟩ := abs_le.mp hu
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha] at hl
    constructor <;> intro hf <;> linarith only [hl,hm,hm',hf]
  · rw [abs_of_nonpos ha] at hl
    constructor <;> intro hf <;> linarith only [hl,hp,hp']

theorem lift_cutoff (B : GaugeLevel A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (χ : ℝ → ℝ) (ε : ℝ≥0), ContDiff ℝ 2 χ ∧ 0 < ε ∧
      ∀ p : E d → ℝ, (∀ x, |p x - B.g x| ≤ (ε:ℝ)) →
        LipschitzWith ε (fun x => p x - B.g x) →
        let u := fun x => χ (B.g x) * (p x - B.g x)
        (∀ x, |u x| ≤ δ) ∧ (∀ x y, |u x - u y| ≤ δ * dist x y) ∧
          (∀ x, A.c*B.T/64 < |B.g x| → u x = 0) ∧
          (∀ x, B.g x + u x < 0 ↔ p x < 0) := by
  let R := A.c * B.T / 128
  have hc := mul_pos A.c_pos B.time_pos
  have hR : 0 < R := div_pos hc (by norm_num)
  let χ : ContDiffBump (0 : ℝ) := ⟨R,A.c * B.T / 64,hR,by unfold R; linarith only [hc]⟩
  have hχ : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport hχ
    (by norm_num)
  have hl : 0 ≤ (L : ℝ) := L.property
  have hden : 1 ≤ 1 + 2*(L:ℝ) := by linarith only [hl]
  have hden' := zero_lt_one.trans_le hden
  have hε : 0 < min R (δ/(1+2*(L:ℝ))) := lt_min hR (div_pos hδ hden')
  let ε : ℝ≥0 := ⟨min R (δ/(1+2*(L:ℝ))),hε.le⟩
  have hsmall : (ε:ℝ) ≤ R := min_le_left _ _
  have hbudget : (ε:ℝ)*(1+2*(L:ℝ)) ≤ δ := (le_div_iff₀ hden').mp (min_le_right _ _)
  have hεδ : (ε:ℝ) ≤ δ := (le_mul_of_one_le_right ε.property hden).trans hbudget
  refine ⟨χ,ε,hχ,hε,?_⟩
  intro p hp hLip
  let u := fun x => χ (B.g x) * (p x - B.g x)
  have hcap (x : E d) : |χ (B.g x)| ≤ 1 := by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hsize (x : E d) : |u x| ≤ (ε:ℝ) := by
    unfold u
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hcap x)).trans (hp x)
  refine ⟨fun x => (hsize x).trans hεδ,?_,?_,?_⟩
  · intro x y
    have hg : dist (B.g x) (B.g y) ≤ 2 * dist x y := by
      rw [Real.dist_eq]
      apply abs_le.mpr
      have hrev := B.lip y x
      rw [dist_comm y x] at hrev
      exact ⟨by linarith only [hrev],B.lip x y⟩
    have hh : |χ (B.g x) - χ (B.g y)| ≤ (L:ℝ) * (2 * dist x y) := by
      rw [← Real.dist_eq]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hg hl)
    have hr : |(p x - B.g x) - (p y - B.g y)| ≤ (ε:ℝ) * dist x y := by
      rw [← Real.dist_eq]
      exact hLip.dist_le_mul x y
    exact cutoff_product_bound (hcap x) hh (hp y) hr dist_nonneg hbudget
  · intro x hx
    have hz : χ (B.g x) = 0 := by
      apply χ.zero_of_le_dist
      rw [Real.dist_eq,sub_zero]
      exact hx.le
    change χ (B.g x) * (p x - B.g x) = 0
    rw [hz,zero_mul]
  · intro x
    refine cutoff_sign ((hp x).trans hsmall) ((hsize x).trans hsmall) ?_
    intro hx
    have hone : χ (B.g x) = 1 := by
      apply χ.one_of_mem_closedBall
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      exact hx
    change χ (B.g x) * (p x - B.g x) = p x - B.g x
    rw [hone,one_mul]

end RitzPk.Completion.Geometry.P18.GaugeLevel
