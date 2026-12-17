import RitzPk.ObstacleFlux
import RitzPk.Analysis.WeakHarmonicPolynomial
import RitzPk.Analysis.PolynomialCellGradient

/-! Local estimate in a form that can be summed with no dependence on
the number of elements. Young's inequality absorbs half the total energy. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}

theorem absorb {r μ I E U V Q B A : ℝ} (hμ : 0 < μ) (hr : μ ≤ r)
    (hv : 0 ≤ V) (hu : 0 ≤ U) (hb : 0 < B) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (h : r*I ≤ A*V*U*Q) (he : V*Q^2 ≤ B*E) :
    2*μ^2*I ≤ μ^2*E + (B*A^2*U^2)*V := by
  have hi : μ*I ≤ A*V*U*Q := by
    rcases le_total 0 I with hi|hi
    · exact (mul_le_mul_of_nonneg_right hr hi).trans h
    exact (mul_nonpos_of_nonneg_of_nonpos hμ.le hi).trans (by positivity)
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*μ*B by positivity),
    mul_le_mul_of_nonneg_left he (sq_nonneg μ),
    mul_nonneg hv (sq_nonneg (μ*Q-B*A*U))]

theorem scalar_estimate (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (E d)), IsCompact K → Convex ℝ K →
      ∀ (z : E d) (r μ : ℝ), 0 < μ → μ ≤ r → closedBall z (r*ρ) ⊆ K → diam K ≤ r →
      ∀ (u q : E d → ℝ) (U : ℝ), ContDiff ℝ 1 u → q ∈ totalDegreeSpace d k → 0 ≤ U →
      (∀ x ∈ K, |u x| ≤ U) → ∀ v : E d, ‖v‖ ≤ 1 →
      2*μ^2*(∫ x in K, fderiv ℝ u x v * q x) ≤
        μ^2*(∫ x in K, (q x)^2) + C*U^2*volume.real K := by
  obtain ⟨C,hC,h⟩ := scaled_jet (d:=d) k ρ hρ
  let V := volume.real (ball (0:E d) 1)
  let B := V*C + 1
  let A := 2*(d:ℝ)/ρ + 1
  have hv : 0 ≤ V := measureReal_nonneg
  have hb : 0 < B := by unfold B; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨B*A^2,by positivity,?_⟩
  intro K hK hc z r μ hμ hm hball hd u q U hu hq hU hs v hvel
  obtain ⟨c,rfl⟩ := (mem_totalDegreeSpace_iff _).mp hq
  have hr := hμ.trans_le hm
  let E₀ := ∫ x in K, (evalPolynomial c x)^2
  have he : 0 ≤ E₀ := integral_nonneg (fun _ => sq_nonneg _)
  let Q := Real.sqrt (C*E₀/r^d)
  have hq : 0 ≤ Q := Real.sqrt_nonneg _
  have hq2 : r^d*Q^2 = C*E₀ := by
    unfold Q
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (pow_pos hr _).ne']
  have hq' (x : E d) (hx : x ∈ K) :
      |evalPolynomial c x| ≤ Q ∧ r*‖fderiv ℝ (evalPolynomial c) x‖ ≤ Q := by
    have ht := le_of_mul_le_mul_left ((h K hK z r hr hball hd c x hx).trans_eq hq2.symm)
      (pow_pos hr d)
    constructor
    · nlinarith [sq_abs (evalPolynomial c x),sq_nonneg (r*‖fderiv ℝ (evalPolynomial c) x‖)]
    · nlinarith [sq_nonneg (evalPolynomial c x)]
  have hvol : volume.real K ≤ r^d * V := by
    have hs' : K ⊆ closedBall z r := fun y hy => (dist_le_diam_of_mem hK.isBounded hy
      (hball (mem_closedBall_self (mul_pos hr hρ).le))).trans hd
    exact (measureReal_mono hs' (measure_closedBall_lt_top.ne)).trans_eq
      (by rw [Measure.addHaar_real_closedBall volume _ hr.le]; simp [E,V])
  refine absorb hμ hm measureReal_nonneg hU hb ha.le hq
    (source_flux hK hc hu ((evalPolynomial_contDiff c).of_le (by simp))
      hU hr hρ hs (fun _ hx => (hq' _ hx).1) (fun _ hx => (hq' _ hx).2) hball hvel) ?_
  apply (mul_le_mul_of_nonneg_right hvol (sq_nonneg Q)).trans
  rw [mul_right_comm, hq2]
  change C*E₀*V ≤ (V*C+1)*E₀
  linarith

end RitzPk.Obstacle.Inverse
