import RitzPk.ObstacleJet

/-! Isotropic normalization on any cell with an inscribed ball. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}

def zoom (z : E d) (r : ℝ) : E d →ᵃ[ℝ] E d where
  toFun x := z + r • x
  linear := r • LinearMap.id
  map_vadd' := by intro x y; simp [smul_add]; abel

theorem zoom_deriv (z : E d) (r : ℝ) (x : E d) :
    HasFDerivAt (zoom z r) (r • ContinuousLinearMap.id ℝ (E d)) x := by
  exact ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul r).const_add z

theorem zoom_integral (z : E d) (r : ℝ) (hr : 0 < r) (S : Set (E d))
    (hs : MeasurableSet S) (f : E d → ℝ) :
    (∫ y in zoom z r '' S, f y) = r^d * ∫ x in S, f (zoom z r x) := by
  have hi : InjOn (zoom z r) S := by
    intro x _ y _ h
    exact smul_right_injective (E d) hr.ne' (add_left_cancel (show z+r • x=z+r • y from h))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ => (zoom_deriv z r x).hasFDerivWithinAt) hi f,←integral_const_mul]
  have he : (r • ContinuousLinearMap.id ℝ (E d)).det = r^d := by
    change LinearMap.det (r • (LinearMap.id : E d →ₗ[ℝ] E d)) = _
    rw [LinearMap.det_smul,LinearMap.det_id, mul_one]
    simp [E]
  simp only [he,abs_of_pos (pow_pos hr _),smul_eq_mul]

theorem scaled_jet (k : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Set (E d)), IsCompact K →
      ∀ (z : E d) (r : ℝ), 0 < r → closedBall z (r*ρ) ⊆ K → diam K ≤ r →
      ∀ (c : Coefficients d k) (x : E d), x ∈ K →
        r^d * ((evalPolynomial c x)^2 + (r*‖fderiv ℝ (evalPolynomial c) x‖)^2) ≤
          C * ∫ y in K, (evalPolynomial c y)^2 := by
  let S := closedBall (0:E d) ρ
  let A := closedBall (0:E d) 1
  obtain ⟨C,hC,h⟩ := compact_jet k A S (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self hρ)⟩
  refine ⟨C,hC,?_⟩
  intro K hK z r hr hb hd c x hx
  have hz := hb (mem_closedBall_self (mul_pos hr hρ).le)
  let u := r⁻¹ • (x-z)
  have hu : u ∈ A := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr,mul_one,←dist_eq_norm]
    exact (dist_le_diam_of_mem hK.isBounded hx hz).trans hd
  have he : zoom z r u = x := by
    change z+r • (r⁻¹ • (x-z)) = x
    rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  have hs : zoom z r '' S ⊆ K := by
    rintro _ ⟨v,hv,rfl⟩
    apply hb
    change dist (z+r • v) z ≤ _
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hr.le
  obtain ⟨b,hb'⟩ := (mem_totalDegreeSpace_iff _).mp (totalDegree_comp_affine
    (show evalPolynomial c ∈ totalDegreeSpace d k from ⟨c,rfl⟩) (zoom z r))
  have hder : fderiv ℝ (evalPolynomial b) u = r • fderiv ℝ (evalPolynomial c) x := by
    rw [hb']
    have hg := ((smooth c _).hasFDerivAt.comp u (zoom_deriv z r u)).fderiv
    rw [he] at hg
    rw [show (fun t => evalPolynomial c (zoom z r t)) = evalPolynomial c ∘ zoom z r from rfl,hg]
    ext v
    simp
  have hjet := mul_le_mul_of_nonneg_left (h b u hu) (pow_pos hr d).le
  rw [hder,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hjet
  simp only [hb',he] at hjet
  rw [mul_left_comm (r^d) C,
    ←zoom_integral z r hr S measurableSet_closedBall (fun y => (evalPolynomial c y)^2)] at hjet
  exact hjet.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (cellPolynomial_memLp k K hK.measurableSet hK.isBounded c).integrable_sq
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall hs)) hC.le)

end RitzPk.Obstacle.Inverse
