import RitzPk.FitV8Shape
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

variable {M R : ℝ}
theorem shift_data (hM : 0 < M) (hr : 0 < R) (ha : 8*M*dyadic a ≤ R) :
    ∃ f : Point d → Point d, (∀ x, dist x p ≤ R → f x = shift d a) ∧
      (∀ x, 2*R ≤ dist x p → f x = 0) ∧
      ∀ x y, 8*M*dist (f x) (f y) ≤ dist x y := by
  let u := fun x : Point d => min R (max 0 (2*R - dist x p))
  have hv : LipschitzWith 1 (fun x : Point d => 2*R - dist x p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left,NNReal.coe_one,one_mul]
    exact dist_dist_dist_le_left x y p
  have hu : LipschitzWith 1 u := (hv.const_max 0).const_min _
  refine ⟨fun x => u x • (R⁻¹ • shift d a),?_,?_,?_⟩
  · intro x hx
    have he : u x = R := min_eq_left ((show R ≤ 2*R - dist x p by linarith).trans (le_max_right _ _))
    dsimp only
    rw [he,smul_inv_smul₀ hr.ne']
  · intro x hx
    simp only [u,max_eq_left (sub_nonpos.mpr hx),min_eq_right hr.le,zero_smul]
  · intro x y
    have he : 8*M*‖shift d a‖ ≤ R := (mul_le_mul_of_nonneg_left
      (shift_le _ _) (by positivity : 0 ≤ 8*M)).trans ha
    have ht := hu.dist_le_mul x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm] at ht
    rw [dist_eq_norm,← sub_smul,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    apply le_trans _ ht
    calc
      _ = ‖u x-u y‖ * (8*M*‖shift d a‖ / R) := by ring
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hr).mpr he)

theorem perturb (H : Filling a b K) (hb : Bound a b M K)
    (hM : 0 < M) (hr : 0 < R) (hi : ball (p : Point d) (3*R) ⊆ interior (P d))
    (h₁ : 8*M^2*dyadic a ≤ R) (h₂ : dyadic a*M ≤ R) :
    ∃ g : Point d → Point d, LipschitzWith (1/2) g ∧
      (∀ x, x ∉ interior (P d) → g x = 0) ∧ OnCells K g ∧
      ∀ s ∈ K.faces, hull s ⊆ closedBall p R → ∀ x ∈ hull s, g x = shift d a := by
  obtain ⟨f,hf,hz,hl⟩ := shift_data (d := d) (sq_pos_of_pos hM) hr h₁
  have h0 (s) (hs : s ∈ full K) (x) (hx : x ∈ hull s) (he : x ∉ interior (P d))
      (y) (hy : y ∈ s) : f y = 0 := by
    apply hz
    have hh : 3*R ≤ dist x p := le_of_not_gt fun h => he (hi (mem_ball.mpr h))
    have hd := (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
      hx (subset_convexHull ℝ _ hy)).trans ((hb _ hs).2.2.1.trans h₂)
    linarith [dist_triangle x y p]
  obtain ⟨g,hg,hz',hl'⟩ := interpolate H f h0 (sq_pos_of_pos hM)
    (fun s hs => ⟨lt_of_lt_of_le (mul_pos (dyadic_pos b) (inv_pos.mpr hM)) (hb _ hs).1,
      (hb _ hs).2.2.2⟩) hl
  refine ⟨g,hg,hz',?_,?_⟩
  · intro s hs
    obtain ⟨A,_,ha,he⟩ := hl' s hs
    exact ⟨A,ha,he⟩
  · intro s hs hc x hx
    obtain ⟨A,hA,_,he⟩ := hl' s hs
    let D := AffineMap.const ℝ (Point d) (shift d a)
    exact (he hx).trans (affine_hull (f := A) (g := D) (U := s) (fun y hy =>
      (hA hy).trans (hf y (mem_closedBall.mp (hc (subset_convexHull ℝ _ hy))))) hx)

end RitzPk.FitV8.Step
