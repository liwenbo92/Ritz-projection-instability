import RitzPk.ObstacleMesh

/-! Uniform energy estimate, for every full physical polynomial Ritz
projection. Every dependence on the bounded ambient set is explicit. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Inverse
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical Topology RealInnerProductSpace

variable {d k : ℕ}
open scoped Distributions ENNReal
variable {D : TopologicalSpace.Opens (E d)} {κ : ℝ}

theorem energy_uniform (hd : 0 < d) (k : ℕ) (hk : 0 < κ)
    :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Set (E d)}, IsCompact B → ∀ (D : TopologicalSpace.Opens (E d)), (D : Set (E d)) ⊆ B →
      (D : Set (E d)).Nonempty → ∀ M : BoundaryFittedMesh D, M.ShapeBound κ →
      0 < M.minDiameter → ∀ (w : TestFunction D ℝ ⊤) (v : H01 D) (U : ℝ), 0 ≤ U →
      (∀ x : E d, |w x| ≤ U) → v ∈ simplicialFullPk D k M.complex →
      H01_dirichlet D v v = H01_dirichlet D (H01_test D w) v →
      M.minDiameter^2 * ‖H01_gradient D v‖^2 ≤ C*(volume.real B+1)*U^2 := by
  obtain ⟨C,hC,h⟩ := cell_estimate hd k (1/(2*κ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro B hb D hD hne M hs hμ w v U hU hw hv hritz
  letI := (simplicialTopCells_finite M.complex M.finite_faces).fintype
  let K := simplicialTopCellHull M.complex
  let J := fun (u : H01 D) (s : simplicialTopCells M.complex) =>
    ∫ x in K s, inner ℝ (H01_gradient D u x) (H01_gradient D v x)
  have ht (s : simplicialTopCells M.complex) :
      2*M.minDiameter^2 * J (H01_test D w) s ≤
        M.minDiameter^2 * J v s + C*U^2 * volume.real (K s) := by
    have hK := simplicialTopCellHull_isCompact M.complex s
    have hc : Convex ℝ (K s) := convex_convexHull ℝ _
    obtain ⟨c,hc'⟩ := (mem_simplicialFullPk_iff D k M.complex v).mp hv
      s.val s.property.1 s.property.2
    have hg := H01_gradient_eq_polynomialGradient_on_convex D v (K s) hc c hc'
    have hg' : (H01_gradient D (H01_test D w) : E d → E d) =ᵐ[volume] gradient w :=
      testGradientL2_ae D w
    obtain ⟨z,hz⟩ := inner_ball hd M hne hk hs hμ s
    have hr : M.minDiameter ≤ diam (K s) := (M.minDiameter_isLeast hne).2 (mem_range_self s)
    have hp := h (K s) hK hc z _ _ hμ hr hz le_rfl w c U (w.contDiff.of_le (by simp))
      hU (fun x _ => hw x)
    have hj : J (H01_test D w) s =
        ∫ x in K s, inner ℝ (gradient w x) (gradient (evalPolynomial c) x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hg',hg] with x hx hy
      rw [hx,hy]
    have hj' : J v s =
        ∫ x in K s, inner ℝ (gradient (evalPolynomial c) x) (gradient (evalPolynomial c) x) := by
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
    rw [hj,hj']
    exact hp
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    show ∑ s, J (H01_test D w) s = _ from (mesh_sum M (H01_test D w) v).symm,
    show ∑ s, J v s = _ from (mesh_sum M v v).symm,←hritz,
    H01_dirichlet_self_eq_norm_gradient_sq] at hsum
  have hv' : ∑ s, volume.real (K s) ≤ volume.real B + 1 :=
    (sum_volume M hb hD).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [hsum,mul_le_mul_of_nonneg_left hv' (show 0 ≤ C*U^2 by positivity)]

theorem energy (hd : 0 < d) (k : ℕ) (hk : 0 < κ)
    {B : Set (E d)} (hb : IsCompact B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens (E d)), (D : Set (E d)) ⊆ B →
      (D : Set (E d)).Nonempty → ∀ M : BoundaryFittedMesh D, M.ShapeBound κ →
      0 < M.minDiameter → ∀ (w : TestFunction D ℝ ⊤) (v : H01 D) (U : ℝ), 0 ≤ U →
      (∀ x : E d, |w x| ≤ U) → v ∈ simplicialFullPk D k M.complex →
      H01_dirichlet D v v = H01_dirichlet D (H01_test D w) v →
      M.minDiameter^2 * ‖H01_gradient D v‖^2 ≤ C*U^2 := by
  obtain ⟨C,hC,h⟩ := energy_uniform hd k hk
  exact ⟨C*(volume.real B+1),by positivity,h hb⟩

end RitzPk.Obstacle.Inverse
