import RitzPk.Completion.Public.ExactAffineExplicit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion
open scoped Classical ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex

local notation "R" => meshRitz hd Ω hΩ 1 M
local notation "a" => H01_dirichlet Ω

theorem orthogonal (u : H01 Ω) (w : F) :
    a (u-R u) w.val = 0 := by
  have he := (meshRitz_variational hd Ω hΩ 1 M u).2 w
  unfold H01_dirichlet at *
  rw [map_sub,inner_sub_left,he,sub_self]

theorem recover (u G : H01 Ω) (I : F) :
    a G (u-R u) = a (G-R G) (u-I.val) := by
  have h₁ := orthogonal hd hΩ M G I
  have h₂ := orthogonal hd hΩ M G ⟨_,(meshRitz_variational hd Ω hΩ 1 M u).1⟩
  have h₃ := orthogonal hd hΩ M u ⟨_,(meshRitz_variational hd Ω hΩ 1 M G).1⟩
  unfold H01_dirichlet at *
  rw [real_inner_comm] at h₃
  simp only [map_sub,inner_sub_left,inner_sub_right] at *
  linarith

theorem energy_duality (G v : H01 Ω) (I : F) {K : ℝ}
    (he : ‖H01_value Ω (G-R G)‖^2 = a (G-R G) v)
    (hi : ‖H01_gradient Ω (v-I.val)‖ ≤ K*‖H01_value Ω (G-R G)‖) (hk : 0 ≤ K) :
    ‖H01_value Ω (G-R G)‖ ≤ K*‖H01_gradient Ω (G-R G)‖ := by
  rcases (norm_nonneg (H01_value Ω (G-R G))).eq_or_lt with h|h
  · exact h.symm.le.trans (mul_nonneg hk (norm_nonneg _))
  have h₁ := orthogonal hd hΩ M G I
  apply le_of_mul_le_mul_right _ h
  rw [← sq,he,show a (G-R G) v = a (G-R G) (v-I.val) by
    unfold H01_dirichlet at *
    rw [map_sub (H01_gradient Ω) v,inner_sub_right,h₁,sub_zero]]
  exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq
    (by ring))

end RitzPk.CornerV5
