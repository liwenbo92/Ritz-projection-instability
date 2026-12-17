import RitzPk.ObstacleGap

/-! Passage from the polynomial Ritz upper bound to a two-sided logarithmic
clock. Any fixed positive inverse exponent p suffices here. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open RitzMain.Analysis.Sobolev

variable {p ν Λ γ b B C ℓ : ℝ}

theorem clock (hp : 0 < p) (hν : 0 < ν) (hΛ : 0 < Λ) (hγ : 1 < γ)
    (hb : 0 < b) (hB : 0 < B) (hC : 0 < C) (hℓ : 0 < ℓ) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (J : ℕ) (H μ : ℝ), 0 < H → 0 < μ →
      Λ*H^ν ≤ μ → b*γ^J ≤ B*μ^(-p) → 1+|Real.log (μ/ℓ)| ≤ C*(1+J) →
      c*J-D ≤ -Real.log H ∧ -Real.log μ ≤ D*(1+J) := by
  let E := (Real.log B - Real.log b - p*Real.log Λ)/(p*ν)
  let D := |E| + C + |Real.log ℓ|
  refine ⟨Real.log γ/(p*ν),D,div_pos (Real.log_pos hγ) (mul_pos hp hν),
    by unfold D; positivity,?_⟩
  intro J H μ hH hμ hg hu hl
  have hγ0 : 0 < γ := by linarith
  have ht := Real.log_le_log (mul_pos hΛ (Real.rpow_pos_of_pos hH ν)) hg
  rw [Real.log_mul hΛ.ne' (by positivity), Real.log_rpow hH] at ht
  have hv := Real.log_le_log (mul_pos hb (pow_pos hγ0 J)) hu
  rw [Real.log_mul hb.ne' (by positivity),Real.log_pow,
    Real.log_mul hB.ne' (by positivity),Real.log_rpow hμ] at hv
  rw [Real.log_div hμ.ne' hℓ.ne'] at hl
  constructor
  · have hed : E ≤ D := by unfold D; linarith [le_abs_self E, abs_nonneg (Real.log ℓ)]
    apply (sub_le_sub_left hed _).trans
    unfold E
    rw [div_mul_eq_mul_div, ←sub_div, div_le_iff₀ (mul_pos hp hν)]
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  · have hcd : C + |Real.log ℓ| ≤ D := by unfold D; linarith [abs_nonneg E]
    apply le_trans _ (mul_le_mul_of_nonneg_right hcd (show (0:ℝ) ≤ 1+J by positivity))
    linarith [neg_le_abs (Real.log μ - Real.log ℓ),neg_le_abs (Real.log ℓ),
      mul_nonneg (abs_nonneg (Real.log ℓ)) (Nat.cast_nonneg (α:=ℝ) J)]

theorem no_package (N : ℕ) (hp : 0 < p) (hν : 0 < ν) (hΛ : 0 < Λ) (hγ : 1 < γ)
    (hb : 0 < b) (hB : 0 < B) (hC : 0 < C) (hℓ : 0 < ℓ)
    {κ L T : ℝ} (hk : 0 < κ) (hl : 0 < L) (ht : 0 < T)
    (stages : ∀ J : ℕ, N ≤ J →
      ∃ (D : TopologicalSpace.Opens (E 2)) (M : BoundaryFittedMesh D),
        0 < M.maxDiameter ∧ 0 < M.minDiameter ∧
        Λ*M.maxDiameter^ν ≤ M.minDiameter ∧
        b*γ^J ≤ B*M.minDiameter^(-p) ∧
        1+|Real.log (M.minDiameter/ℓ)| ≤ C*(1+J) ∧
        Nonempty (Matched M κ L (T*M.maxDiameter))) : False := by
  obtain ⟨c,Q,hc,_,h⟩ := clock hp hν hΛ hγ hb hB hC hℓ
  apply no_linear_clock N hc Q hk hl ht
  intro J hJ
  obtain ⟨D,M,hH,hμ,hg,hu,hi,hm⟩ := stages J hJ
  obtain ⟨h1,h2⟩ := h J _ _ hH hμ hg hu hi
  exact ⟨D,M,hH,hμ,h1,h2,hm⟩

end RitzPk.Obstacle.Sparse
