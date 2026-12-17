import RitzPk.ObstacleMatch

/-! Arbitrary consecutive indices and natural logarithms. No monotone
mesh family, nesting, or distinctness of successive outputs is used. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open RitzMain.Analysis.Sobolev

variable {c C K P : ℝ}

theorem force_gap (N : ℕ) (hc : 0 < c) (C : ℝ) (K P : ℝ) :
    ∃ n J : ℕ, N ≤ J ∧
      (A (n+1):ℝ)*Real.log 2 + P < c*J - C ∧
      K + C*(1+J) ≤ (R (n+1):ℝ)*Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt ((Real.log 2 + |P+C|)/c)
  obtain ⟨B,hB⟩ := exists_nat_gt ((C*(M+1) + |K+C|)/Real.log 2)
  let n := B+N
  let b := A (n+1)
  let J := (M+1)*b
  have hn : n+1 ≤ b := le_A _
  have hb : (1:ℝ) ≤ b := by exact_mod_cast Nat.le_trans (Nat.succ_pos n) hn
  have hbn : (B:ℝ) ≤ b := by exact_mod_cast show B ≤ b by unfold n at hn;omega
  refine ⟨n,J,by unfold J; rw [add_mul,one_mul]; unfold n at hn;omega,?_,?_⟩
  · change (b:ℝ)*_ + P < _
    unfold J
    push_cast
    nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hM)
      (show (0:ℝ) < b by linarith),le_abs_self (P+C),abs_nonneg (P+C),
      mul_le_mul_of_nonneg_left hb (abs_nonneg (P+C))]
  · have hr : (R (n+1):ℝ) = (b:ℝ)^2 := by simp [b,R]
    rw [hr]
    unfold J
    push_cast
    nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hl).mp (hB.trans_le hbn))
      (show (0:ℝ) < b by linarith),le_abs_self (K+C),
      mul_le_mul_of_nonneg_left hb (abs_nonneg (K+C))]

theorem impossible (N : ℕ) (hc : 0 < c) (C : ℝ) (hk : 0 < K) (hp : 0 < P)
    (stages : ∀ J : ℕ, N ≤ J → ∃ H μ : ℝ, 0 < H ∧ 0 < μ ∧
      c*J-C ≤ -Real.log H ∧ -Real.log μ ≤ C*(1+J) ∧
      ∀ n : ℕ, K/lam (n+1) ≤ μ → a (n+1) ≤ P*H) : False := by
  obtain ⟨n,J,hJ,h1,h2⟩ := force_gap N hc C (Real.log K) (Real.log P)
  obtain ⟨H,μ,hH,hμ,hlo,hhi,hw⟩ := stages J hJ
  have hlam := lam_pos (n+1)
  have h : K/lam (n+1) ≤ μ := by
    apply (Real.log_le_log_iff (div_pos hk hlam) hμ).mp
    rw [Real.log_div hk.ne' hlam.ne',lam,Real.log_rpow (by norm_num)]
    linarith
  have hh := Real.log_le_log (a_pos _) (hw n h)
  rw [a,Real.log_rpow (by norm_num),Real.log_mul hp.ne' hH.ne'] at hh
  linarith

theorem no_linear_clock (N : ℕ) (hc : 0 < c) (C : ℝ)
    {κ L B : ℝ} (hk : 0 < κ) (hl : 0 < L) (hb : 0 < B)
    (stages : ∀ J : ℕ, N ≤ J →
      ∃ (D : TopologicalSpace.Opens (E 2)) (M : BoundaryFittedMesh D),
        0 < M.maxDiameter ∧ 0 < M.minDiameter ∧
        c*J-C ≤ -Real.log M.maxDiameter ∧ -Real.log M.minDiameter ≤ C*(1+J) ∧
        Nonempty (Matched M κ L (B*M.maxDiameter))) : False := by
  apply impossible N hc C (show 0 < 16*κ*L by positivity) (show 0 < 16*B by positivity)
  intro J hJ
  obtain ⟨D,M,hH,hμ,h1,h2,⟨m⟩⟩ := stages J hJ
  refine ⟨_,_,hH,hμ,h1,h2,fun n hn => ?_⟩
  rw [mul_assoc]
  exact m.window hk hl n hn

end RitzPk.Obstacle.Sparse
