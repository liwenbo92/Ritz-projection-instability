import RitzPk.CornerV5Select
noncomputable section
set_option autoImplicit false
namespace RitzPk.CornerV5
open Filter Finset
open scoped Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem fixed_tail [CompleteSpace X] (T : ℕ → X →L[ℝ] Y) (x : ℕ → X) (B : ℕ → ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hb : ∀ j n, 0 < B j n)
    (hg : ∀ j, ∀ᶠ n in atTop, 2*B j n ≤ weight j * ‖T n (x n)‖) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ), StrictMono n ∧
      (∀ j, a j = weight j ∨ a j = 2*weight j) ∧
      Summable (fun i => a i • x (n i)) ∧
      ∀ j, B j (n j)/2 ≤ ‖T (n j) (∑' i, a i • x (n i))‖ := by
  obtain ⟨n,a,hn,ha,hp,ht⟩ := select_diagonal T x B hx hb hg
  obtain ⟨C,hC⟩ := hx.norm.bddAbove_range
  have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  let f := fun i => a i • x (n i)
  have hf : Summable f := by
    apply Summable.of_norm_bounded (g:=fun i => (1/2:ℝ)^i*C) (hgeo.summable.mul_right C)
    intro i
    have h : ‖a i‖ ≤ (1/2:ℝ)^i := by
      rcases ha i with h|h <;> rw [h] <;> unfold weight <;>
        rw [Real.norm_of_nonneg (by positivity),pow_succ] <;> linarith [pow_pos (by norm_num : (0:ℝ)<1/2) i]
    unfold f
    rw [norm_smul]
    exact mul_le_mul h (hC (Set.mem_range_self _)) (norm_nonneg _) (by positivity)
  refine ⟨n,a,hn,ha,hf,fun i => ?_⟩
  let b := B i (n i)
  have hb' : 0 < b := hb _ _
  have hbound : ‖T (n i) (∑' j, f (j+(i+1)))‖ ≤ b/2 := by
    rw [ContinuousLinearMap.map_tsum _ ((summable_nat_add_iff (i+1)).mpr hf)]
    have H := hgeo.mul_right (b/4)
    refine (tsum_of_norm_bounded H ?_).trans_eq (by ring)
    intro j
    refine (ht i _ (by omega : i < j+(i+1))).trans ?_
    change (1/2:ℝ)^(j+(i+1)+1)*b ≤ _
    rw [add_assoc,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : (1/2:ℝ)^(i+1+1) ≤ (1/2:ℝ)^2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [mul_le_mul_of_nonneg_right hh hb'.le]
  change b/2 ≤ ‖T (n i) (∑' j, f j)‖
  rw [← hf.sum_add_tsum_nat_add (i+1),map_add]
  have h := norm_sub_le (T (n i) (∑ j ∈ range (i+1), f j) +
    T (n i) (∑' j, f (j+(i+1)))) (T (n i) (∑' j, f (j+(i+1))))
  rw [add_sub_cancel_right] at h
  have hp' : b ≤ ‖T (n i) (∑ j ∈ range (i+1), f j)‖ := hp i
  linarith

end RitzPk.CornerV5
