import RitzPk.ObstacleModulus

/-! Natural upper and lower densities at arbitrarily late cutoffs. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

def count (ω : ℝ → ℝ) (ε : ℝ) (T : ℕ) :=
  ((Finset.Icc 1 T).filter (fun r => favorableLevel ω ε r)).card

def UpperOne (ω : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
    ∃ T : ℕ, N < T ∧ (1-δ)*(T:ℝ) ≤ count ω ε T

def LowerZero (ω : ℝ → ℝ) :=
  ∀ ε : ℝ, ε < 1 → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ,
    ∃ T : ℕ, N < T ∧ (count ω ε T:ℝ) < δ*T

theorem le_A (n : ℕ) : n ≤ A n := A_strict.id_le n
theorem le_R (n : ℕ) : n ≤ R n := (le_A n).trans (A_R n)

theorem upper_of_good (ω : ℝ → ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ r : ℕ, 2 * (R n:ℝ) ≤ ε * r → 2 * (r:ℝ) ≤ A (n+1) →
      favorableLevel ω ε r) : UpperOne ω := by
  intro ε he δ hd N
  obtain ⟨N₀,hN₀⟩ := hf ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (2/ε)
  obtain ⟨L,hL⟩ := exists_nat_gt ((K:ℝ)/δ)
  let n := N + N₀ + 2*L + 2
  let T := (L+1)*R n
  have ht : N < T := by
    have := le_R n
    unfold T
    rw [add_mul,one_mul]
    unfold n at *
    omega
  have hU : 2*T ≤ A (n+1) := by
    rw [A_step, sq]
    unfold T
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by have := le_R n; unfold n at *; omega)
  have hh : T ≤ count ω ε T + K*R n := by
    have hsub : Finset.Icc (K*R n + 1) T ⊆
        (Finset.Icc 1 T).filter (fun r => favorableLevel ω ε r) := by
      intro r hr'
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr'
      have hl' : (K:ℝ)*R n ≤ r := by exact_mod_cast Nat.le_of_succ_le hl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,hN₀ n (by unfold n; omega) r ?_ ?_⟩
      · nlinarith [(div_lt_iff₀ he).mp hK, Nat.cast_nonneg (α:=ℝ) (R n)]
      · exact_mod_cast (Nat.mul_le_mul_left 2 hu).trans hU
    have hs := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hs
    unfold count
    omega
  have ha : (T:ℝ) ≤ count ω ε T + (K:ℝ)*R n := by exact_mod_cast hh
  refine ⟨T,ht,?_⟩
  have hk : (K:ℝ)*R n ≤ δ*T := by
    unfold T
    push_cast
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀ hd).mp hL]) (Nat.cast_nonneg _)
  linarith

theorem upper : UpperOne omegaG := by
  apply upper_of_good
  exact fun _ _ => ⟨0,fun n _ r => good n r⟩

theorem lower : LowerZero omegaG := by
  intro ε he δ hd N
  have hp : 0 < 1-ε := by linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (1/((1-ε)*δ))
  let n := N+M
  let b := A (n+1)
  let T := R (n+1)
  have ht : N < T := by have := le_R (n+1); unfold T; unfold n at *; omega
  have hh : (count omegaG ε T:ℝ) ≤ (b:ℝ)/(1-ε) := by
    have hsub : (Finset.Icc 1 T).filter (fun r => favorableLevel omegaG ε r) ⊆
        Finset.Icc 1 ⌊(b:ℝ)/(1-ε)⌋₊ := by
      intro r hr
      obtain ⟨hmem,hgood⟩ := Finset.mem_filter.mp hr
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hmem
      exact Finset.mem_Icc.mpr ⟨hl,Nat.le_floor ((le_div_iff₀ hp).mpr
        (by rw [mul_comm]; exact bad n r (Nat.le_succ_of_le hu) hgood))⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  refine ⟨T,ht,hh.trans_lt ((div_lt_iff₀ hp).mpr ?_)⟩
  have hmb : (M:ℝ) ≤ b := by
    exact_mod_cast show M ≤ b by have := le_A (n+1); unfold b; unfold n at *; omega
  have hm := (div_lt_iff₀ (mul_pos hp hd)).mp (hM.trans_le hmb)
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by have := A_min (n+1); omega)
  have ht' : (T:ℝ) = (b:ℝ)^2 := by simp [T,b,R]
  rw [ht']
  nlinarith [mul_lt_mul_of_pos_right hm hb]

theorem fails_lower_density : ¬ FavorableLowerDensity omegaG := by
  intro h
  obtain ⟨c,hc,N,hN⟩ := h (1/2) (by norm_num)
  obtain ⟨T,hT,ht⟩ := lower (1/2) (by norm_num) c hc N
  exact (not_lt_of_ge (hN T hT.le)) ht

end RitzPk.Obstacle.Sparse
