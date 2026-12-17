import RitzPk.Completion.Core.FavorableScales
import RitzPk.Completion.Core.AvailableScaleBudgets

/-!
# A separated sequence of simultaneous good levels

Count the good levels up to a cutoff, then invert this integer-valued
function at ranks N + gap*(j+1).  This handles an arbitrarily late start
and a prescribed minimum gap with an affine upper bound at *every* j.
The modulus may include a fixed coefficient and a dilation.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzPk.Completion.AvailableScales Set
open scoped Classical

namespace FavorableSelection

def count (G : ℕ → Prop) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter G).card

theorem count_mono (G : ℕ → Prop) : Monotone (count G) := by
  intro m n h
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hmem,hG⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans h⟩,hG⟩

theorem count_succ (G : ℕ → Prop) (n : ℕ) :
    count G (n+1) = count G n + if G (n+1) then 1 else 0 := by
  have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    rw [Finset.mem_insert,Finset.mem_Icc,Finset.mem_Icc]
    omega
  have hn : n+1 ∉ (Finset.Icc 1 n).filter G := by
    exact fun h => (Nat.not_succ_le_self n) (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  unfold count
  rw [he,Finset.filter_insert]
  by_cases hg : G (n+1)
  · simp only [if_pos hg,Finset.card_insert_of_notMem hn]
  · simp only [if_neg hg,add_zero]

theorem count_gap (G : ℕ → Prop) {m n : ℕ} (hmn : m ≤ n) :
    count G n + m ≤ count G m + n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [count_succ]
    split <;> omega

/-- The first crossing is itself good, and reaches the rank exactly. -/
theorem crossing (G : ℕ → Prop) {r : ℕ} (hr : 0 < r)
    (h : ∃ n, r ≤ count G n) :
    G (Nat.find h) ∧ count G (Nat.find h) = r := by
  have has := Nat.find_spec h
  have low : ∀ m, m < Nat.find h → ¬ r ≤ count G m := fun _ hm => Nat.find_min h hm
  generalize Nat.find h = n at has low ⊢
  cases n with
  | zero =>
    have hz : count G 0 = 0 := by simp [count]
    omega
  | succ m =>
    have hn := low m (Nat.lt_succ_self m)
    rw [count_succ] at has ⊢
    by_cases hg : G (m+1)
    · rw [if_pos hg] at has ⊢
      exact ⟨hg,by omega⟩
    · rw [if_neg hg] at has
      omega

theorem select (G : ℕ → Prop) {c : ℝ} (hc : 0 < c) (T : ℕ)
    (hdensity : ∀ n, T ≤ n → c*(n : ℝ) ≤ (count G n : ℝ))
    (N gap : ℕ) (hg : 0 < gap) :
    ∃ (u : ℕ → ℕ) (B : ℕ), ∀ j,
      G (u j) ∧ N+gap*(j+1) ≤ u j ∧ u j + gap ≤ u (j+1) ∧
      u j ≤ T+B*(j+1) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (((N : ℝ)+(gap : ℝ))/c)
  have hcoef : (N : ℝ)+(gap : ℝ) ≤ c*(B : ℝ) := by
    simpa only [mul_comm] using ((div_lt_iff₀ hc).mp hB).le
  let r (j : ℕ) := N+gap*(j+1)
  have hp (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hit (j : ℕ) : r j ≤ count G (T+B*(j+1)) := by
    have h := hdensity (T+B*(j+1)) (by omega)
    refine Nat.cast_le.mp (le_trans ?_ h)
    dsimp only [r]
    push_cast
    have hb := mul_le_mul_of_nonneg_right hcoef
      (by positivity : 0 ≤ (j : ℝ)+1)
    have ht := mul_nonneg hc.le (Nat.cast_nonneg T)
    have hn := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (Nat.cast_nonneg j)
    linarith
  have hex (j : ℕ) : ∃ n, r j ≤ count G n := ⟨_,hit j⟩
  let u (j : ℕ) := Nat.find (hex j)
  have hu (j : ℕ) : G (u j) ∧ count G (u j) = r j := crossing G (hp j) (hex j)
  refine ⟨u,B,fun j => ⟨(hu j).1,?_,?_,Nat.find_min' (hex j) (hit j)⟩⟩
  · change r j ≤ u j
    rw [← (hu j).2]
    have hz : count G 0 = 0 := by simp [count]
    simpa only [hz,zero_add,add_zero] using count_gap G (Nat.zero_le (u j))
  · have hr : r (j+1) = r j + gap := by dsimp [r]; ring
    have hlt : count G (u j) < count G (u (j+1)) := by
      rw [(hu j).2,(hu (j+1)).2,hr]
      omega
    have hle : u j ≤ u (j+1) := le_of_not_gt fun h =>
      (not_le_of_gt hlt) (count_mono G h.le)
    have h := count_gap G hle
    rw [(hu j).2,(hu (j+1)).2,hr] at h
    omega

theorem two_rpow (x : ℝ) : (2 : ℝ)^x = exp₂ x :=
  by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] <;> rfl

/-- Dilation costs a fixed integer shift. The stronger exponent pays for
both that shift and the coefficient on a fixed tail. -/
theorem scaled_windows {ω : ℝ → ℝ} (hm : MonotoneOn ω (Ici 0))
    (hw : FavorablePowerWindows ω) {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    FavorablePowerWindows (fun t => A*ω (D*t)) := by
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨C,hC,T,hT⟩ := hw (ε/2) he
  obtain ⟨L,hL⟩ := exists_nat_gt (log₂ D)
  obtain ⟨M,hM⟩ := exists_nat_gt ((log₂ A+(1-ε)*(L : ℝ))/(ε/2))
  refine ⟨C+1,by linarith,T+L+M,?_⟩
  intro R hR
  obtain ⟨r,hr,hupper,hgood⟩ := hT R (by omega)
  refine ⟨r+L,by omega,?_,?_⟩
  · have hl : (L : ℝ) ≤ R := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_add]
    linarith
  have hcost := (div_lt_iff₀ he).mp
    (hM.trans_le (Nat.cast_le.mpr (by omega : M ≤ r)))
  unfold favorableLevel at hgood ⊢
  simp only [two_rpow,Nat.cast_add] at hgood ⊢
  have harg : D*exp₂ (-((r : ℝ)+(L : ℝ))) ≤ exp₂ (-(r : ℝ)) := by
    calc
      _ = exp₂ (log₂ D + -((r : ℝ)+(L : ℝ))) := by rw [exp₂_add,exp₂_log₂ hD]
      _ ≤ _ := exp₂_mono (by linarith)
  exact (mul_le_mul_of_nonneg_left
    ((hm (mul_pos hD (exp₂_pos _)).le (exp₂_pos _).le harg).trans hgood) hA.le).trans
      (calc
        A*exp₂ (-((1-ε/2)*(r : ℝ))) =
            exp₂ (log₂ A + -((1-ε/2)*(r : ℝ))) := by rw [exp₂_add,exp₂_log₂ hA]
        _ ≤ _ := exp₂_mono (by linarith))

theorem scaled_density {ω : ℝ → ℝ} (hm : MonotoneOn ω (Ici 0))
    (hw : FavorableLowerDensity ω) {A D : ℝ} (hA : 0 < A) (hD : 0 < D) :
    FavorableLowerDensity (fun t => A*ω (D*t)) := by
  refine FavorablePowerWindows.lowerDensity ?_ (scaled_windows hm hw.powerWindows hA hD)
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left (hm (mul_nonneg hD.le hx) (mul_nonneg hD.le hy)
    (mul_le_mul_of_nonneg_left hxy hD.le)) hA.le

end FavorableSelection
end RitzPk.Completion.Public
