import RitzPk.ObstacleOsc

/-! The actual augmented uniform modulus of g, and the good and bad windows. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

def diffs (t : ℝ) := {u | ∃ x y : ℝ, |x-y| ≤ |t| ∧ u = |g x - g y|}
def omegaG (t : ℝ) := |t| + sSup (diffs t)

theorem diffs_nonempty (t : ℝ) : (diffs t).Nonempty :=
  ⟨0,0,0,by simp,by simp⟩

theorem diffs_bdd (t : ℝ) : BddAbove (diffs t) := by
  refine ⟨1,?_⟩
  rintro u ⟨x,y,_,rfl⟩
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (g_bound x),abs_le.mp (g_bound y)]

theorem omegaG_le (n : ℕ) (t : ℝ) :
    omegaG t ≤ |t| + lam n * |t| + 4*a (n+1) := by
  rw [omegaG,add_assoc]
  apply add_le_add_right
  apply csSup_le (diffs_nonempty t)
  rintro u ⟨x,y,h,rfl⟩
  exact (diff_upper n x y).trans (by gcongr; exact (lam_pos n).le)

theorem omegaG_mono : MonotoneOn omegaG (Ici 0) := by
  intro x hx y hy h
  have hxy : |x| ≤ |y| := by rwa [abs_of_nonneg hx,abs_of_nonneg hy]
  refine add_le_add hxy (csSup_le_csSup (diffs_bdd _) (diffs_nonempty _) ?_)
  rintro u ⟨a,b,h,rfl⟩
  exact ⟨a,b,h.trans hxy,rfl⟩

theorem omegaG_ge (n : ℕ) (t : ℝ) (h : 1/(2*lam (n+1)) ≤ |t|) :
    a (n+1) ≤ omegaG t := by
  obtain ⟨x,_,y,_,e,hxy⟩ := oscillation n 0 (4/lam (n+1)) (by simp)
  exact hxy.trans ((le_abs_self _).trans ((le_csSup (diffs_bdd t)
    ⟨x,y,e.le.trans h,rfl⟩).trans (le_add_of_nonneg_left (abs_nonneg t))))

theorem omegaG_dyad (n r : ℕ) :
    omegaG ((2:ℝ)^(-(r:ℝ))) ≤
      2 * (2:ℝ)^((R n:ℝ)-r) + 4 * (2:ℝ)^(-(A (n+1):ℝ)) := by
  apply (omegaG_le n _).trans
  rw [abs_of_pos (by positivity),lam,a,←Real.rpow_add (by norm_num),
    ←sub_eq_add_neg]
  have h : (2:ℝ)^(-(r:ℝ)) ≤ (2:ℝ)^((R n:ℝ)-r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (R n)])
  linarith

theorem good (n r : ℕ) {ε : ℝ} (h₁ : 2 * (R n:ℝ) ≤ ε * r)
    (h₂ : 2 * (r:ℝ) ≤ A (n+1)) :
    favorableLevel omegaG ε r := by
  have hr : (16:ℝ) ≤ R n := by exact_mod_cast R_min n
  have aux (u : ℝ) (hu : u ≤ -((1-ε)*(r:ℝ))-3) :
      (2:ℝ)^u ≤ (2:ℝ)^(-((1-ε)*(r:ℝ)))/8 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans
    rw [Real.rpow_sub (by norm_num)]
    norm_num
  apply (omegaG_dyad n r).trans
  linarith [aux ((R n:ℝ)-r) (by linarith), aux (- (A (n+1):ℝ)) (by linarith), Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-((1-ε)*(r:ℝ)))]

theorem bad (n r : ℕ) {ε : ℝ} (h : r ≤ R (n+1)+1)
    (hr : favorableLevel omegaG ε r) : (1-ε)*(r:ℝ) ≤ A (n+1) := by
  have hr' : (r:ℝ) ≤ R (n+1)+1 := by exact_mod_cast h
  have ht : 1/(2*lam (n+1)) ≤ |(2:ℝ)^(-(r:ℝ))| := by
    rw [abs_of_pos (by positivity),one_div,Real.rpow_neg (by norm_num),lam]
    apply inv_anti₀ (by positivity)
    simpa [Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_comm] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr'
  by_contra! hf
  exact (not_lt_of_ge ((omegaG_ge n _ ht).trans hr))
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hf))

end RitzPk.Obstacle.Sparse
