import RitzMain.Realization.SameSequenceAsymptotics
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
noncomputable section
set_option autoImplicit false
namespace RitzPk.CornerV5
open Filter Finset
open scoped Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def weight (j : ℕ) := (1/2:ℝ)^(j+1)

theorem two_choices (x y : Y) {B a : ℝ} (ha : 0 ≤ a) (h : 2*B ≤ a*‖y‖) :
    ∃ c : ℝ, (c = a ∨ c = 2*a) ∧ B ≤ ‖x + c • y‖ := by
  by_cases h₁ : B ≤ ‖x + a • y‖
  · exact ⟨a,Or.inl rfl,h₁⟩
  refine ⟨2*a,Or.inr rfl,?_⟩
  have hi := norm_sub_le (x + (2*a) • y) (x + a • y)
  rw [add_sub_add_left_eq_sub,← sub_smul,show 2*a-a=a by ring,norm_smul,
    Real.norm_of_nonneg ha] at hi
  linarith

theorem select_diagonal (T : ℕ → X →L[ℝ] Y) (x : ℕ → X) (B : ℕ → ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hb : ∀ j n, 0 < B j n)
    (hg : ∀ j, ∀ᶠ n in atTop, 2*B j n ≤ weight j * ‖T n (x n)‖) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ), StrictMono n ∧
      (∀ j, a j = weight j ∨ a j = 2*weight j) ∧
      (∀ j, B j (n j) ≤ ‖T (n j) (∑ i ∈ range (j+1), a i • x (n i))‖) ∧
      ∀ i j, i < j → ‖T (n i) (a j • x (n j))‖ ≤ weight j * B i (n i) := by
  have hn (j k : ℕ) : ∃ n : ℕ, k < n ∧ 2*B j n ≤ weight j * ‖T n (x n)‖ ∧
      ∀ i ∈ range j, ∀ m ∈ range (k+1), ‖T m (x n)‖ ≤ B i m/2 := by
    have h : ∀ᶠ n in atTop, ∀ i ∈ range j, ∀ m ∈ range (k+1), ‖T m (x n)‖ ≤ B i m/2 := by
      refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun m _ => ?_
      have ht := ((T m).continuous.tendsto 0).comp hx
      have he : Tendsto (fun n => ‖T m (x n)‖) atTop (𝓝 0) := by simpa using ht.norm
      exact he.eventually (ge_mem_nhds (half_pos (hb i m)))
    exact ((eventually_gt_atTop k).and ((hg j).and h)).exists
  choose nextN hnext using hn
  let l : ℕ → ℕ := Nat.rec 0 (fun j k => nextN j k)
  let n := fun j => l (j+1)
  have hl : StrictMono l := strictMono_nat_of_lt_succ (fun j => (hnext j (l j)).1)
  have hc (j : ℕ) (u : X) : ∃ c : ℝ, (c = weight j ∨ c = 2*weight j) ∧
      B j (n j) ≤ ‖T (n j) (u+c • x (n j))‖ := by
    simp only [map_add,map_smul]
    exact two_choices _ _ (by unfold weight;positivity) (hnext j (l j)).2.1
  choose coeff hcoeff using hc
  let S : ℕ → X := Nat.rec 0 (fun j u => u + coeff j u • x (n j))
  let a := fun j => coeff j (S j)
  have hS (j : ℕ) : ∑ i ∈ range j, a i • x (n i) = S j := by
    induction j with
    | zero => simp [S]
    | succ j ih => rw [sum_range_succ,ih]
  refine ⟨n,a,fun i j h => hl (Nat.succ_lt_succ h),fun j => (hcoeff j (S j)).1,?_,?_⟩
  · intro j
    rw [hS]
    exact (hcoeff j (S j)).2
  intro i j hij
  have ht : ‖T (n i) (x (n j))‖ ≤ B i (n i)/2 :=
    (hnext j (l j)).2.2 i (mem_range.mpr hij) (n i)
      (mem_range.mpr (Nat.lt_succ_of_le (hl.monotone hij)))
  have hw : 0 ≤ weight j := by unfold weight;positivity
  have ha : ‖a j‖ ≤ 2*weight j := by
    unfold a
    rcases (hcoeff j (S j)).1 with h|h <;> rw [h,Real.norm_of_nonneg (by positivity)]
    linarith
  rw [map_smul,norm_smul]
  exact (mul_le_mul ha ht (norm_nonneg _) (by positivity)).trans_eq (by ring)

end RitzPk.CornerV5
