import RitzPk.FitV8Inputs
import RitzPk.Completion.Public.TwinSelection
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open AvailableScales RitzMain.Analysis.ScaleSelection Filter Inputs
open scoped Topology

variable {q : ℕ} {ω : ℝ → ℝ} {A ρ ν : ℝ}

set_option maxHeartbeats 1200000 in
theorem anchor_levels (s : ℕ) (hA : 0 < A) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hν : 1 < ν)
    (start gap : ℕ) :
    ∃ t : ℕ, ∃ W : Levels q (fun h => h^q) start gap,
      W.Paid A ν ρ ∧ W.r = W.m ∧ W.m = siblingLevel (retainedRow (fun _ => 0) s t) := by
  obtain ⟨p,hp,hpν⟩ := exists_between hν
  obtain ⟨M,hM,_,hstep⟩ := choose_step (sub_pos.mpr hp) (-log₂ ρ) gap
  obtain ⟨N,hN,_,hoff⟩ :=
    choose_step (sub_pos.mpr hpν) (log₂ (A*1^ν/1)+1) (M+start)
  obtain ⟨t,ht⟩ := retainedRow_unbounded (fun _ => 0) s N
  let row := retainedRow (fun _ => 0) s t
  let P : ℕ := 2^(row+1)
  have hNP : N ≤ P := ht.trans ((Nat.lt_two_pow_self (n := row)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hMP : M ≤ P := (show M ≤ N by omega).trans hNP
  have hg := hM.trans hMP
  have hbirth : -log₂ ρ ≤ (p-1)*(P:ℝ) :=
    hstep.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMP) (sub_nonneg.mpr hp.le))
  let m := siblingLevel row
  have lower (i : ℕ) : P*(i+1) ≤ m i := (siblingLevel_bounds row i).1
  have hlevel (i : ℕ) : N ≤ m i := by
    have hl := lower i
    rw [Nat.mul_succ] at hl
    omega
  have hi (i : ℕ) : m (i+1) = m i + 2*P := by
    dsimp only [m,siblingLevel,P]
    ring
  let W : Levels q (fun h => h^q) start gap := {
    m := m
    r := m
    ready := (show start ≤ N by omega).trans (hlevel 0)
    before := fun _ => le_rfl
    step := by intro i; rw [hi]; omega
    dominates := fun _ => (Nat.add_comm _ _).le
    linear := by
      refine affine_bound (f := m) (N := 0) (M := 2^(row+2)) (c := 1) zero_le_one ?_
      intro i
      rw [one_mul,coarse,zero_add]
      exact (Nat.cast_le.mpr (siblingLevel_bounds row i).2.le).trans
        (le_add_of_nonneg_right zero_le_one)
    interpolation := fun _ => le_rfl }
  refine ⟨t,W,?_,rfl,rfl⟩
  intro j
  have ht : log₂ (A*1^ν/1)+(m j:ℝ)-((j+1:ℕ):ℝ)*log₂ ρ ≤ ν*(m j:ℝ) := by
    have hl : (P:ℝ) * ((j+1 : ℕ):ℝ) ≤ (m j:ℝ) := by exact_mod_cast lower j
    have ho : (N:ℝ) ≤ m j := by exact_mod_cast hlevel j
    linarith only [hoff,mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hpν.le),
      mul_le_mul_of_nonneg_right hbirth (Nat.cast_nonneg (j+1)),
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.le)]
  exact (show A*dyadic (m j)^ν ≤ dyadic (m j)*ρ^(j+1) by
    simpa only [unit_scale] using grading_of_exponents (a := 1) zero_lt_one hA hρ ht).trans
      (W.weak hρ hr j)

end RitzPk.Completion.Public.PolynomialHistory.Twin
