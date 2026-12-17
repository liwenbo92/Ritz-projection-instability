import RitzPk.SiteV9Grid
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open PersistentReference PersistentFixed PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.Twin RegularPhysical Inputs Set Metric Filter MeasureTheory
open scoped Classical Distributions Topology NNReal ENNReal
variable {n k m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {I : Grid.InitialReservoir P.realization}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

open AvailableScales
theorem site_clock {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hν : 1 < ν)
    (r start gap : ℕ) :
    ∃ W : Levels 1 (fun t => t^1) start gap, W.Paid A ν ρ ∧ W.r = W.m ∧
      ∃ t : ℕ, ∀ j, W.m j = siblingLevel (retainedRow (fun _ => 0) r t) j := by
  obtain ⟨M,hM,_,hstep⟩ := choose_step (sub_pos.mpr hν) (-log₂ ρ) gap
  obtain ⟨N,hN,_,hoff⟩ := choose_step (sub_pos.mpr hν) (log₂ (A*1^ν/1)) start
  obtain ⟨t,ht⟩ := retainedRow_unbounded (fun _ => 0) r (M+N)
  let row := retainedRow (fun _ => 0) r t
  let a := 2^(row+1)
  have ha : M+N ≤ a := ht.trans ((Nat.lt_two_pow_self (n := row+1)).le.trans' (Nat.le_succ _))
  let f := siblingLevel row
  have hf (i : ℕ) : f i = a*(2*i+1) := rfl
  let W : Levels 1 (fun t => t^1) start gap := {
    m := f
    r := f
    ready := by rw [hf]; simp; omega
    before := fun _ => le_rfl
    step := by
      intro i
      rw [show f (i+1) = f i + 2*a by rw [hf,hf]; ring]
      omega
    dominates := fun _ => (Nat.add_comm _ _).le
    linear := by
      refine ⟨2*a,by positivity,fun i => ?_⟩
      rw [hf]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) a]
    interpolation := fun _ => le_rfl }
  refine ⟨W,?_,rfl,t,fun _ => rfl⟩
  intro j
  have hb : (N:ℝ) + M*((j+1:ℕ):ℝ) ≤ (f j:ℝ) := by
    exact_mod_cast (show N + M*(j+1) ≤ f j by
      rw [hf]; nlinarith [Nat.mul_le_mul_right j ha])
  have hh : log₂ (A*1^ν/1)+(f j:ℝ)-((j+1:ℕ):ℝ)*log₂ ρ ≤ ν*(f j:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hstep.le (Nat.cast_nonneg (j+1)),
      mul_le_mul_of_nonneg_left hb (sub_pos.mpr hν).le]
  exact (show A*dyadic (f j)^ν ≤ dyadic (f j)*ρ^(j+1) by
    simpa only [unit_scale] using grading_of_exponents (a := 1) zero_lt_one hA hρ hh).trans
      (W.weak hρ hρ' j)
end RitzPk.PreparedV09
